import json
import os
import math
from pathlib import Path
import numpy as np

try:
    import h5py
except ImportError as exc:
    raise SystemExit("Требуется пакет h5py: установите через 'py -m pip install h5py'") from exc

CACHE_DIR = Path(os.environ.get("GWOSC_CACHE_DIR", r"C:\Users\WB\Desktop\NavierStokesMathlib\simulations\cache"))

KNOWN_EVENTS = {
    "1126256640": ("GW150914", "BBH"),
    "1135132672": ("GW151226", "BBH"),
    "1167556608": ("GW170104", "BBH"),
    "1185386496": ("GW170729", "BBH"),
    "1186299904": ("GW170809", "BBH"),
    "1186738176": ("GW170814", "BBH"),
    "1187057664": ("LIGO_O2_Background_1187057664", "O2_Background_Floor"),
    "1187528704": ("GW170823", "BBH"),
    "1239080960": ("GW190412", "BBH"),
    "1242312704": ("GW190519", "BBH"),
    "1242440920": ("GW190521", "BBH"),
    "1242442952": ("GW190521_32s", "BBH"),
    "1243533312": ("GW190602", "BBH"),
    "1246486528": ("GW190706", "BBH"),
    "1251008512": ("GW190828", "BBH"),
    "1264316101": ("GW200129", "BBH"),
}

def load_strain(path: Path) -> tuple[np.ndarray, float]:
    with h5py.File(path, "r") as f:
        ds = f["strain"]["Strain"]
        strain = np.asarray(ds[:], dtype=np.float64)
        xspacing = float(ds.attrs.get("Xspacing", 1.0 / 4096.0))
        fs = 1.0 / xspacing
    return np.nan_to_num(strain, nan=0.0, posinf=0.0, neginf=0.0), fs

def bandpass_fft(x: np.ndarray, fs: float, f_low: float = 1000.0, f_high: float = 1850.0) -> np.ndarray:
    n = len(x)
    freqs = np.fft.rfftfreq(n, d=1.0 / fs)
    spec = np.fft.rfft(x)
    mask = (freqs >= f_low) & (freqs <= f_high)
    return np.fft.irfft(np.where(mask, spec, 0.0), n=n)

def compute_coherent_excess_zscore(h1_w: np.ndarray, l1_w: np.ndarray, fs: float) -> tuple[float, float, int]:
    # Max cross-correlation over physical light-travel delay [-10 ms, +10 ms]
    max_shift = int(0.010 * fs)
    n_trials = 2 * max_shift + 1
    n_eff = len(h1_w) - max_shift
    best_corr = -1e9
    for shift in range(-max_shift, max_shift + 1):
        if shift < 0:
            a, b = h1_w[:shift], l1_w[-shift:]
        elif shift > 0:
            a, b = h1_w[shift:], l1_w[:-shift]
        else:
            a, b = h1_w, l1_w
        c_val = float(np.mean(a * b))
        if c_val > best_corr:
            best_corr = c_val
    z_score = best_corr * math.sqrt(n_eff)
    return best_corr, z_score, n_trials

def main() -> None:
    if not CACHE_DIR.exists():
        raise SystemExit(f"Cache directory not found: {CACHE_DIR}")

    bbh_results = []
    o2_bg_record = None
    n_trials_last = 83

    for h1_f in sorted(CACHE_DIR.glob("H-H1_*.hdf5")):
        l1_f = CACHE_DIR / h1_f.name.replace("H-H1_", "L-L1_")
        if not l1_f.exists():
            continue
        gps_start = h1_f.stem.split("-")[-2]
        event_name, event_class = KNOWN_EVENTS.get(gps_start, (f"GPS_{gps_start}", "BBH"))

        h1_raw, fs = load_strain(h1_f)
        l1_raw, _ = load_strain(l1_f)
        n_samples = min(len(h1_raw), len(l1_raw))
        win_len = min(n_samples, int(4.0 * fs))
        mid = n_samples // 2
        sl = slice(mid - win_len // 2, mid + win_len // 2)

        h1_band = bandpass_fft(h1_raw[sl], fs)
        l1_band = bandpass_fft(l1_raw[sl], fs)

        rms_h1 = float(np.std(h1_band)) + 1e-30
        rms_l1 = float(np.std(l1_band)) + 1e-30
        h1_w = h1_band / rms_h1
        l1_w = l1_band / rms_l1

        best_corr, z_score, n_trials_last = compute_coherent_excess_zscore(h1_w, l1_w, fs)
        entry = {
            "event": event_name,
            "gps_start": gps_start,
            "class": event_class,
            "h1_rms_1_185khz": rms_h1,
            "l1_rms_1_185khz": rms_l1,
            "max_coherent_corr": round(best_corr, 6),
            "coherent_z_score": round(z_score, 4),
        }
        if event_class == "O2_Background_Floor":
            o2_bg_record = entry
        else:
            bbh_results.append(entry)

    if o2_bg_record is None:
        raise SystemExit("Calibration background segment 1187057664 not found in cache.")

    bbh_z = np.array([r["coherent_z_score"] for r in bbh_results], dtype=np.float64)
    expected_gaussian_max_z = math.sqrt(2.0 * math.log(n_trials_last))
    q25, q50, q75 = [float(v) for v in np.percentile(bbh_z, [25, 50, 75])]

    bbh_null_summary = {
        "bbh_pairs_tested": len(bbh_results),
        "delay_trials_per_pair": n_trials_last,
        "expected_white_noise_max_z": round(expected_gaussian_max_z, 4),
        "median_bbh_z_score": round(q50, 4),
        "iqr_bbh_z_score": [round(q25, 4), round(q75, 4)],
        "mean_bbh_z_score": round(float(np.mean(bbh_z)), 4),
        "max_bbh_z_score": round(float(np.max(bbh_z)), 4),
        "highlighted_bbh": [
            r for r in bbh_results if r["event"] in ("GW150914", "GW190521", "GW190521_32s")
        ],
    }

    # LIGO O2 noise floor calibration & BNS post-merger coherence upper limit on kappa
    # Note: GPS 1187057664 is an O2 background segment ~13.5 h after GW170817 (GPS 1187008882.4),
    # providing a clean off-source H1/L1 noise-floor benchmark without inspiral contamination.
    f_hmns_hz = 1550.0
    omega_hmns = 2.0 * math.pi * f_hmns_hz
    gamma0 = 100.0
    tau0 = 1.0 / gamma0
    t_window = 0.100
    delta_f = 850.0

    h_rms_net = math.sqrt(0.5 * (o2_bg_record["h1_rms_1_185khz"] ** 2 + o2_bg_record["l1_rms_1_185khz"] ** 2))
    psd_one_sided = 2.0 * (h_rms_net ** 2) / delta_f
    asd_strain = math.sqrt(psd_one_sided)

    h0_nr_40mpc = 1.5e-22
    rho_inviscid_40mpc = h0_nr_40mpc * math.sqrt(t_window / psd_one_sided)
    rho_90 = 5.0

    phi_sq_upper_coherence = t_window / tau0  # 10.0
    kappa_upper_s2 = (phi_sq_upper_coherence - 1.0) / (omega_hmns ** 2)
    kappa_upper_ms2 = kappa_upper_s2 * 1e6

    bns_limit_summary = {
        "calibration_segment": o2_bg_record["event"],
        "gps_start": o2_bg_record["gps_start"],
        "segment_note": "Off-source LIGO O2 background noise floor (~13.5 h post-GW170817 coalescence)",
        "network_band_rms_strain": h_rms_net,
        "estimated_asd_hz_inv_sqrt": asd_strain,
        "f_hmns_hz": f_hmns_hz,
        "omega_hmns_rad_s": round(omega_hmns, 2),
        "inviscid_nr_snr_at_40mpc": round(rho_inviscid_40mpc, 4),
        "ligo_o2_90cl_snr_threshold": rho_90,
        "single_event_below_threshold": bool(rho_inviscid_40mpc < rho_90),
        "phi_sq_upper_coherence": phi_sq_upper_coherence,
        "kappa_upper_limit_s2": kappa_upper_s2,
        "kappa_upper_limit_ms2": round(kappa_upper_ms2, 6),
    }

    report = {
        "bbh_null_test": bbh_null_summary,
        "o2_noise_floor_and_kappa_limit": bns_limit_summary,
        "all_bbh_segments": bbh_results,
    }

    out_path = Path(__file__).resolve().parents[1] / "results" / "bbh_null_and_bns_kappa_limits.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps({
        "bbh_null_test": bbh_null_summary,
        "o2_noise_floor_and_kappa_limit": bns_limit_summary,
    }, indent=2))
    print(f"[OK] Saved -> {out_path}")

if __name__ == "__main__":
    main()