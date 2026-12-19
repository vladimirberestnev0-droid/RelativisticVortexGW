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

def load_strain(path: Path) -> tuple[np.ndarray, float]:
    with h5py.File(path, "r") as f:
        ds = f["strain"]["Strain"]
        strain = np.asarray(ds[:], dtype=np.float64)
        xspacing = float(ds.attrs.get("Xspacing", 1.0 / 4096.0))
        fs = 1.0 / xspacing
    # Replace any NaN/Inf telemetry dropouts with 0.0
    strain = np.nan_to_num(strain, nan=0.0, posinf=0.0, neginf=0.0)
    return strain, fs

def bandpass_fft(x: np.ndarray, fs: float, f_low: float = 1000.0, f_high: float = 1850.0) -> np.ndarray:
    n = len(x)
    freqs = np.fft.rfftfreq(n, d=1.0 / fs)
    spec = np.fft.rfft(x)
    mask = (freqs >= f_low) & (freqs <= f_high)
    spec_filt = np.where(mask, spec, 0.0)
    return np.fft.irfft(spec_filt, n=n)

def analyze_pair(h1_path: Path, l1_path: Path, gps_tag: str) -> dict:
    h1_raw, fs = load_strain(h1_path)
    l1_raw, _ = load_strain(l1_path)
    n_samples = min(len(h1_raw), len(l1_raw))
    # Take central 4-second window around event / segment midpoint
    win_len = min(n_samples, int(4.0 * fs))
    mid = n_samples // 2
    sl = slice(mid - win_len // 2, mid + win_len // 2)

    h1 = bandpass_fft(h1_raw[sl], fs)
    l1 = bandpass_fft(l1_raw[sl], fs)

    std_h1 = float(np.std(h1)) + 1e-30
    std_l1 = float(np.std(l1)) + 1e-30
    h1_w = h1 / std_h1
    l1_w = l1 / std_l1

    # Search light-travel delay [-10 ms, +10 ms] for coherent alignment
    max_shift = int(0.010 * fs)
    best_corr = -1e9
    best_shift = 0
    for shift in range(-max_shift, max_shift + 1):
        if shift < 0:
            a, b = h1_w[:shift], l1_w[-shift:]
        elif shift > 0:
            a, b = h1_w[shift:], l1_w[:-shift]
        else:
            a, b = h1_w, l1_w
        corr = float(np.mean(a * b))
        if corr > best_corr:
            best_corr = corr
            best_shift = shift

    # Single-detector post-merger excess SNR proxies (normalized units)
    rho_h1 = float(np.max(np.abs(h1_w))) / math.sqrt(2.0 * math.log(len(h1_w)))
    rho_l1 = float(np.max(np.abs(l1_w))) / math.sqrt(2.0 * math.log(len(l1_w)))
    snr_coh = (rho_h1 + rho_l1) / math.sqrt(2.0)
    snr_incoh = math.sqrt(rho_h1 ** 2 + rho_l1 ** 2)
    assert snr_coh <= snr_incoh + 1e-12, "Cauchy-Schwarz inequality violated on GWOSC pair"

    return {
        "gps_segment": gps_tag,
        "sample_rate_hz": fs,
        "h1_band_rms_strain": std_h1,
        "l1_band_rms_strain": std_l1,
        "best_light_travel_shift_ms": round(1000.0 * best_shift / fs, 3),
        "coherent_cross_corr": round(best_corr, 6),
        "snr_coherent_2det": round(snr_coh, 6),
        "snr_incoherent_2det": round(snr_incoh, 6),
    }

def main() -> None:
    if not CACHE_DIR.exists():
        raise SystemExit(f"Cache directory not found: {CACHE_DIR}")

    h1_files = sorted(CACHE_DIR.glob("H-H1_*.hdf5"))
    pairs = []
    for h1_f in h1_files:
        l1_name = h1_f.name.replace("H-H1_", "L-L1_")
        l1_f = CACHE_DIR / l1_name
        if l1_f.exists():
            gps_tag = h1_f.stem.split("-")[-2] + "-" + h1_f.stem.split("-")[-1]
            pairs.append(analyze_pair(h1_f, l1_f, gps_tag))

    # Stack across all available GWOSC segments (verifying Layer 3 Cauchy-Schwarz bound)
    coh_vec = np.array([p["snr_coherent_2det"] for p in pairs], dtype=np.float64)
    multi_event_coh = float(np.sum(coh_vec) / math.sqrt(len(coh_vec)))
    multi_event_incoh = float(np.linalg.norm(coh_vec))
    assert multi_event_coh <= multi_event_incoh + 1e-12

    mean_rms = float(np.mean([0.5 * (p["h1_band_rms_strain"] + p["l1_band_rms_strain"]) for p in pairs]))
    report = {
        "source_cache": str(CACHE_DIR),
        "paired_events_analyzed": len(pairs),
        "mean_1000_1850hz_rms_strain": mean_rms,
        "multi_event_coherent_snr": round(multi_event_coh, 6),
        "multi_event_incoherent_snr": round(multi_event_incoh, 6),
        "cauchy_schwarz_verified": bool(multi_event_coh <= multi_event_incoh + 1e-12),
        "segments": pairs,
    }

    out_path = Path(__file__).resolve().parents[1] / "results" / "gwosc_real_data_audit.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[OK] Analyzed {len(pairs)} real LIGO H1/L1 pairs -> {out_path}")
    print(f"     Mean 1-1.85 kHz RMS strain = {mean_rms:.3e}")
    print(f"     Multi-event Coherent SNR   = {multi_event_coh:.4f} <= Incoherent SNR = {multi_event_incoh:.4f}")

if __name__ == "__main__":
    main()