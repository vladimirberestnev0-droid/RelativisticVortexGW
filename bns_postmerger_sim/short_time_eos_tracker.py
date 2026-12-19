import json
import math
from pathlib import Path
import numpy as np

def fit_lorentzian_window(t_win: np.ndarray, h_win: np.ndarray, fs: float) -> tuple[float, float]:
    n = len(h_win)
    spec = np.fft.fft(h_win)
    filt = np.zeros(n, dtype=np.float64)
    filt[0] = 1.0
    if n % 2 == 0:
        filt[n // 2] = 1.0
        filt[1 : n // 2] = 2.0
    else:
        filt[1 : (n + 1) // 2] = 2.0
    z = np.fft.ifft(spec * filt)

    env = np.abs(z) + 1e-30
    phase = np.unwrap(np.angle(z))
    t_rel = t_win - t_win[0]

    m0, m1 = int(0.15 * n), int(0.85 * n)
    omega_inst = float(np.polyfit(t_rel[m0:m1], phase[m0:m1], 1)[0])
    gamma_inst = float(-np.polyfit(t_rel[m0:m1], np.log(env[m0:m1]), 1)[0])
    gamma_inst = max(gamma_inst, 1.0)
    return omega_inst, 2.0 * gamma_inst

def analyze_trajectory(t: np.ndarray, h: np.ndarray, fs: float, win_ms: float = 15.0, step_ms: float = 5.0) -> list[dict]:
    win_n = int(round((win_ms / 1000.0) * fs))
    step_n = int(round((step_ms / 1000.0) * fs))
    windows = []
    for start in range(0, len(t) - win_n + 1, step_n):
        sl = slice(start, start + win_n)
        omega_obs, fwhm_obs = fit_lorentzian_window(t[sl], h[sl], fs)
        omega0_sq_rec = (omega_obs ** 2) + ((fwhm_obs / 2.0) ** 2)
        windows.append({
            "t_center_ms": round(1000.0 * float(np.mean(t[sl])), 2),
            "omega_obs_rad_s": round(omega_obs, 2),
            "fwhm_obs_rad_s": round(fwhm_obs, 2),
            "reconstructed_omega0_sq": round(omega0_sq_rec, 2),
        })
    return windows

def main() -> None:
    fs = 16384.0
    t = np.linspace(0.0, 0.060, int(0.060 * fs), endpoint=False)
    omega0_true = 2.0 * math.pi * 1650.0

    gamma_t = 90.0 + 130.0 * np.exp(-t / 0.025)
    omega_t = np.sqrt(np.maximum(omega0_true ** 2 - gamma_t ** 2, 1.0))
    dt = 1.0 / fs
    h_viscous = np.exp(-np.cumsum(gamma_t) * dt) * np.cos(np.cumsum(omega_t) * dt)

    omega_mhd = omega0_true * (1.0 + 0.15 * (t / 0.060))
    h_mhd = np.exp(-60.0 * t) * np.cos(np.cumsum(omega_mhd) * dt)

    win_visc = analyze_trajectory(t, h_viscous, fs)
    win_mhd = analyze_trajectory(t, h_mhd, fs)

    o0_visc = np.array([w["reconstructed_omega0_sq"] for w in win_visc])
    o0_mhd = np.array([w["reconstructed_omega0_sq"] for w in win_mhd])

    cv_visc = float(np.std(o0_visc) / np.mean(o0_visc))
    cv_mhd = float(np.std(o0_mhd) / np.mean(o0_mhd))
    assert cv_visc < 0.01
    assert cv_mhd > 5.0 * cv_visc

    report = {
        "window_ms": 15.0,
        "step_ms": 5.0,
        "true_bare_omega0_sq": round(omega0_true ** 2, 2),
        "conformal_viscosity_regime": {
            "omega0_sq_coeff_of_variation": round(cv_visc, 6),
            "invariant_preserved": bool(cv_visc < 0.01),
            "windows": win_visc,
        },
        "mhd_eos_drift_regime": {
            "omega0_sq_coeff_of_variation": round(cv_mhd, 6),
            "eos_drift_detected": bool(cv_mhd > 0.05),
            "windows": win_mhd,
        },
    }
    out_path = Path(__file__).resolve().parents[1] / "results" / "short_time_eos_tracker.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps({
        "true_bare_omega0_sq": report["true_bare_omega0_sq"],
        "conformal_viscosity_cv": report["conformal_viscosity_regime"]["omega0_sq_coeff_of_variation"],
        "mhd_eos_drift_cv": report["mhd_eos_drift_regime"]["omega0_sq_coeff_of_variation"],
    }, indent=2))
    print(f"[OK] Saved -> {out_path}")

if __name__ == "__main__":
    main()