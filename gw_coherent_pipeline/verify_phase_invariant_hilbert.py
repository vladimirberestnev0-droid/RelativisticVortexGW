import json
import math
from pathlib import Path
import numpy as np

def analytic_signal_fft(x: np.ndarray) -> np.ndarray:
    n = len(x)
    spec = np.fft.fft(x)
    h = np.zeros(n, dtype=np.float64)
    if n % 2 == 0:
        h[0] = 1.0
        h[n // 2] = 1.0
        h[1 : n // 2] = 2.0
    else:
        h[0] = 1.0
        h[1 : (n + 1) // 2] = 2.0
    return np.fft.ifft(spec * h)

def main() -> None:
    rng = np.random.default_rng(42)
    n_events = 72
    fs = 8192.0
    t = np.linspace(0.0, 0.10, int(0.10 * fs), endpoint=False)
    f_hmns = 1550.0
    gamma_eff = 35.0
    rho0_target = 1.25

    # Reference zero-phase analytic template
    env = np.exp(-gamma_eff * t)
    h_ref = env * np.cos(2.0 * math.pi * f_hmns * t)
    h_ref = h_ref / np.linalg.norm(h_ref)
    z_ref = analytic_signal_fft(h_ref)

    random_phases = rng.uniform(0.0, 2.0 * math.pi, size=n_events)
    unaligned_snrs = []
    hilbert_aligned_snrs = []
    residual_phase_errors = []

    for phi in random_phases:
        # Noiseless + weak-noise event check (sigma_noise = 0.05) to verify residual phase jitter < 0.2 rad
        sig = rho0_target * (env * np.cos(2.0 * math.pi * f_hmns * t + phi)) / np.linalg.norm(env * np.cos(2.0 * math.pi * f_hmns * t))
        noise = rng.normal(0.0, 0.05 / math.sqrt(len(t)), size=len(t))
        d = sig + noise

        # 1. Naive real projection without phase alignment
        unaligned_snrs.append(float(np.dot(d, h_ref)))

        # 2. Complex analytic correlation z_i = <d, z_ref*> -> estimate phase & align
        z_d = analytic_signal_fft(d)
        corr_complex = complex(np.vdot(z_ref, z_d)) / 2.0
        phi_est = math.atan2(corr_complex.imag, corr_complex.real)
        aligned_val = float((corr_complex * complex(math.cos(-phi_est), math.sin(-phi_est))).real)
        hilbert_aligned_snrs.append(aligned_val)

        # Wrapped phase residual error
        err = (phi_est - phi + math.pi) % (2.0 * math.pi) - math.pi
        residual_phase_errors.append(err)

    snr_coh_naive = float(np.sum(unaligned_snrs) / math.sqrt(n_events))
    snr_coh_hilbert = float(np.sum(hilbert_aligned_snrs) / math.sqrt(n_events))
    ideal_sqrtN_snr = math.sqrt(n_events) * rho0_target
    sigma_phi_res = float(np.std(residual_phase_errors))

    assert sigma_phi_res < 0.2, f"Residual phase jitter too large: {sigma_phi_res}"
    assert snr_coh_hilbert > 0.98 * ideal_sqrtN_snr, "Hilbert alignment failed to recover sqrt(N) SNR"

    report = {
        "n_events": n_events,
        "ideal_sqrtN_snr": round(ideal_sqrtN_snr, 4),
        "naive_unaligned_coherent_snr": round(snr_coh_naive, 4),
        "hilbert_aligned_coherent_snr": round(snr_coh_hilbert, 4),
        "recovery_efficiency": round(snr_coh_hilbert / ideal_sqrtN_snr, 6),
        "residual_phase_jitter_rad": round(sigma_phi_res, 6),
        "lean_96pct_retention_bound_satisfied": bool(math.exp(-sigma_phi_res ** 2) >= 0.96),
    }

    out_path = Path(__file__).resolve().parents[1] / "results" / "hilbert_phase_stacking.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))
    print(f"[OK] Saved -> {out_path}")

if __name__ == "__main__":
    main()