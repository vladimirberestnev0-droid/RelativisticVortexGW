import json
import math
from pathlib import Path
import numpy as np

def lorentzian_overlap(omega_true: float, gamma_true: float, omega_model: float, gamma_model: float) -> float:
    num = (gamma_true + gamma_model) / ((gamma_true + gamma_model) ** 2 + (omega_true - omega_model) ** 2)
    norm_t = 1.0 / (2.0 * gamma_true)
    norm_m = 1.0 / (2.0 * gamma_model)
    return float(num / math.sqrt(norm_t * norm_m))

def main() -> None:
    omega0 = 2.0 * math.pi * 1650.0
    gamma0 = 120.0
    kappa_true_ms2 = 0.025
    phi_sq_true = 1.0 + (kappa_true_ms2 * 1e-6) * (omega0 ** 2)
    gamma_true = gamma0 * phi_sq_true
    omega_true = math.sqrt(omega0 ** 2 - gamma_true ** 2)

    kappa_grid_ms2 = np.linspace(0.0, 0.0949, 200)
    n_events = 72
    snr_single_base = 1.35

    omega_null = math.sqrt(omega0 ** 2 - gamma0 ** 2)
    match_null = lorentzian_overlap(omega_true, gamma_true, omega_null, gamma0)

    log_likelihood = np.zeros_like(kappa_grid_ms2)
    for idx, k_ms2 in enumerate(kappa_grid_ms2):
        phi_sq_m = 1.0 + (float(k_ms2) * 1e-6) * (omega0 ** 2)
        gamma_m = gamma0 * phi_sq_m
        omega_m = math.sqrt(max(omega0 ** 2 - gamma_m ** 2, 1.0))
        match = lorentzian_overlap(omega_true, gamma_true, omega_m, gamma_m)
        log_likelihood[idx] = 0.5 * n_events * ((snr_single_base * match) ** 2 - (snr_single_base * match_null) ** 2)

    log_post = log_likelihood - np.max(log_likelihood)
    post = np.exp(log_post)
    post = post / np.trapezoid(post, kappa_grid_ms2)

    cdf = np.cumsum(post) * (kappa_grid_ms2[1] - kappa_grid_ms2[0])
    k_map = float(kappa_grid_ms2[int(np.argmax(post))])
    k_lo90 = float(kappa_grid_ms2[int(np.searchsorted(cdf, 0.05))])
    k_hi90 = float(kappa_grid_ms2[int(np.searchsorted(cdf, 0.95))])
    lnB_vs_null = float(log_likelihood[int(np.argmax(post))] - log_likelihood[0])

    assert k_lo90 <= kappa_true_ms2 <= k_hi90
    assert lnB_vs_null > 5.0

    report = {
        "n_stacked_et_events": n_events,
        "prior_range_ms2": [0.0, 0.0949],
        "injected_kappa_ms2": kappa_true_ms2,
        "recovered_kappa_map_ms2": round(k_map, 6),
        "credible_interval_90pct_ms2": [round(k_lo90, 6), round(k_hi90, 6)],
        "joint_lnB_map_vs_inviscid": round(lnB_vs_null, 4),
        "posterior_curve": [
            {"kappa_ms2": round(float(k), 6), "posterior_density": round(float(p), 6)}
            for k, p in zip(kappa_grid_ms2[::10], post[::10])
        ],
    }
    out_path = Path(__file__).resolve().parents[1] / "results" / "bayesian_kappa_posterior.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k != "posterior_curve"}, indent=2))
    print(f"[OK] Saved -> {out_path}")

if __name__ == "__main__":
    main()