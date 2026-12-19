import json
import math
from pathlib import Path
import numpy as np


def verify_cauchy_schwarz_snr(n_events: int = 72, rho0: float = 1.25) -> dict:
    rho = np.full(n_events, rho0, dtype=np.float64)
    snr_coh = float(np.sum(rho) / math.sqrt(n_events))
    snr_incoh = float(np.linalg.norm(rho))
    assert snr_coh <= snr_incoh + 1e-12, "Cauchy-Schwarz SNR bound violated"
    assert abs(snr_coh - math.sqrt(n_events) * rho0) < 1e-12, "Uniform sqrt(N) scaling mismatch"
    return {
        "n_events": n_events,
        "single_event_snr": rho0,
        "coherent_combined_snr": snr_coh,
        "incoherent_power_snr": snr_incoh,
        "cauchy_schwarz_tight": abs(snr_coh - snr_incoh) < 1e-12,
    }


def compute_et_dephased_stacking_curve(
    delta_lnB0: float = 0.0695,
    lnB_threshold: float = 5.0,
) -> list[dict]:
    # Matches RelativisticVortexGW.Layer3.dephasedLogBayesIncrement & witness_et_dephased_min_events
    sigma_grid = [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]
    curve = []
    for sigma in sigma_grid:
        s2 = sigma ** 2
        delta_eff = delta_lnB0 * math.exp(-s2)
        lb_lean = delta_lnB0 * (1.0 - s2)
        ub_lean = delta_lnB0 / (1.0 + s2)
        assert lb_lean - 1e-15 <= delta_eff <= ub_lean + 1e-15, "Lean exponential bounds violated"

        n_min_exact = math.ceil(lnB_threshold / delta_eff)
        n_min_guaranteed_lean = math.ceil(lnB_threshold / lb_lean) if lb_lean > 0 else None
        curve.append({
            "sigma_phi_rad": sigma,
            "delta_lnB_eff": round(delta_eff, 8),
            "lean_lower_bound": round(lb_lean, 8),
            "lean_upper_bound": round(ub_lean, 8),
            "n_min_exact": n_min_exact,
            "n_min_guaranteed_by_lean_lb": n_min_guaranteed_lean,
            "joint_lnB_at_n_min": round(n_min_exact * delta_eff, 6),
        })
    return curve


def verify_cross_layer_bridge() -> dict:
    # Matches RelativisticVortexGW.Bridge.witness_cross_layer_recovery
    kappa, omega_ref, rho_base, sigma_phi = 1.0 / 3.0, 1.0, 4.0, 0.5
    phi_sq = 1.0 + kappa * (omega_ref ** 2)
    jitter_factor = 1.0 - (sigma_phi ** 2) / 2.0
    n_events = 3
    assert (phi_sq ** 2) < n_events * (jitter_factor ** 2), "Bridge recovery threshold violated"
    recovered_snr = math.sqrt(n_events) * (rho_base / phi_sq) * math.exp(-(sigma_phi ** 2) / 2.0)
    assert recovered_snr > rho_base, "Cross-layer recovery failed"
    return {
        "phi_sq": phi_sq,
        "sigma_phi_rad": sigma_phi,
        "n_stacked": n_events,
        "baseline_snr": rho_base,
        "recovered_coherent_snr": recovered_snr,
        "recovery_verified": True,
    }


def main() -> None:
    curve = compute_et_dephased_stacking_curve()
    assert curve[0]["n_min_exact"] == 72, "Ideal ET N_min must be 72"
    report = {
        "layer3_cauchy_schwarz_snr": verify_cauchy_schwarz_snr(),
        "layer3_et_dephased_curve": curve,
        "cross_layer_bridge_recovery": verify_cross_layer_bridge(),
    }
    out_path = Path(__file__).resolve().parents[1] / "results" / "layer3_et_stacking_verification.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))
    print(f"[OK] Saved {out_path}")


if __name__ == "__main__":
    main()