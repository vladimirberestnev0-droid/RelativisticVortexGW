import json
import math
from pathlib import Path
import numpy as np


def verify_layer1_bdnk_and_dissipation() -> dict:
    # Exact match with RelativisticVortexGW.Layer1 (ShearCausalityBDNK & EnergyDissipationBDNK)
    c, eps, p, eta, tau_pi = 1.0, 3.0, 1.0, 1.0, 1.0
    kappa, omega, k_wave = 4.0, 1.0, 2.0
    phi_sq = 1.0 + kappa * (omega ** 2)
    eta_eff = eta * phi_sq
    tau_eff = tau_pi * phi_sq

    v_shear_sq = eta_eff / ((eps + p) * tau_eff)
    v_bare_sq = eta / ((eps + p) * tau_pi)
    assert abs(v_shear_sq - v_bare_sq) < 1e-15, "Conformal shear speed invariance violated"
    assert v_shear_sq <= c ** 2, "Causality bound violated"
    assert abs((omega ** 2) - v_shear_sq * (k_wave ** 2)) < 1e-15, "Dispersion relation mismatch"
    assert abs((omega ** 2) - v_shear_sq * (k_wave ** 2)) < 1e-15, "Dispersion relation mismatch"
    assert abs((omega ** 2) - v_shear_sq * (k_wave ** 2)) < 1e-15, "Dispersion relation mismatch"
    assert abs((omega ** 2) - v_shear_sq * (k_wave ** 2)) < 1e-15, "Dispersion relation mismatch"

    # Analytical damped mode witness (enthalpy=1, eta_eff=1, tau_eff=0.5, k=1)
    enthalpy_w, eta_w, tau_w = 1.0, 1.0, 0.5
    t = np.linspace(0.0, math.pi, 100001)
    v_t = np.exp(-t) * (np.cos(t) + np.sin(t))
    pi_t = 2.0 * np.exp(-t) * np.sin(t)

    energy_t = 0.5 * enthalpy_w * (v_t ** 2) + (tau_w / (2.0 * eta_w)) * (pi_t ** 2)
    dissipation_t = (pi_t ** 2) / eta_w
    integrated_loss = float(np.trapezoid(dissipation_t, t))
    energy_drop = float(energy_t[0] - energy_t[-1])

    assert abs(energy_drop - integrated_loss) < 1e-9, "Newton-Leibniz energy balance mismatch"

    return {
        "phi_sq": phi_sq,
        "v_shear_sq": v_shear_sq,
        "causal_bound_satisfied": bool(v_shear_sq <= c ** 2),
        "energy_t0": float(energy_t[0]),
        "energy_t_pi": float(energy_t[-1]),
        "newton_leibniz_rel_error": abs(energy_drop - integrated_loss) / energy_drop,
    }


def verify_layer2_hmns_ode_and_fourier() -> dict:
    # Exact match with RelativisticVortexGW.Layer2 (HMNSFrequencyShift & LorentzSpectrumFourier)
    omega0, gamma0, phi_sq = 5.0, 3.0, 4.0 / 3.0
    gamma_eff = gamma0 * phi_sq
    omega_std = math.sqrt(omega0 ** 2 - gamma0 ** 2)
    omega_hmns = math.sqrt(omega0 ** 2 - gamma_eff ** 2)
    assert omega_hmns < omega_std, "Downward HMNS peak shift violated"

    # RK4 integration of h'' + 2 * gamma_eff * h' + omega0^2 * h = 0
    dt = 1e-4
    n_steps = int(12.0 / dt)
    t = np.linspace(0.0, 12.0, n_steps + 1)
    h = np.zeros_like(t)
    dh = np.zeros_like(t)
    h[0] = 2.0
    dh[0] = -2.0 * gamma_eff

    def rhs(y0: float, y1: float) -> tuple[float, float]:
        return y1, -2.0 * gamma_eff * y1 - (omega0 ** 2) * y0

    for i in range(n_steps):
        k1_0, k1_1 = rhs(h[i], dh[i])
        k2_0, k2_1 = rhs(h[i] + 0.5 * dt * k1_0, dh[i] + 0.5 * dt * k1_1)
        k3_0, k3_1 = rhs(h[i] + 0.5 * dt * k2_0, dh[i] + 0.5 * dt * k2_1)
        k4_0, k4_1 = rhs(h[i] + dt * k3_0, dh[i] + dt * k3_1)
        h[i + 1] = h[i] + (dt / 6.0) * (k1_0 + 2.0 * k2_0 + 2.0 * k3_0 + k4_0)
        dh[i + 1] = dh[i] + (dt / 6.0) * (k1_1 + 2.0 * k2_1 + 2.0 * k3_1 + k4_1)

    h_exact = 2.0 * np.exp(-gamma_eff * t) * np.cos(omega_hmns * t)
    ode_max_err = float(np.max(np.abs(h - h_exact)))
    assert ode_max_err < 1e-9, "RK4 waveform diverged from analytical solution"

    # Fourier-Laplace cosine integral at detuning domega = 3.0
    domega = 3.0
    t_f = np.linspace(0.0, 20.0, 200001)
    kernel = np.exp(-gamma_eff * t_f) * np.cos(domega * t_f)
    fourier_num = float(np.trapezoid(kernel, t_f))
    lorentzian_exact = gamma_eff / (gamma_eff ** 2 + domega ** 2)
    assert abs(fourier_num - lorentzian_exact) < 1e-7, "Lorentzian Fourier integral mismatch"

    return {
        "omega_std": omega_std,
        "omega_hmns": omega_hmns,
        "gamma_eff": gamma_eff,
        "rk4_max_abs_error": ode_max_err,
        "lorentzian_exact_detuned": lorentzian_exact,
        "fourier_numerical_detuned": fourier_num,
        "peak_suppression_ratio": (1.0 / gamma_eff) / (1.0 / gamma0),
    }


def main() -> None:
    report = {
        "layer1_causal_bdnk": verify_layer1_bdnk_and_dissipation(),
        "layer2_bns_postmerger": verify_layer2_hmns_ode_and_fourier(),
    }
    out_path = Path(__file__).resolve().parents[1] / "results" / "layer1_layer2_verification.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))
    print(f"[OK] Saved {out_path}")


if __name__ == "__main__":
    main()