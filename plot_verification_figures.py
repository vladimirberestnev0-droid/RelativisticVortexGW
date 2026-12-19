import json
import math
from pathlib import Path
import numpy as np

try:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
except ImportError as exc:
    raise SystemExit("Требуется matplotlib: установите через 'py -m pip install matplotlib'") from exc

ROOT = Path(__file__).resolve().parent
RESULTS_DIR = ROOT / "results"
FIGURES_DIR = ROOT / "figures"
FIGURES_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "figure.dpi": 150,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.3,
    "grid.linestyle": "--",
})

def save_fig(fig: plt.Figure, stem: str) -> None:
    png_path = FIGURES_DIR / f"{stem}.png"
    pdf_path = FIGURES_DIR / f"{stem}.pdf"
    fig.tight_layout()
    fig.savefig(png_path, bbox_inches="tight")
    fig.savefig(pdf_path, bbox_inches="tight")
    plt.close(fig)
    print(f"[OK] Saved {png_path.name} & {pdf_path.name}")

def plot_layer1(l12_data: dict) -> None:
    l1 = l12_data["layer1_causal_bdnk"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.3))

    # Panel A: Newton-Leibniz energy dissipation on [0, pi]
    t = np.linspace(0.0, math.pi, 500)
    v_t = np.exp(-t) * (np.cos(t) + np.sin(t))
    pi_t = 2.0 * np.exp(-t) * np.sin(t)
    energy_t = 0.5 * (v_t ** 2) + 0.25 * (pi_t ** 2)
    cum_loss = l1["energy_t0"] - energy_t

    ax1.plot(t, energy_t, color="#1f77b4", lw=2.2, label=r"$E(t) = \frac{1}{2}h v^2 + \frac{\tau_{\mathrm{eff}}}{2\eta_{\mathrm{eff}}}\pi^2$")
    ax1.plot(t, cum_loss, color="#d62728", lw=2.0, ls="--", label=r"$\int_0^t (\pi^2 / \eta_{\mathrm{eff}})\,d\tau$")
    ax1.axhline(l1["energy_t0"], color="gray", lw=1.0, ls=":")
    ax1.set_title("Layer 1: BDNK / IS Perturbation Energy Balance")
    ax1.set_xlabel(r"Time $t$ (dimensionless units)")
    ax1.set_ylabel(r"Energy density $E(t)$")
    ax1.legend(loc="center right")

    # Panel B: Relativistic boosted characteristic speeds w_+(v) and w_-(v)
    v_grid = np.linspace(-0.99, 0.99, 400)
    v_s = math.sqrt(l1["v_shear_sq"])  # 0.5 c
    w_plus = (v_grid + v_s) / (1.0 + v_grid * v_s)
    w_minus = (v_grid - v_s) / (1.0 - v_grid * v_s)

    w_plus_06 = l1.get("boosted_v_06c_w_plus", (0.6 + v_s) / (1.0 + 0.6 * v_s))
    w_minus_06 = l1.get("boosted_v_06c_w_minus", (0.6 - v_s) / (1.0 - 0.6 * v_s))

    ax2.plot(v_grid, w_plus, color="#2ca02c", lw=2.2, label=r"$w_+(v) = \frac{v + v_s}{1 + v v_s / c^2}$")
    ax2.plot(v_grid, w_minus, color="#9467bd", lw=2.2, label=r"$w_-(v) = \frac{v - v_s}{1 - v v_s / c^2}$")
    ax2.axhline(1.0, color="black", lw=1.2, ls="-.", label=r"Causality bound $\pm c$")
    ax2.axhline(-1.0, color="black", lw=1.2, ls="-.")
    ax2.scatter([0.6, 0.6], [w_plus_06, w_minus_06],
                color="#ff7f0e", zorder=5, s=45, label=r"Lean witness ($v = 0.6c$)")
    ax2.set_title(r"Layer 1: Lorentz-Boosted Shear Speeds ($v_s = 0.5c$)")
    ax2.set_xlabel(r"Background fluid boost $v / c$")
    ax2.set_ylabel(r"Characteristic speed $w_\pm / c$")
    ax2.set_ylim(-1.18, 1.18)
    ax2.legend(loc="upper left")

    save_fig(fig, "fig1_layer1_energy_and_dispersion")

def plot_layer2(l12_data: dict) -> None:
    l2 = l12_data["layer2_bns_postmerger"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.3))

    omega_std = l2["omega_std"]
    omega_hmns = l2["omega_hmns"]
    gamma0 = 3.0
    gamma_eff = l2["gamma_eff"]

    # Panel A: Damped HMNS quadrupole waveform h(t)
    t = np.linspace(0.0, 1.8, 600)
    h_t = 2.0 * np.exp(-gamma_eff * t) * np.cos(omega_hmns * t)
    env = 2.0 * np.exp(-gamma_eff * t)

    ax1.plot(t, h_t, color="#1f77b4", lw=2.0, label=r"$h(t) = A e^{-\gamma_{\mathrm{eff}} t}\cos(\omega_{\mathrm{HMNS}} t)$")
    ax1.plot(t, env, color="#ff7f0e", lw=1.4, ls="--", label=r"Envelope $\pm A e^{-\gamma_{\mathrm{eff}} t}$")
    ax1.plot(t, -env, color="#ff7f0e", lw=1.4, ls="--")
    ax1.set_title(rf"Layer 2: Damped HMNS Mode ($\omega_{{\mathrm{{HMNS}}}}={omega_hmns:.1f}, \gamma_{{\mathrm{{eff}}}}={gamma_eff:.1f}$)")
    ax1.set_xlabel(r"Post-merger time $t$")
    ax1.set_ylabel(r"Strain amplitude $h(t)$")
    ax1.legend(loc="upper right")

    # Panel B: Lorentzian power/cosine spectral profile shift & broadening
    w = np.linspace(0.0, 10.0, 600)
    spec_std = gamma0 / (gamma0 ** 2 + (w - omega_std) ** 2)
    spec_hmns = gamma_eff / (gamma_eff ** 2 + (w - omega_hmns) ** 2)

    ax2.plot(w, spec_std, color="#7f7f7f", lw=2.0, ls="--", label=rf"Classical ($\omega_{{\mathrm{{std}}}}={omega_std:.1f}, \gamma_0={gamma0:.1f}$)")
    ax2.plot(w, spec_hmns, color="#d62728", lw=2.3, label=rf"Conformal ($\omega_{{\mathrm{{HMNS}}}}={omega_hmns:.1f}, \gamma_{{\mathrm{{eff}}}}={gamma_eff:.1f}$)")
    ax2.scatter([omega_hmns + 3.0], [l2["lorentzian_exact_detuned"]], color="#1f77b4", zorder=5, s=50,
                label=rf"Fourier check ($\Delta\omega=3 \Rightarrow L={l2['lorentzian_exact_detuned']:.2f}$)")
    ax2.axvline(omega_std, color="#7f7f7f", lw=0.9, ls=":")
    ax2.axvline(omega_hmns, color="#d62728", lw=0.9, ls=":")
    ax2.set_title("Layer 2: Lorentzian Peak Shift & Broadening")
    ax2.set_xlabel(r"Angular frequency $\omega$")
    ax2.set_ylabel(r"Spectral density $L(\gamma, \omega - \omega_{\mathrm{peak}})$")
    ax2.legend(loc="upper right")

    save_fig(fig, "fig2_layer2_hmns_spectrum_and_eos")

def plot_layer3(l3_data: dict) -> None:
    curve = l3_data["layer3_et_dephased_curve"]
    sigmas = [row["sigma_phi_rad"] for row in curve]
    n_exact = [row["n_min_exact"] for row in curve]
    n_lean = [row["n_min_guaranteed_by_lean_lb"] for row in curve]

    fig, ax = plt.subplots(figsize=(7.2, 4.4))
    ax.plot(sigmas, n_exact, "o-", color="#1f77b4", lw=2.2, markersize=6,
            label=r"Exact Gaussian decoherence $N_{\min}^{\mathrm{exact}}(\sigma_\phi)$")
    ax.plot(sigmas, n_lean, "s--", color="#d62728", lw=2.0, markersize=6,
            label=r"Conservative Lean 4 guarantee $N_{\min}^{\mathrm{Lean}}(\sigma_\phi)$")

    for s, ne, nl in zip(sigmas, n_exact, n_lean):
        if s in (0.0, 0.3, 0.5, 0.7):
            ax.annotate(f"{ne}", (s, ne), textcoords="offset points", xytext=(0, -14), ha="center", color="#1f77b4", fontsize=8.5)
            if nl != ne:
                ax.annotate(f"{nl}", (s, nl), textcoords="offset points", xytext=(0, 7), ha="center", color="#d62728", fontsize=8.5)

    ax.set_title(r"Layer 3: Einstein Telescope Stacking Threshold ($\Delta\ln\mathcal{B}_0 = 0.0695, \ln\mathcal{B}_{\mathrm{th}} = 5.0$)")
    ax.set_xlabel(r"Phase alignment jitter $\sigma_\phi$ (rad)")
    ax.set_ylabel(r"Minimum stacked BNS events $N_{\min}$")
    ax.set_ylim(60, 155)
    ax.legend(loc="upper left")

    save_fig(fig, "fig3_layer3_et_dephasing_curve")

def plot_layer4_gwosc(bbh_data: dict) -> None:
    bbh_list = bbh_data["all_bbh_segments"]
    null_info = bbh_data["bbh_null_test"]
    lim_info = bbh_data["o2_noise_floor_and_kappa_limit"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.5))

    # Panel A: BBH null test z-scores across 15 LIGO H1/L1 pairs
    names = [r["event"].replace("_32s", " (32s)") for r in bbh_list]
    z_vals = [r["coherent_z_score"] for r in bbh_list]
    colors = ["#d62728" if z > 4.5 else "#1f77b4" for z in z_vals]

    y_pos = np.arange(len(names))
    ax1.barh(y_pos, z_vals, color=colors, alpha=0.85, height=0.68)
    ax1.axvline(null_info["median_bbh_z_score"], color="#2ca02c", lw=2.0, ls="-",
                label=rf"BBH median $z = {null_info['median_bbh_z_score']:.2f}$")
    ax1.axvline(null_info["expected_white_noise_max_z"], color="black", lw=1.4, ls="--",
                label=rf"Gaussian $\mathbb{{E}}[\max|z|] = {null_info['expected_white_noise_max_z']:.2f}$")
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(names, fontsize=8)
    ax1.invert_yaxis()
    ax1.set_xlabel(r"Coherent H1–L1 cross-correlation $z$-score ($1.0\text{--}1.85\text{ kHz}$)")
    ax1.set_title("GWOSC Audit: BBH Null-Test Across 15 LIGO Pairs")
    ax1.legend(loc="lower right")

    # Panel B: Relaxation time tau_eff(kappa) and O2 coherence upper bound
    omega_hmns = lim_info["omega_hmns_rad_s"]
    tau0_ms = 10.0  # 10 ms
    k_limit = lim_info["kappa_upper_limit_ms2"]  # ms^2
    k_grid = np.linspace(0.0, 0.13, 300)  # ms^2
    tau_eff_ms = tau0_ms * (1.0 + (k_grid * 1e-6) * (omega_hmns ** 2))

    ax2.plot(k_grid, tau_eff_ms, color="#1f77b4", lw=2.2, label=r"$\tau_{\mathrm{eff}}(\kappa) = \tau_0 (1 + \kappa \omega_{\mathrm{HMNS}}^2)$")
    ax2.axhline(100.0, color="#d62728", lw=1.8, ls="--", label=r"Post-merger coherence window $T_{\mathrm{win}} = 100\text{ ms}$")
    ax2.axvline(k_limit, color="#ff7f0e", lw=1.8, ls="-.",
                label=rf"Upper bound $\kappa \leq {k_limit:.4f}\text{{ ms}}^2$ ($\varphi^2 \leq 10$)")
    ax2.fill_between(k_grid, 0, 140, where=(k_grid <= k_limit), color="#2ca02c", alpha=0.10)
    ax2.set_xlim(0.0, 0.13)
    ax2.set_ylim(0.0, 135.0)
    ax2.set_title(r"LIGO O2 Calibration: Coherence Bound on $\kappa$ ($f_{\mathrm{HMNS}}=1550\text{ Hz}$)")
    ax2.set_xlabel(r"Conformal viscosity coupling $\kappa$ ($\mathrm{ms}^2$)")
    ax2.set_ylabel(r"Effective relaxation time $\tau_{\mathrm{eff}}$ (ms)")
    ax2.legend(loc="upper left")

    save_fig(fig, "fig4_ligo_bbh_null_and_kappa_limit")

def plot_layer5_tracker_and_bayes(tracker_data: dict, bayes_data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.4))

    # Panel A: Short-Time EoS Invariant Tracker omega_0^2(t_k)
    true_o0 = tracker_data["true_bare_omega0_sq"] / 1e8
    w_visc = tracker_data["conformal_viscosity_regime"]["windows"]
    w_mhd = tracker_data["mhd_eos_drift_regime"]["windows"]

    t_v = [w["t_center_ms"] for w in w_visc]
    o_v = [w["reconstructed_omega0_sq"] / 1e8 for w in w_visc]
    t_m = [w["t_center_ms"] for w in w_mhd]
    o_m = [w["reconstructed_omega0_sq"] / 1e8 for w in w_mhd]

    ax1.plot(t_v, o_v, "o-", color="#1f77b4", lw=2.2,
             label=rf"Conformal viscosity ($\mathrm{{CV}}={tracker_data['conformal_viscosity_regime']['omega0_sq_coeff_of_variation']:.1e}$)")
    ax1.plot(t_m, o_m, "s--", color="#d62728", lw=2.0,
             label=rf"MHD / EoS drift ($\mathrm{{CV}}={tracker_data['mhd_eos_drift_regime']['omega0_sq_coeff_of_variation']:.3f}$)")
    ax1.axhline(true_o0, color="black", lw=1.2, ls=":", label=r"True bare EoS $\omega_0^2$")
    ax1.set_title(r"Short-Time EoS Tracker: $\omega_0^2(t_k) = \omega_{\mathrm{HMNS}}^2 + (\mathrm{FWHM}/2)^2$")
    ax1.set_xlabel(r"Window center time $t_k$ (ms)")
    ax1.set_ylabel(r"Reconstructed $\omega_0^2$ ($10^8\,\mathrm{rad}^2/\mathrm{s}^2$)")
    ax1.legend(loc="upper left")

    # Panel B: Hierarchical Bayesian Posterior P(kappa | {d_i})
    curve = bayes_data["posterior_curve"]
    k_vals = [row["kappa_ms2"] for row in curve]
    p_vals = [row["posterior_density"] for row in curve]
    k_map = bayes_data["recovered_kappa_map_ms2"]
    k_true = bayes_data["injected_kappa_ms2"]
    ci_lo, ci_hi = bayes_data["credible_interval_90pct_ms2"]

    ax2.plot(k_vals, p_vals, "o-", color="#2ca02c", lw=2.2, markersize=4,
             label=rf"ET posterior ($N={bayes_data['n_stacked_et_events']}, \ln\mathcal{{B}}={bayes_data['joint_lnB_map_vs_inviscid']:.1f}$)")
    ax2.axvline(k_true, color="black", lw=1.5, ls="--", label=rf"Injected $\kappa_{{\mathrm{{true}}}} = {k_true:.3f}\text{{ ms}}^2$")
    ax2.axvline(k_map, color="#1f77b4", lw=1.8, ls="-", label=rf"MAP $\kappa_{{\mathrm{{MAP}}}} = {k_map:.4f}\text{{ ms}}^2$")
    ax2.axvspan(ci_lo, ci_hi, color="#2ca02c", alpha=0.15, label=rf"90% CI $[{ci_lo:.4f}, {ci_hi:.4f}]\text{{ ms}}^2$")
    ax2.set_title(r"Hierarchical Bayesian Inference on $\kappa \in [0, 0.0949]\,\mathrm{ms}^2$")
    ax2.set_xlabel(r"Conformal viscosity coupling $\kappa$ ($\mathrm{ms}^2$)")
    ax2.set_ylabel(r"Posterior probability density $P(\kappa \mid \{d_i\})$")
    ax2.legend(loc="upper right")

    save_fig(fig, "fig5_tracker_and_kappa_posterior")

def plot_layer5_tracker_and_bayes(tracker_data: dict, bayes_data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.4))

    true_o0 = tracker_data["true_bare_omega0_sq"] / 1e8
    w_visc = tracker_data["conformal_viscosity_regime"]["windows"]
    w_mhd = tracker_data["mhd_eos_drift_regime"]["windows"]

    t_v = [w["t_center_ms"] for w in w_visc]
    o_v = [w["reconstructed_omega0_sq"] / 1e8 for w in w_visc]
    t_m = [w["t_center_ms"] for w in w_mhd]
    o_m = [w["reconstructed_omega0_sq"] / 1e8 for w in w_mhd]

    ax1.plot(t_v, o_v, "o-", color="#1f77b4", lw=2.2,
             label=rf"Conformal viscosity ($\mathrm{{CV}}={tracker_data['conformal_viscosity_regime']['omega0_sq_coeff_of_variation']:.1e}$)")
    ax1.plot(t_m, o_m, "s--", color="#d62728", lw=2.0,
             label=rf"MHD / EoS drift ($\mathrm{{CV}}={tracker_data['mhd_eos_drift_regime']['omega0_sq_coeff_of_variation']:.3f}$)")
    ax1.axhline(true_o0, color="black", lw=1.2, ls=":", label=r"True bare EoS $\omega_0^2$")
    ax1.set_title(r"Short-Time EoS Tracker: $\omega_0^2(t_k) = \omega_{\mathrm{HMNS}}^2 + (\mathrm{FWHM}/2)^2$")
    ax1.set_xlabel(r"Window center time $t_k$ (ms)")
    ax1.set_ylabel(r"Reconstructed $\omega_0^2$ ($10^8\,\mathrm{rad}^2/\mathrm{s}^2$)")
    ax1.legend(loc="upper left")

    curve = bayes_data["posterior_curve"]
    k_vals = [row["kappa_ms2"] for row in curve]
    p_vals = [row["posterior_density"] for row in curve]
    k_map = bayes_data["recovered_kappa_map_ms2"]
    k_true = bayes_data["injected_kappa_ms2"]
    ci_lo, ci_hi = bayes_data["credible_interval_90pct_ms2"]

    ax2.plot(k_vals, p_vals, "o-", color="#2ca02c", lw=2.2, markersize=4,
             label=rf"ET posterior ($N={bayes_data['n_stacked_et_events']}, \ln\mathcal{{B}}={bayes_data['joint_lnB_map_vs_inviscid']:.1f}$)")
    ax2.axvline(k_true, color="black", lw=1.5, ls="--", label=rf"Injected $\kappa_{{\mathrm{{true}}}} = {k_true:.3f}\text{{ ms}}^2$")
    ax2.axvline(k_map, color="#1f77b4", lw=1.8, ls="-", label=rf"MAP $\kappa_{{\mathrm{{MAP}}}} = {k_map:.4f}\text{{ ms}}^2$")
    ax2.axvspan(ci_lo, ci_hi, color="#2ca02c", alpha=0.15, label=rf"90% CI $[{ci_lo:.4f}, {ci_hi:.4f}]\text{{ ms}}^2$")
    ax2.set_title(r"Hierarchical Bayesian Inference on $\kappa \in [0, 0.0949]\,\mathrm{ms}^2$")
    ax2.set_xlabel(r"Conformal viscosity coupling $\kappa$ ($\mathrm{ms}^2$)")
    ax2.set_ylabel(r"Posterior probability density $P(\kappa \mid \{d_i\})$")
    ax2.legend(loc="upper right")

    save_fig(fig, "fig5_tracker_and_kappa_posterior")

def plot_layer6_hilbert_stacking(hilbert_data: dict) -> None:
    fig, ax = plt.subplots(figsize=(7.6, 4.3))

    labels = [
        "Naive Unaligned\n(Random Coalescence Phases)",
        "Hilbert Analytic\nPhase-Aligned Stacking",
        r"Theoretical Ideal $\sqrt{N}\rho_0$" + f"\n(N = {hilbert_data['n_events']})"
    ]
    values = [
        hilbert_data["naive_unaligned_coherent_snr"],
        hilbert_data["hilbert_aligned_coherent_snr"],
        hilbert_data["ideal_sqrtN_snr"]
    ]
    colors = ["#d62728", "#2ca02c", "#1f77b4"]

    bars = ax.bar(labels, values, color=colors, width=0.52, alpha=0.88)
    ax.axhline(0.0, color="black", lw=1.0)
    ax.axhline(0.96 * hilbert_data["ideal_sqrtN_snr"], color="#ff7f0e", lw=1.5, ls="--",
               label=rf"Lean 4 retention bound ($\geq 96\%$, $\sigma_{{\phi,\mathrm{{res}}}}={hilbert_data['residual_phase_jitter_rad']:.4f}\text{{ rad}}$)")

    for bar, val in zip(bars, values):
        y_off = 0.35 if val >= 0 else -0.85
        ax.text(bar.get_x() + bar.get_width() / 2.0, val + y_off, f"{val:.2f}",
                ha="center", va="bottom", fontweight="bold", fontsize=9.5)

    ax.set_ylim(-2.0, 14.5)
    ax.set_ylabel(r"Combined Coherent $\mathrm{SNR}_{\mathrm{coh}}$")
    ax.set_title(rf"Layer 3: Phase-Invariant Hilbert Stacking (Recovery = {100.0 * hilbert_data['recovery_efficiency']:.2f}%)")
    ax.legend(loc="upper left")

    save_fig(fig, "fig6_hilbert_phase_stacking")

def main() -> None:
    l12 = json.loads((RESULTS_DIR / "layer1_layer2_verification.json").read_text(encoding="utf-8"))
    l3 = json.loads((RESULTS_DIR / "layer3_et_stacking_verification.json").read_text(encoding="utf-8"))
    bbh = json.loads((RESULTS_DIR / "bbh_null_and_bns_kappa_limits.json").read_text(encoding="utf-8"))

    plot_layer1(l12)
    plot_layer2(l12)
    plot_layer3(l3)
    plot_layer4_gwosc(bbh)
    trk = json.loads((RESULTS_DIR / "short_time_eos_tracker.json").read_text(encoding="utf-8"))
    bys = json.loads((RESULTS_DIR / "bayesian_kappa_posterior.json").read_text(encoding="utf-8"))
    hlb = json.loads((RESULTS_DIR / "hilbert_phase_stacking.json").read_text(encoding="utf-8"))
    plot_layer5_tracker_and_bayes(trk, bys)
    plot_layer6_hilbert_stacking(hlb)
    trk = json.loads((RESULTS_DIR / "short_time_eos_tracker.json").read_text(encoding="utf-8"))
    bys = json.loads((RESULTS_DIR / "bayesian_kappa_posterior.json").read_text(encoding="utf-8"))
    plot_layer5_tracker_and_bayes(trk, bys)
    print(f"[PASS] All 6 publication figures (PNG + PDF) saved in {FIGURES_DIR}")

if __name__ == "__main__":
    main()