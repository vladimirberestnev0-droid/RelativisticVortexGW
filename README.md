# RelativisticVortexGW

Machine-checked formalization in **Lean 4 / Mathlib** and synchronized numerical verification pipelines connecting causal relativistic viscous hydrodynamics (BDNK / Israel-Stewart), binary neutron star (BNS) post-merger quadrupolar oscillation spectra, and coherent gravitational-wave Bayesian stacking.

## Repository Architecture

| Layer | Lean 4 Module | Formalized Results |
| :--- | :--- | :--- |
| **Layer 1** (`Causal BDNK`) | `RelativisticVortexGW/Layer1_CausalBDNK/ShearCausalityBDNK.lean` | 3x3 determinant derivation `det(omega I - k A) = 0`, conformal scaling invariance under `phi^2(omega) >= 1`, and subluminal front speed `(omega / k)^2 <= c^2`. |
| **Layer 1** (`Dissipation`) | `RelativisticVortexGW/Layer1_CausalBDNK/EnergyDissipationBDNK.lean` | Perturbation energy decay `E'(t) = -pi(t)^2 / eta_eff <= 0` via `HasDerivAt` and the Fundamental Theorem of Calculus (`intervalIntegral`). |
| **Layer 2** (`BNS HMNS`) | `RelativisticVortexGW/Layer2_BNSPostMerger/HMNSFrequencyShift.lean` | Damped quadrupole frequency `omega_HMNS = sqrt(omega0^2 - gamma_eff^2)` derived from the 2nd-order ODE and strict downward peak shift `omega_HMNS < omega_std` for `phi^2 > 1`. |
| **Layer 2** (`Fourier Spectrum`) | `RelativisticVortexGW/Layer2_BNSPostMerger/LorentzSpectrumFourier.lean` | Improper Fourier-Laplace cosine integral on `[0, +inf)` yielding the Lorentzian profile `gamma_eff / (gamma_eff^2 + domega^2)` and resonant peak suppression `1 / gamma_eff < 1 / gamma0`. |
| **Layer 3** (`Coherent GW`) | `RelativisticVortexGW/Layer3_CoherentGW/CoherentStackingBayes.lean` | Cauchy-Schwarz optimality in `EuclideanSpace R (Fin N)`, `sqrt(N)` coherent SNR scaling, log-Bayes additivity, and Einstein Telescope detection thresholds under Gaussian phase jitter `sigma_phi`. |
| **Cross-Layer Bridge** | `RelativisticVortexGW/Bridge/InterfaceBridge.lean` | Unified recovery condition `phi^4 < N (1 - sigma_phi^2 / 2)^2` overcoming simultaneous conformal peak suppression and phase decoherence. |

## Verification & Reproducibility

1. **Lean 4 Formal Proofs** (verified with standard axioms `[propext, Classical.choice, Quot.sound]` and zero `sorry`):
   ```bash
   lake build
   ```
2. **Numerical Verification Pipelines** (`bns_postmerger_sim/` & `gw_coherent_pipeline/`):
   ```bash
   python run_verification_pipelines.py
   ```