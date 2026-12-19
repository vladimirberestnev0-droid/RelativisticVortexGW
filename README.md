# RelativisticVortexGW

**Machine-checked formalization in Lean 4 / Mathlib and synchronized numerical/observational verification pipelines linking causal relativistic viscous hydrodynamics (BDNK / Israel-Stewart), binary neutron star (BNS) post-merger quadrupolar oscillation spectra, and coherent gravitational-wave Bayesian stacking.**

## Repository Structure

| Layer | Lean 4 Module | Formalized Results |
| :--- | :--- | :--- |
| **Layer 1** (`Causal BDNK`) | `RelativisticVortexGW/Layer1_CausalBDNK/ShearCausalityBDNK.lean` | 3x3 determinant dispersion `det(omega I - k A) = 0`, conformal speed invariance under `phi^2(omega) >= 1`, and subluminal shear front `(omega/k)^2 <= c^2`. |
| **Layer 1** (`Dissipation`) | `RelativisticVortexGW/Layer1_CausalBDNK/EnergyDissipationBDNK.lean` | Perturbation energy decay `E'(t) = -pi(t)^2 / eta_eff <= 0` via `HasDerivAt` and Newton-Leibniz (`intervalIntegral`). |
| **Layer 1** (`Boosted Stability`) | `RelativisticVortexGW/Layer1_CausalBDNK/BoostedCausalityBDNK.lean` | Lorentz-boosted (`v != 0`) discriminant `Delta >= 0` (no unstable modes) and subluminal velocity addition `|w_+-| <= c`. |
| **Layer 1** (`Microscopic phi^2`) | `RelativisticVortexGW/Layer1_CausalBDNK/VortexRenormalizationDerivation.lean` | Derivation of `phi^2(omega) = 1 + kappa*omega^2` from period-averaged vorticity, Weyl curvature coupling, and Kubo spectral parity. |
| **Layer 2** (`BNS HMNS`) | `RelativisticVortexGW/Layer2_BNSPostMerger/HMNSFrequencyShift.lean` | Damped quadrupole frequency `omega_HMNS = sqrt(omega0^2 - gamma_eff^2) < omega_std` from 2nd-order ODE. |
| **Layer 2** (`Fourier Spectrum`) | `RelativisticVortexGW/Layer2_BNSPostMerger/LorentzSpectrumFourier.lean` | Improper Fourier-Laplace cosine integral on `[0, +inf)` yielding Lorentzian profile `gamma_eff / (gamma_eff^2 + domega^2)`. |
| **Layer 2** (`EoS Invariance`) | `RelativisticVortexGW/Layer2_BNSPostMerger/EoSInvarianceObservables.lean` | Observable invariant `omega_HMNS^2 + (FWHM / 2)^2 = omega0^2` separating conformal viscosity from nuclear EoS softening. |
| **Layer 3** (`Coherent GW`) | `RelativisticVortexGW/Layer3_CoherentGW/CoherentStackingBayes.lean` | Cauchy-Schwarz SNR optimality in `EuclideanSpace R (Fin N)` and Einstein Telescope thresholds `N_min(sigma_phi)`. |
| **Cross-Layer Bridge** | `RelativisticVortexGW/Bridge/InterfaceBridge.lean` | Unified recovery condition `phi^4 < N (1 - sigma_phi^2 / 2)^2` overcoming damping and phase jitter. |

## Verification & Reproducibility

1. **Lean 4 Build** (9 modules, 0 `sorry`, axioms `[propext, Classical.choice, Quot.sound]`):
   ```bash
   lake build
   ```
2. **End-to-End Numerical & GWOSC/LIGO Verification**:
   ```bash
   python run_verification_pipelines.py
   ```