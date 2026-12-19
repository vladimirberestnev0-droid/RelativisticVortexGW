# RelativisticVortexGW

**Machine-checked formalization in Lean 4 / Mathlib and synchronized numerical/observational verification pipelines linking causal relativistic viscous hydrodynamics (BDNK / Israel-Stewart), binary neutron star (BNS) post-merger quadrupolar oscillation spectra, and coherent gravitational-wave Bayesian stacking.**

---

## Summary of Verified Lean 4 Modules (9 Modules, 0 `sorry`)

All modules compile cleanly under `lake build` with `autoImplicit = false` and depend strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]`:

| Layer | Lean 4 Module | Key Formalized Theorems & Witnesses |
| :--- | :--- | :--- |
| **Layer 1** (`Causal BDNK`) | `RelativisticVortexGW/Layer1_CausalBDNK/ShearCausalityBDNK.lean` | `det_shearCharacteristicMatrix`, `conformal_shear_speed_sq_invariant`, `shear_causality_from_characteristic_roots`, `witness_bdnk_shear_mode` |
| **Layer 1** (`Dissipation`) | `RelativisticVortexGW/Layer1_CausalBDNK/EnergyDissipationBDNK.lean` | `energy_deriv_from_is_system`, `energy_dissipation_newton_leibniz`, `energy_monotone_decay`, `witness_damped_is_energy_decay` |
| **Layer 1** (`Boosted Stability`) | `RelativisticVortexGW/Layer1_CausalBDNK/BoostedCausalityBDNK.lean` | `boostedDispersionPoly_eq_quadratic`, `boosted_discriminant_eq_and_nonneg`, `boosted_characteristic_speeds_causal`, `witness_boosted_bdnk_stability` |
| **Layer 1** (`Microscopic phi^2`) | `RelativisticVortexGW/Layer1_CausalBDNK/VortexRenormalizationDerivation.lean` | `period_average_cos_sq`, `vorticity_renormalization_factor_derived`, `weyl_curvature_vorticity_coupling`, `kubo_linear_term_vanishes`, `kubo_second_order_quadratic_bound` |
| **Layer 1** (`4x4 Principal Symbol`) | `RelativisticVortexGW/Layer1_CausalBDNK/VorticityRelaxation4x4BDNK.lean` | Block-diagonal 4x4 principal symbol with hyperbolic vortex relaxation field `Omega`: `det_charMatrix4x4`, `causality_all_four_modes`, `witness_4x4_vortex_relaxation_causal` |
| **Layer 2** (`BNS HMNS`) | `RelativisticVortexGW/Layer2_BNSPostMerger/HMNSFrequencyShift.lean` | `conformal_hmns_frequency_shift_down`, `hasDerivAt_hmnsWaveform`, `damped_harmonic_ode_satisfied`, `witness_hmns_quadrupole_shift` |
| **Layer 2** (`Fourier Spectrum`) | `RelativisticVortexGW/Layer2_BNSPostMerger/LorentzSpectrumFourier.lean` | `intervalIntegral_dampedCos`, `improper_fourier_dampedCos_tendsto`, `lorentzian_peak_suppression_of_phiSq_gt_one`, `witness_hmns_lorentzian_spectrum` |
| **Layer 2** (`EoS Invariance`) | `RelativisticVortexGW/Layer2_BNSPostMerger/EoSInvarianceObservables.lean` | `observable_frequency_width_invariant`, `shift_broadening_coupling_law`, `shift_broadening_eq_gamma0_sq_phi_quartic`, `witness_eos_invariant_separation` |
| **Layer 3** (`Coherent GW`) | `RelativisticVortexGW/Layer3_CoherentGW/CoherentStackingBayes.lean` | `coherentSNR_le_incoherentSNR`, `jointLogBayes_eq_sum`, `witness_et_min_stacked_events`, `dephasedLogBayesIncrement_bounds`, `witness_et_dephased_min_events` |
| **Cross-Layer Bridge** | `RelativisticVortexGW/Bridge/InterfaceBridge.lean` | `resonant_peak_scaling_by_phiSq`, `coherent_stacking_overcomes_damping_and_jitter`, `witness_cross_layer_recovery` |

---

## Visual Verification Gallery (`figures/`)

### 1. Layer 1: Perturbation Energy Balance & Lorentz-Boosted Shear Speeds
![Layer 1 Energy Balance and Boosted Dispersion](figures/fig1_layer1_energy_and_dispersion.png)

### 2. Layer 2: Damped HMNS Quadrupole Waveform & Lorentzian Spectral Shift
![Layer 2 HMNS Waveform and Lorentzian Spectrum](figures/fig2_layer2_hmns_spectrum_and_eos.png)

### 3. Layer 3: Einstein Telescope Stacking Thresholds Under Phase Decoherence
![Layer 3 Einstein Telescope Dephasing Curve](figures/fig3_layer3_et_dephasing_curve.png)

### 4. Observational Audit: LIGO BBH Null-Test & O2 Coherence Upper Bound on `kappa`
![GWOSC BBH Null Test and O2 Coherence Limit](figures/fig4_ligo_bbh_null_and_kappa_limit.png)

---

## Reproducibility & Quickstart

1. **Verify Lean 4 Formal Proofs**:
   ```bash
   lake build
   ```
2. **Run End-to-End Numerical, GWOSC & Figure Generation Suite**:
   ```bash
   python run_verification_pipelines.py
   ```
---

---

## Scope & Physical Limitations

- **Linearized Principal Symbols (3x3 and 4x4)**: Hyperbolicity and subluminal causality in VorticityRelaxation4x4BDNK.lean (block-diagonal principal symbol) and Coupled4x4Hyperbolicity.lean (non-diagonal cross-coupled cubic dispersion via IVT) are formally proved at the linearized level; full nonlinear 3+1 Sobolev well-posedness is outside the scope of this Lean 4 formalization.
- **Microscopic Renormalization Ansätze**: VortexRenormalizationDerivation.lean and TwoScaleKuboRenormalization.lean formally prove period-averaged harmonic vorticity (1/2), Kubo linear-term vanishing (eta_eff'(0) = 0), and two-scale relaxation bounds (kappa_eff = tau_1(tau_2 - tau_1)), while strong-field Weyl coupling remains an effective parameterization calibrated via Bayesian inference.
- **CoRe-Calibrated Surrogate Benchmarks**: alidate_core_nr_waveforms.py (ig7_core_nr_validation) validates the Short-Time EoS Tracker and Bayesian kappa recovery on analytical surrogate waveforms parameterized to match CoRe:THC:0018 (SLy), CoRe:BAM:0095 (APR4), and CoRe:THC:0036 (DD2) with known injected kappa_true, rather than blind ingestion of raw 3D GRMHD HDF5 files.