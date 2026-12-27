-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.Theorem4
public import AdhesionContactLaw.Proofs.TorusSobolev
@[expose] public section
open MeasureTheory Filter Set Topology Real UnitAddTorus
namespace AdhesionContactLaw.Paper
attribute [local instance] instMeasureSpaceUnitAddCircle

/-- Radial spectrum including the normalization of the spectral measure.
No angular isotropy is imposed on the two-dimensional measure. -/
noncomputable def radialSpectrum (S : Measure R2) : Measure ℝ :=
  S.map (fun q : R2 => ‖q‖)

noncomputable def fullSpectralEnergy (E : ℝ) (S : Measure R2) : ℝ :=
  ∫ q : R2, (E / 4) * ‖q‖ ∂S

noncomputable def torusSpectrum (u : TorusL2) : Measure ℝ :=
  Measure.sum (fun m : TorusIdx => ENNReal.ofReal (‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) •
    Measure.dirac (torusFreq m))

theorem spectral_density_eq (S : Measure R2) (E : ℝ) :
    fullSpectralEnergy E S = (E / 4) * spectralMoment (radialSpectrum S) 1 := by
  unfold fullSpectralEnergy spectralMoment radialSpectrum
  rw [integral_const_mul, integral_map continuous_norm.aemeasurable (by fun_prop)]
  simp

theorem torus_energy_eq (u : TorusL2) (E : ℝ)
    (hi : Integrable (fun q : ℝ => q ^ 1) (torusSpectrum u)) :
    U_el_torusL2 E u = (E / 4) * spectralMoment (torusSpectrum u) 1 := by
  unfold U_el_torusL2 spectralMoment
  unfold torusSpectrum at *
  rw [integral_sum_measure hi]
  congr 1
  refine tsum_congr fun m => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  simp [mul_comm]

theorem spectrum_first {μ : Measure ℝ} (hs : ∀ᵐ q ∂μ, 0 ≤ q)
    (h0 : Integrable (fun q : ℝ => q ^ 0) μ) (h2 : Integrable (fun q : ℝ => q ^ 2) μ)
    (hp : 0 < spectralMoment μ 4) :
    Integrable (fun q : ℝ => q ^ 1) μ ∧ 0 < spectralMoment μ 1 := by
  have hi : Integrable (fun q : ℝ => q ^ 1) μ := by
    refine (h0.add h2).mono' (by fun_prop) ?_
    filter_upwards [hs] with x hx
    simp only [Pi.add_apply, pow_one, pow_zero, Real.norm_of_nonneg hx]
    nlinarith [sq_nonneg (x-1)]
  refine ⟨hi, ?_⟩
  have hn : 0 ≤ᵐ[μ] (fun q : ℝ => q ^ 1) := by
    filter_upwards [hs] with q hq
    simpa using hq
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  have h4 : spectralMoment μ 4 = 0 := by
    unfold spectralMoment
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [hz] with x hx
    simp only [pow_one, Pi.zero_apply] at hx
    simp [hx]
  exact hp.ne' h4

/-- Corollary 2 in the spectral representation of full contact,
for continuous as well as discrete spectra. The first moment is derived. -/
theorem cor_2_full_energy {E : ℝ} (hE : 0 < E) (S : Measure R2)
    (h0 : Integrable (fun q : ℝ => q ^ 0) (radialSpectrum S))
    (h2 : Integrable (fun q : ℝ => q ^ 2) (radialSpectrum S))
    (h4 : Integrable (fun q : ℝ => q ^ 4) (radialSpectrum S))
    (hp : 0 < spectralMoment (radialSpectrum S) 4) :
    let μ := radialSpectrum S
    let a := Real.sqrt (spectralMoment μ 0)
    let b := Real.sqrt (spectralMoment μ 2)
    let c := Real.sqrt (spectralMoment μ 4)
    fullSpectralEnergy E S = (E / 4) * spectralMoment μ 1 ∧
    (E / 4) * (b ^ 3 / c) = (E / 8) * (b ^ 3 / (c / 2)) ∧
    (E / 4) * (b ^ 3 / c) ≤ fullSpectralEnergy E S ∧
    fullSpectralEnergy E S ≤ (E / 4) * a * b := by
  have hs : ∀ᵐ q ∂radialSpectrum S, 0 ≤ q :=
    (ae_map_iff continuous_norm.aemeasurable measurableSet_Ici).mpr
      (Eventually.of_forall fun _ => norm_nonneg _)
  obtain ⟨h1,hpos⟩ := spectrum_first hs h0 h2 hp
  rw [spectral_density_eq]
  exact ⟨rfl, cor2_spectral_moment_sandwich hE hs h0 h1 h2 h4 hpos hp⟩

end AdhesionContactLaw.Paper
