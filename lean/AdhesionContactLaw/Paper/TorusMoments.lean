-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.SpectralDensity
@[expose] public section
open MeasureTheory Filter Set Topology Real UnitAddTorus
namespace AdhesionContactLaw.Paper
attribute [local instance] instMeasureSpaceUnitAddCircle

theorem torus_nonnegative_freq (u : TorusL2) :
    ∀ᵐ q ∂torusSpectrum u, 0 ≤ q := by
  have hm : MeasurableSet {q : ℝ | ¬ 0 ≤ q} := (measurableSet_le measurable_const measurable_id).compl
  rw [ae_iff,torusSpectrum,Measure.sum_apply _ hm]
  refine ENNReal.tsum_eq_zero.mpr fun m => ?_
  simp [Measure.smul_apply,Measure.dirac_apply,torusFreq_nonneg]

theorem torus_moment (u : TorusL2) {k : ℕ}
    (hi : Integrable (fun q : ℝ => q ^ k) (torusSpectrum u)) :
    spectralMoment (torusSpectrum u) k =
      ∑' m, torusFreq m ^ k * ‖mFourierCoeff (u : Torus2 → ℂ) m‖^2 := by
  unfold spectralMoment torusSpectrum
  rw [integral_sum_measure hi]
  refine tsum_congr fun m => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,mul_comm]

/-- The weak gradient and Laplacian are specified by their Fourier
coefficients. This permits exactly L² derivatives, including nonsmooth
topographies. Haar measure on the unit torus has mass one. -/
theorem torus_rms (u x y lap : TorusL2)
    (h0 : Integrable (fun q : ℝ => q ^ 0) (torusSpectrum u))
    (h2 : Integrable (fun q : ℝ => q ^ 2) (torusSpectrum u))
    (h4 : Integrable (fun q : ℝ => q ^ 4) (torusSpectrum u))
    (hx : ∀ m, mFourierCoeff (x : Torus2 → ℂ) m =
      ((2*Real.pi*(m 0:ℝ):ℝ):ℂ) * Complex.I * mFourierCoeff (u : Torus2 → ℂ) m)
    (hy : ∀ m, mFourierCoeff (y : Torus2 → ℂ) m =
      ((2*Real.pi*(m 1:ℝ):ℝ):ℂ) * Complex.I * mFourierCoeff (u : Torus2 → ℂ) m)
    (hl : ∀ m, mFourierCoeff (lap : Torus2 → ℂ) m =
      -((torusFreq m ^ 2 : ℝ):ℂ) * mFourierCoeff (u : Torus2 → ℂ) m) :
    spectralMoment (torusSpectrum u) 0 = (∫ t : Torus2, ‖u t‖ ^ 2) ∧
    spectralMoment (torusSpectrum u) 2 = (∫ t : Torus2, ‖x t‖ ^ 2 + ‖y t‖ ^ 2) ∧
    spectralMoment (torusSpectrum u) 4 = (∫ t : Torus2, ‖lap t‖ ^ 2) := by
  rw [torus_moment u h0,torus_moment u h2,torus_moment u h4]
  refine ⟨?_,?_,?_⟩
  · simpa using (hasSum_sq_mFourierCoeff u).tsum_eq
  · rw [integral_add (Lp.memLp x).norm.integrable_sq (Lp.memLp y).norm.integrable_sq,
      ← ((hasSum_sq_mFourierCoeff x).add (hasSum_sq_mFourierCoeff y)).tsum_eq]
    refine tsum_congr fun m => ?_
    rw [hx,hy,torusFreq,Real.sq_sqrt (by positivity)]
    simp only [norm_mul,mul_pow,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    ring
  · rw [← (hasSum_sq_mFourierCoeff lap).tsum_eq]
    refine tsum_congr fun m => ?_
    rw [hl,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    ring

theorem cor_2_torus {E : ℝ} (hE : 0 < E) (u : TorusL2)
    (h0 : Integrable (fun q : ℝ => q ^ 0) (torusSpectrum u))
    (h2 : Integrable (fun q : ℝ => q ^ 2) (torusSpectrum u))
    (h4 : Integrable (fun q : ℝ => q ^ 4) (torusSpectrum u))
    (hp : 0 < spectralMoment (torusSpectrum u) 4) :
    let μ := torusSpectrum u
    let a := Real.sqrt (spectralMoment μ 0)
    let b := Real.sqrt (spectralMoment μ 2)
    let c := Real.sqrt (spectralMoment μ 4)
    U_el_torusL2 E u = (E / 4) * spectralMoment μ 1 ∧
    (E / 4) * (b ^ 3 / c) = (E / 8) * (b ^ 3 / (c / 2)) ∧
    (E / 4) * (b ^ 3 / c) ≤ U_el_torusL2 E u ∧
    U_el_torusL2 E u ≤ (E / 4) * a * b := by
  have hs := torus_nonnegative_freq u
  obtain ⟨h1,hpos⟩ := spectrum_first hs h0 h2 hp
  rw [torus_energy_eq u E h1]
  exact ⟨rfl,cor2_spectral_moment_sandwich hE hs h0 h1 h2 h4 hpos hp⟩
end AdhesionContactLaw.Paper
