-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.PlanarEnergy
public import AdhesionContactLaw.Proofs.AngularAverage
public import AdhesionContactLaw.Proofs.SonineWeber
public import AdhesionContactLaw.Proofs.RadialKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

noncomputable def angles : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi))

instance angle_probability : IsProbabilityMeasure angles where
  measure_univ := by
    rw [angles, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top]

theorem polar_form (x : R2) (hx : 0 < ‖x‖) :
    ∃ α : ℝ, x 0 = ‖x‖ * cos α ∧ x 1 = ‖x‖ * sin α := by
  have hsq : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h : (x 0/‖x‖)^2 + (x 1/‖x‖)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,← hsq,div_self (by positivity)]
  have hl : -1 ≤ x 0/‖x‖ := by nlinarith [sq_nonneg (x 1/‖x‖)]
  have hr : x 0/‖x‖ ≤ 1 := by nlinarith [sq_nonneg (x 1/‖x‖)]
  let α := Real.arccos (x 0/‖x‖)
  have hc : cos α = x 0/‖x‖ := Real.cos_arccos hl hr
  have hs : sin α = |x 1/‖x‖| := by
    rw [show α = Real.arccos (x 0/‖x‖) by rfl,Real.sin_arccos,
      show 1-(x 0/‖x‖)^2 = (x 1/‖x‖)^2 by linarith,Real.sqrt_sq_eq_abs]
  rcases le_total 0 (x 1/‖x‖) with hy|hy
  · refine ⟨α,?_,?_⟩ <;> simp [hc,hs,abs_of_nonneg hy,mul_div_cancel₀ _ hx.ne']
  · refine ⟨-α,?_,?_⟩ <;> simp [hc,hs,abs_of_nonpos hy,mul_div_cancel₀ _ hx.ne']

theorem phase {x y : R2} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ∃ δ : ℝ, ∀ θ : ℝ, ‖x - rot2Equiv θ y‖^2 =
      ‖x‖^2 + ‖y‖^2 - 2*‖x‖*‖y‖*cos (θ+δ) := by
  obtain ⟨α,hx0,hx1⟩ := polar_form x hx
  obtain ⟨β,hy0,hy1⟩ := polar_form y hy
  refine ⟨β-α,fun θ => ?_⟩
  rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, EuclideanSpace.inner_eq_star_dotProduct,
    rot2Equiv_apply, Real.cos_add, Real.sin_sub, Real.cos_sub]
  simp only [dotProduct,Fin.sum_univ_two,star_trivial,Matrix.cons_val_zero,Matrix.cons_val_one,
    hx0,hx1,hy0,hy1]
  ring

private theorem shifted_average {r R : ℝ} (hr : 0 < r) (hR : r < R) (δ : ℝ) :
    (∫⁻ θ, ENNReal.ofReal ((√(r^2+R^2-2*r*R*cos (θ+δ)))⁻¹) ∂angles) =
    ENNReal.ofReal Real.pi * G_axiENN r R := by
  have hR0 := hr.trans hR
  let f := fun θ => (√(r^2+R^2-2*r*R*cos θ))⁻¹
  have hf : Continuous f := by
    unfold f
    refine Continuous.inv₀ (by fun_prop) fun θ => ?_
    have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (mul_pos hr hR0).le
    exact (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos (sub_pos.mpr hR)])).ne'
  have hp : Function.Periodic f (2*Real.pi) := by
    intro θ
    simp [f]
  have hπ : 0 < 2*Real.pi := by positivity
  have he : (∫ θ in (0:ℝ)..2*Real.pi, f (θ+δ)) = ∫ θ in (0:ℝ)..2*Real.pi, f θ := by
    rw [intervalIntegral.integral_comp_add_right f δ,zero_add, add_comm (2*Real.pi)]
    simpa using hp.intervalIntegral_add_eq δ 0
  have hint : IntegrableOn (fun θ => f (θ+δ)) (Ioc 0 (2*Real.pi)) volume :=
    (hf.comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (2*Real.pi))] (fun θ => f (θ+δ)) :=
    Eventually.of_forall fun θ => by change 0 ≤ f (θ+δ); unfold f; positivity
  change (∫⁻ θ, ENNReal.ofReal (f (θ+δ)) ∂angles) = _
  rw [angles,lintegral_smul_measure,smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hπ.le,he,kernelENN_eq hr hR, ← boussinesq_average hr hR,
      ← ENNReal.ofReal_inv_of_pos hπ, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  unfold f
  field_simp

theorem angular_mean {x y : R2} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hne : ‖x‖ ≠ ‖y‖) :
    (∫⁻ θ, planarKernel x (rot2Equiv θ y) ∂angles) =
      ENNReal.ofReal Real.pi * G_axiENN ‖x‖ ‖y‖ := by
  obtain ⟨δ,hδ⟩ := phase hx hy
  have heq (θ : ℝ) : planarKernel x (rot2Equiv θ y) =
      ENNReal.ofReal ((√(‖x‖^2+‖y‖^2-2*‖x‖*‖y‖*cos (θ+δ)))⁻¹) := by
    have hpos : 0 < ‖x-rot2Equiv θ y‖ := by
      apply norm_pos_iff.mpr
      intro he
      apply hne
      rw [sub_eq_zero.mp he,LinearIsometryEquiv.norm_map]
    rw [← hδ,Real.sqrt_sq hpos.le,ENNReal.ofReal_inv_of_pos hpos]
    rfl
  simp_rw [heq]
  rcases lt_or_gt_of_ne hne with h|h
  · exact shifted_average hx h δ
  · rw [kernelENN_symm,add_comm (‖x‖^2),mul_right_comm 2 ‖x‖ ‖y‖]
    exact shifted_average hy h δ

end AdhesionContactLaw.Radial
