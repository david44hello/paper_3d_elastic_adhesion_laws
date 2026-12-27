-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.ChordMoments

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Chords

open Radial

noncomputable def kernel (a R : ℝ) (x y : R2) : ENNReal :=
  if ‖x‖^2 < a^2 ∧ ‖y‖^2 < a^2 then
    ENNReal.ofReal (((‖x‖^2-‖y‖^2)/(2*R))^2/‖x-y‖^3)
  else 0

theorem kernel_meas (a R : ℝ) : Measurable (kernel a R).uncurry := by
  unfold Function.uncurry kernel
  have h₁ : MeasurableSet {p : R2 × R2 | ‖p.1‖^2 < a^2} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h₂ : MeasurableSet {p : R2 × R2 | ‖p.2‖^2 < a^2} :=
    measurableSet_lt (by fun_prop) measurable_const
  refine Measurable.ite (h₁.inter h₂) (by fun_prop) measurable_const

theorem kernel_rot (a R θ : ℝ) (x y : R2) :
    kernel a R (rot2Equiv θ x) (rot2Equiv θ y) = kernel a R x y := by
  simp [kernel,← map_sub]

theorem norm_axes (s y : ℝ) : ‖axes.symm (s,y)‖^2 = s^2+y^2 := by
  rw [coord,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two,Real.norm_eq_abs]

theorem inner_axis (a R s y : ℝ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * kernel a R (axes.symm (s,y)) (axes.symm (s,y)+axisPoint r) =
      if s^2+y^2 < a^2 ∧ (s+r)^2+y^2 < a^2 then
        ENNReal.ofReal ((2*s+r)^2/(4*R^2)) else 0 := by
  have he : axes.symm (s,y)+axisPoint r = axes.symm (s+r,y) := by
    rw [coord,coord]
    ext i
    fin_cases i <;> simp [axisPoint]
  rw [kernel,show axes.symm (s,y)-(axes.symm (s,y)+axisPoint r) = -axisPoint r by abel,
    norm_neg, axis_norm hr,he,norm_axes,norm_axes]
  split
  · rw [← ENNReal.ofReal_mul hr.le]
    congr 1
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    field_simp
    ring
  · exact mul_zero _

theorem row (a R s y : ℝ) :
    let L := √(a^2-y^2)
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * kernel a R (axes.symm (s,y))
      (axes.symm (s,y)+axisPoint r)) =
        (Ioo (-L) L).indicator (fun z => ENNReal.ofReal (((z+L)^3-8*z^3)/(12*R^2))) s := by
  intro L
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have he (x : ℝ) : x^2+y^2 < a^2 ↔ x ∈ Ioo (-L) L := by
    rw [mem_Ioo,← abs_lt]
    unfold L
    rw [Real.lt_sqrt (abs_nonneg _),sq_abs]
    constructor <;> intro h <;> linarith
  by_cases hs : s ∈ Ioo (-L) L
  · rw [indicator_of_mem hs,← first_moment hs.2 R]
    have hx : (Ioi (0:ℝ) ∩ Iio (L-s)) = Ioo 0 (L-s) := Ioi_inter_Iio
    rw [← hx, inter_comm,← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    simp only [inner_axis a R s y hr, he s, he (s+r)]
    by_cases h : r < L-s
    · rw [indicator_of_mem (show r ∈ Iio (L-s) from h)]
      have h1 : s+r ∈ Ioo (-L) L := by
        have hr' : 0 < r := hr
        exact ⟨by linarith [hs.1],by linarith⟩
      simp [hs,h1]
    · rw [indicator_of_notMem (show r ∉ Iio (L-s) from h)]
      exact ite_eq_right (fun H => h (by linarith [H.2.2]))
  · rw [indicator_of_notMem hs]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp [inner_axis a R s y hr,he s,hs]

theorem slice {a : ℝ} (ha : 0 < a) (R y : ℝ) :
    (∫⁻ s, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * kernel a R (axes.symm (s,y))
      (axes.symm (s,y)+axisPoint r)) =
    (Ioo (-a) a).indicator (fun z => ENNReal.ofReal ((a^2-z^2)^2/(3*R^2))) y := by
  simp_rw [row]
  rw [lintegral_indicator measurableSet_Ioo]
  by_cases h : y ∈ Ioo (-a) a
  · have hp : 0 < a^2-y^2 := by nlinarith [h.1,h.2]
    rw [indicator_of_mem h,second_moment (Real.sqrt_pos.mpr hp),
      show √(a^2-y^2)^4=(a^2-y^2)^2 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt hp.le]]
  · have hn : a^2-y^2 ≤ 0 := by
      simp only [mem_Ioo,not_and_or,not_lt] at h
      rcases h with h | h <;> nlinarith
    rw [indicator_of_notMem h,Real.sqrt_eq_zero_of_nonpos hn]
    simp

theorem total {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (∫⁻ x, ∫⁻ y, kernel a R x y) = ENNReal.ofReal (32*Real.pi*a^5/(45*R^2)) := by
  rw [horizontal (kernel_meas a R) (kernel_rot a R)]
  simp_rw [slice ha]
  rw [lintegral_indicator measurableSet_Ioo,third_moment ha,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end AdhesionContactLaw.Chords
