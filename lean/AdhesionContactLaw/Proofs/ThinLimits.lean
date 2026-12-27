-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.ThinBounds

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

theorem logWidth_atTop : Tendsto logWidth atTop atTop :=
  Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 32)
    (tendsto_atTop_add_const_right atTop 1 tendsto_id))

theorem logWidth_sublinear :
    Tendsto (fun x : ℝ => logWidth x / (x+1)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 32)
      (tendsto_atTop_add_const_right atTop 1 tendsto_id))
  have he := h.const_mul 32
  rw [mul_zero] at he
  refine he.congr ?_
  intro x
  simp only [Function.comp_apply, id_eq, logWidth]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem band_order {x : ℝ} (_hx : 0 < x) : band 0 x ≤ band 1 x := by
  unfold band
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) ENNReal.toReal_nonneg

private theorem lower_ratio {k : ℝ} (hk : k < 1) :
    ∀ᶠ x in atTop, k < band 0 x / logWidth x := by
  obtain ⟨p,hp,hp1⟩ := exists_between (max_lt hk zero_lt_one)
  obtain ⟨X,hX,H⟩ := band_lower (lt_of_le_of_lt (le_max_right _ _) hp) hp1
  let C := band 0 X - p*logWidth X
  have hlim : Tendsto (fun x => C/logWidth x + p) atTop (𝓝 p) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop logWidth_atTop).add_const p
  have hkp : k < p := lt_of_le_of_lt (le_max_left _ _) hp
  filter_upwards [eventually_ge_atTop X, hlim.eventually (Ioi_mem_nhds hkp)] with x hx hx'
  have hlog := logWidth_pos (hX.trans_le hx)
  have hcmp : C ≤ band 0 x - p*logWidth x := H le_rfl hx hx
  refine lt_of_lt_of_le (show k < C/logWidth x + p from hx') ?_
  field_simp
  linarith

private theorem upper_ratio {k : ℝ} (hk : 1 < k) :
    ∀ᶠ x in atTop, band 1 x / logWidth x < k := by
  obtain ⟨p,hp,hpk⟩ := exists_between hk
  obtain ⟨X,hX,H⟩ := band_upper hp
  let C := band 1 X - p*logWidth X
  have hlim : Tendsto (fun x => C/logWidth x + p) atTop (𝓝 p) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop logWidth_atTop).add_const p
  filter_upwards [eventually_ge_atTop X, hlim.eventually (Iio_mem_nhds hpk)] with x hx hx'
  have hlog := logWidth_pos (hX.trans_le hx)
  have hcmp : band 1 x - p*logWidth x ≤ C := H le_rfl hx hx
  refine lt_of_le_of_lt ?_ (show C/logWidth x + p < k from hx')
  field_simp
  linarith

theorem band_ratio :
    Tendsto (fun x => band 1 x / logWidth x) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun k hk => ?_, fun _ hk => upper_ratio hk⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),lower_ratio hk] with x hx h
  exact h.trans_le (div_le_div_of_nonneg_right (band_order hx) (logWidth_pos hx).le)

theorem band_sublinear :
    Tendsto (fun x => band 1 x / (x+1)) atTop (𝓝 0) := by
  have hh := band_ratio.mul logWidth_sublinear
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact div_mul_div_cancel₀ (logWidth_pos hx).ne'

theorem band_deriv_relation {x : ℝ} (hx : 0 < x) :
    (x+1) * deriv (band 0) x = x * deriv (band 1) x + band 1 x/(x+1) := by
  let I := fun x : ℝ => invCost x (x+1)
  have hI : DifferentiableAt ℝ I x := differentiable_invCost zero_lt_one hx
  have hd (c : ℝ) : deriv (band c) x = Real.pi^2 * I x + Real.pi^2 * (x+c)*deriv I x := by
    have hh : HasDerivAt (band c) (Real.pi^2 * 1 * I x + Real.pi^2 * (x+c)*deriv I x) x :=
      (((hasDerivAt_id' x).add_const c).const_mul (Real.pi^2)).mul hI.hasDerivAt
    simpa using hh.deriv
  rw [hd, hd]
  change _ = _ + Real.pi^2*(x+1)*I x/(x+1)
  field_simp
  ring

/-- The log derivative comparison is made at kernel level. No derivative
of an asymptotic equivalence is taken. -/
theorem band_deriv_asymptotic :
    Tendsto (fun x => (x+1)*deriv (band 0) x) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro k hk
    obtain ⟨p,hp,hp1⟩ := exists_between (max_lt hk zero_lt_one)
    obtain ⟨X,hX,H⟩ := band_lower (lt_of_le_of_lt (le_max_right _ _) hp) hp1
    filter_upwards [eventually_gt_atTop X] with x hx
    have hx0 := hX.trans hx
    have h : 0 ≤ deriv (band 0 - fun y => p*logWidth y) x := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
      exact H.derivWithin_nonneg
    rw [((band_diff hx0 0).hasDerivAt.sub ((logWidth_deriv hx0).const_mul p)).deriv,
      sub_nonneg, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < x+1)] at h
    exact lt_of_lt_of_le ((le_max_left _ _).trans_lt hp) (by rwa [mul_comm])
  · intro k hk
    obtain ⟨p,hp,hpk⟩ := exists_between hk
    obtain ⟨X,hX,H⟩ := band_upper hp
    have hlim : Tendsto (fun x => x/(x+1)*p + band 1 x/(x+1)) atTop (𝓝 p) := by
      simpa using (tendsto_unit_ratio.mul_const p).add band_sublinear
    filter_upwards [eventually_gt_atTop X,hlim.eventually (Iio_mem_nhds hpk)] with x hx ht
    have hx0 := hX.trans hx
    have h : deriv (band 1 - fun y => p*logWidth y) x ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
      exact H.derivWithin_nonpos
    rw [((band_diff hx0 1).hasDerivAt.sub ((logWidth_deriv hx0).const_mul p)).deriv,
      sub_nonpos, ← mul_div_assoc, mul_one] at h
    rw [band_deriv_relation hx0]
    apply lt_of_le_of_lt _ (show x/(x+1)*p + band 1 x/(x+1) < k from ht)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h hx0.le) le_rfl

end AdhesionContactLaw.Radial
