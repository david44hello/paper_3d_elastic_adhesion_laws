-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.RadialVariation

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-- Convexity gives one-sided derivatives. The upper bound on the centered
second difference rules out a positive jump between them. -/
theorem differentiable_invCost {w b : ℝ} (hw : 0 < w) (hb : 0 < b) :
    DifferentiableAt ℝ (fun r => invCost r (r+w)) b := by
  let f := fun r => invCost r (r+w)
  have hc : ConvexOn ℝ (Ioi (0 : ℝ)) f := invCost_convex hw
  have hi : b ∈ interior (Ioi (0 : ℝ)) := by rw [isOpen_Ioi.interior_eq]; exact hb
  let L := derivWithin f (Iio b) b
  let R := derivWithin f (Ioi b) b
  have hl : Tendsto (slope f b) (𝓝[<] b) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show b ∉ Iio b from lt_irrefl _)).mp
      (hc.hasDerivWithinAt_leftDeriv_of_mem_interior hi)
  have hr : Tendsto (slope f b) (𝓝[>] b) (𝓝 R) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show b ∉ Ioi b from lt_irrefl _)).mp
      (hc.hasDerivWithinAt_rightDeriv_of_mem_interior hi)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hm : Tendsto (fun t : ℝ => b-t) (𝓝[>] (0 : ℝ)) (𝓝[<] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := b)).sub ht
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact sub_lt_self _ (show 0 < t from ht')
  have hp : Tendsto (fun t : ℝ => b+t) (𝓝[>] (0 : ℝ)) (𝓝[>] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := b)).add ht
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact lt_add_of_pos_right _ (show 0 < t from ht')
  have hlim : Tendsto (fun t => 2*t*f b / (b^2-t^2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((ht.const_mul 2).mul_const (f b)).div
      ((tendsto_const_nhds (x := b^2)).sub (ht.pow 2)) (by simp [hb.ne'])
    convert h using 1
    simp
  have hgap : R - L ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((hr.comp hp).sub (hl.comp hm)) hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht'
    have ht0 := ht'.1
    have htb := ht'.2
    have hcent : f (b+t) + f (b-t) ≤ 2/(1-(t/b)^2)*f b := invCost_centered hw ht0 htb
    have hden : 0 < b^2-t^2 := by nlinarith
    have hden' : 0 < 1-(t/b)^2 := by nlinarith [(div_lt_one hb).mpr htb, div_pos ht0 hb]
    change slope f b (b+t) - slope f b (b-t) ≤ _
    rw [slope_def_field, slope_def_field, add_sub_cancel_left, sub_right_comm b t b, sub_self,
      zero_sub, div_neg, sub_neg_eq_add, ← add_div]
    calc
      _ ≤ (2/(1-(t/b)^2)*f b - 2*f b)/t :=
        div_le_div_of_nonneg_right (by linarith) ht0.le
      _ = _ := by field_simp; ring
  have heq : R = L := le_antisymm (sub_nonpos.mp hgap)
    (hc.leftDeriv_le_rightDeriv_of_mem_interior hi)
  rw [heq] at hr
  exact (hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hl,hr⟩).differentiableAt

/-- Unit outer radius is obtained by rescaling a band of unit width.
The change of variables is regular throughout the open ratio interval. -/
theorem differentiable_kappa (E : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    DifferentiableAt ℝ (fun r => K_ring E r 1) ρ := by
  let p := fun r : ℝ => r/(1-r)
  have hden := sub_pos.mpr hρ1
  have hpos : 0 < p ρ := div_pos hρ hden
  have hdp : DifferentiableAt ℝ p ρ :=
    differentiableAt_id.div (differentiableAt_const _ |>.sub differentiableAt_id) hden.ne'
  have hJ : DifferentiableAt ℝ (fun x => invCost x (x+1)) (p ρ) :=
    differentiable_invCost zero_lt_one hpos
  have hJpos : 0 < invCost (p ρ) (p ρ+1) :=
    K_ringInvENN_toReal_pos hpos (lt_add_of_pos_right _ zero_lt_one)
  have hscaled : DifferentiableAt ℝ (fun r => (1-r) * (E / invCost (p r) (p r+1))) ρ :=
    ((differentiableAt_const _).sub differentiableAt_id).mul
      ((differentiableAt_const _).div (hJ.comp ρ hdp) hJpos.ne')
  apply hscaled.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hρ hρ1] with r hr
  have h := sub_pos.mpr hr.2
  have hrp : 0 < p r := div_pos hr.1 h
  have hs := K_ring_scale E h hrp (lt_add_of_pos_right _ zero_lt_one)
  rw [show (1-r)*p r = r from mul_div_cancel₀ _ h.ne',
      show (1-r)*(p r+1) = 1 by rw [mul_add, show (1-r)*p r = r from mul_div_cancel₀ _ h.ne']; ring] at hs
  exact hs

end AdhesionContactLaw.Radial
