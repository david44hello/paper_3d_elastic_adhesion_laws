-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Annulus
public import AdhesionContactLaw.Proofs.ThinRates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

theorem outer_hasDeriv {E : ℝ} (hE : 0 < E) (b a : ℝ) (hb : 0 < b) (hba : b < a) :
    HasDerivAt (fun A => K_ring E b A) (4*Real.pi*a*outerRate E b a) a := by
  have ha := hb.trans hba
  have hd := differentiable_kappa E (div_pos hb ha) ((div_lt_one ha).mpr hba)
  have h := (annulus_rim_response hE hb hba hd).1
  unfold outerRate
  rw [mul_div_cancel₀ _ (by positivity : 4*Real.pi*a ≠ 0)]
  exact h.differentiableAt.hasDerivAt

theorem rates_eq {E b a : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a) :
    let κ := fun r => K_ring E r 1
    let ρ := b/a
    innerRate E b a = -deriv κ ρ / (4*Real.pi*b) ∧
    outerRate E b a = (κ ρ - ρ*deriv κ ρ)/(4*Real.pi*a) ∧
    0 < innerRate E b a ∧ innerRate E b a < outerRate E b a := by
  intro κ ρ
  have ha := hb.trans hba
  have hρ := div_pos hb ha
  have hρ1 := (div_lt_one ha).mpr hba
  obtain ⟨hout,hin,_,hlt,_⟩ := annulus_rim_response hE hb hba (differentiable_kappa E hρ hρ1)
  have ho : outerRate E b a = (κ ρ - ρ * deriv κ ρ) / (4*Real.pi*a) := by
    unfold outerRate
    rw [hout.deriv, mul_div_cancel_left₀ _ (by positivity : 4*Real.pi*a ≠ 0)]
  have hi : innerRate E b a = -deriv κ ρ / (4*Real.pi*b) := by
    unfold innerRate
    rw [hin.deriv, neg_neg, mul_div_cancel_left₀ _ (by positivity : 4*Real.pi*b ≠ 0)]
  refine ⟨hi,ho,?_,?_⟩
  · rw [hi]
    exact div_pos (neg_pos.mpr (kappa_deriv_neg hE hρ hρ1)) (by positivity)
  · rw [hi,ho]
    exact hlt

theorem outer_pos {E : ℝ} (hE : 0 < E) (b a : ℝ) (hb : 0 < b) (hba : b < a) :
    0 < outerRate E b a := by
  obtain ⟨_,_,hi,ho⟩ := rates_eq hE hb hba
  exact hi.trans ho

theorem absolute_force_rate {E w a : ℝ} (hE : 0 < E) (hw : 0 < w) (ha : 0 < a) :
    Tendsto (fun t => ringForce E w (a-t) a / √t) (𝓝[>] (0:ℝ))
      (𝓝 (√(4*Real.pi^3*E*w*a^2))) := by
  have hG := thin_outer ha hE (outerRate E) (outer_hasDeriv hE)
  have h := ((hG.inv₀ one_ne_zero).const_mul (4*Real.pi^3*E*w*a^2)).sqrt
  rw [inv_one, mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)] with t ht hta
  have ht0 : 0 < t := ht
  have hK : 0 < K_ring E (a-t) a := div_pos hE
    (K_ringInvENN_toReal_pos (sub_pos.mpr hta) (sub_lt_self a ht0))
  have hG' := outer_pos hE _ _ (sub_pos.mpr hta) (sub_lt_self a ht0)
  have hp : 0 < ringForce E w (a-t) a / √t := by unfold ringForce; positivity
  rw [← Real.sqrt_sq hp.le]
  congr 1
  unfold ringForce
  simp only [div_pow,mul_pow,Real.sq_sqrt ht0.le,
    Real.sq_sqrt (div_pos hw hG').le]
  field_simp

theorem pin_ratio_diverges {E w a : ℝ} (hE : 0 < E) (hw : 0 < w) (ha : 0 < a) :
    Tendsto (fun t => ringForce E w (a-t) a /
      F_EB w (K_ring E (a-t) a) (Real.pi*(a^2-(a-t)^2))) (𝓝[>] (0:ℝ)) atTop := by
  have h := (thin_forces hE (outerRate E) (outer_hasDeriv hE) (outer_pos hE) a w ha hw).1
  have hlog : Tendsto (fun t => Real.log (32*a/t)) (𝓝[>] (0:ℝ)) atTop := by
    simp only [div_eq_mul_inv]
    exact Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero)
  have hroot := Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop
    (by norm_num : (0:ℝ) < 1/2) hlog)
  apply (h.pos_mul_atTop zero_lt_one hroot).congr'
  filter_upwards [hroot.eventually (eventually_gt_atTop 0)] with t ht
  exact div_mul_cancel₀ _ (ne_of_gt ht)

theorem normalized_diverges {E : ℝ} (hE : 0 < E) :
    Tendsto (K_tilde_ring E) (𝓝[<] (1:ℝ)) atTop := by
  have ht : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hid
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  have hL : Tendsto (fun t => Real.log (32/t)*√t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2)
    have hs : Tendsto (fun t => √t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    have h' := (hs.const_mul (Real.log 32)).sub h
    rw [mul_zero,sub_zero] at h'
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have ht0 : 0 < t := ht'
    rw [Real.log_div (by norm_num) ht0.ne', Real.sqrt_eq_rpow,sub_mul]
  have hden : Tendsto (fun r => Real.log (32/(1-r))*√(1-r^2)) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
      have he := (hL.comp ht).mul (((tendsto_const_nhds (x := (1:ℝ))).add hid).sqrt)
      rw [zero_mul] at he
      apply he.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : r < 1 := hr
      rw [show 1-r^2 = (1-r)*(1+r) by ring, Real.sqrt_mul (sub_nonneg.mpr hr'.le)]
      simp [mul_assoc]
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
      exact mul_pos (Real.log_pos ((one_lt_div (sub_pos.mpr hr.2)).mpr (by linarith [hr.1])))
        (Real.sqrt_pos.mpr (by nlinarith [hr.1,hr.2]))
  have hnum := ((thin_stiffness zero_lt_one hE).comp ht).mul_const (Real.pi^2*E)
  apply (hnum.pos_mul_atTop (by positivity) hden.inv_tendsto_nhdsGT_zero).congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1),
    hden.eventually self_mem_nhdsWithin] with r hr hden'
  have hr1 : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  have hl : 0 < Real.log (32/(1-r)) :=
    Real.log_pos ((one_lt_div (sub_pos.mpr hr.2)).mpr (by linarith [hr.1]))
  simp only [Function.comp_apply,Pi.inv_apply,sub_sub_cancel,mul_one]
  rw [K_tilde_ring_eq_kappa E hr.1 hr.2, Real.rpow_neg hr1.le, ← Real.sqrt_eq_rpow]
  field_simp

end AdhesionContactLaw.Radial
