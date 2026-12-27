-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.ThinLimits
public import AdhesionContactLaw.Proofs.InnerRim

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! Return from a unit-width band to arbitrary physical radii. The
outer rate is calculated at fixed inner radius. Its asymptotic uses
the separate kernel estimates for the derivative of the infimum. -/

theorem band_pos {x : ℝ} (hx : 0 < x) {c : ℝ} (hc : 0 ≤ c) : 0 < band c x :=
  mul_pos (by positivity) (K_ringInvENN_toReal_pos hx (lt_add_of_pos_right x zero_lt_one))

theorem stiffness_bands {a b : ℝ} (E : ℝ) (hb : 0 < b) (hba : b < a) :
    K_ring E b a = Real.pi^2*E*b / band 0 (b/(a-b)) ∧
    K_ring E b a = Real.pi^2*E*a / band 1 (b/(a-b)) := by
  let x := b/(a-b)
  have ht := sub_pos.mpr hba
  have hx : 0 < x := div_pos hb ht
  have hs := K_ring_scale E ht hx (lt_add_of_pos_right _ zero_lt_one)
  have he : (a-b)*x = b := mul_div_cancel₀ _ ht.ne'
  have he' : (a-b)*(x+1) = a := by rw [mul_add,he]; ring
  rw [he,he'] at hs
  have hJ : 0 < invCost x (x+1) := K_ringInvENN_toReal_pos hx (by linarith)
  rw [hs]
  change (a-b)*(E/invCost x (x+1)) = Real.pi^2*E*b/band 0 x ∧
    (a-b)*(E/invCost x (x+1)) = Real.pi^2*E*a/band 1 x
  unfold band
  constructor
  · rw [add_zero]
    field_simp
    linear_combination E*he
  · field_simp
    linear_combination E*he'

theorem ratio_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (a-t)/t) (𝓝[>] (0:ℝ)) atTop := by
  have h := tendsto_atTop_add_const_right _ (-1:ℝ)
    (Tendsto.const_mul_atTop ha tendsto_inv_nhdsGT_zero)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  field_simp
  ring

theorem thin_stiffness {a E : ℝ} (ha : 0 < a) (hE : 0 < E) :
    Tendsto (fun t => K_ring E (a-t) a / (Real.pi^2*E*a/Real.log (32*a/t)))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h := (band_ratio.comp (ratio_atTop ha)).inv₀ one_ne_zero
  rw [inv_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)] with t ht hta
  have ht' : 0 < t := ht
  have hx := div_pos (sub_pos.mpr hta) ht'
  have hband := band_pos hx zero_le_one
  have hlog := logWidth_pos hx
  have he : Real.log (32*a/t) = logWidth ((a-t)/t) := by
    unfold logWidth
    congr 1
    field_simp
    ring
  rw [(stiffness_bands E (sub_pos.mpr hta) (sub_lt_self a ht')).2, sub_sub_cancel, he]
  simp only [Function.comp_apply]
  field_simp

theorem outer_derivative {a b E : ℝ} (hb : 0 < b) (hba : b < a) :
    let x := b/(a-b)
    HasDerivAt (fun A => K_ring E b A)
      (Real.pi^2*E*b * (-(deriv (band 0) x * (-b/(a-b)^2)) / band 0 x ^ 2)) a := by
  intro x
  have ht := sub_pos.mpr hba
  have hx : 0 < x := div_pos hb ht
  have hd : HasDerivAt (fun A : ℝ => b/(A-b)) (-b/(a-b)^2) a := by
    convert (hasDerivAt_const a b).div ((hasDerivAt_id' a).sub_const b) ht.ne' using 1
    simp
  have hcomp : HasDerivAt (fun A : ℝ => band 0 (b/(A-b)))
      (deriv (band 0) x * (-b/(a-b)^2)) a :=
    HasDerivAt.comp (h := fun A : ℝ => b/(A-b)) (h₂ := band 0)
      a (band_diff hx 0).hasDerivAt hd
  have hh := (hcomp.inv (band_pos hx le_rfl).ne').const_mul (Real.pi^2*E*b)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hba] with A hA
  rw [(stiffness_bands E hb hA).1,div_eq_mul_inv]
  rfl

theorem outer_factor {a E t G : ℝ} (hE : 0 < E) (ht : 0 < t) (hta : t < a)
    (hd : HasDerivAt (fun A => K_ring E (a-t) A) (4*Real.pi*a*G) a) :
    G / (K_ring E (a-t) a ^ 2 / (4 * Real.pi^3 * E * a^2 * t)) =
      ((a-t)/t + 1) * deriv (band 0) ((a-t)/t) := by
  have ha := ht.trans hta
  have hb := sub_pos.mpr hta
  have hba := sub_lt_self a ht
  have h := hd.unique (outer_derivative hb hba)
  rw [sub_sub_cancel] at h
  have hband := band_pos (div_pos hb ht) le_rfl
  rw [(stiffness_bands E hb hba).1, sub_sub_cancel]
  have heq : G =
      Real.pi^2*E*(a-t) * (-(deriv (band 0) ((a-t)/t)*(-(a-t)/t^2))/band 0 ((a-t)/t)^2) /
        (4*Real.pi*a) := by
    rw [eq_div_iff (by positivity), mul_comm G]
    exact h
  rw [heq]
  field_simp
  ring

theorem thin_outer {a E : ℝ} (ha : 0 < a) (hE : 0 < E) (G : ℝ → ℝ → ℝ)
    (hd : ∀ b A : ℝ, 0 < b → b < A →
      HasDerivAt (fun A' => K_ring E b A') (4*Real.pi*A*G b A) A) :
    Tendsto (fun t => G (a-t) a / (K_ring E (a-t) a ^ 2 / (4 * Real.pi^3 * E * a^2 * t)))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply (band_deriv_asymptotic.comp (ratio_atTop ha)).congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)] with t ht hta
  exact (outer_factor hE ht hta (hd _ _ (sub_pos.mpr hta) (sub_lt_self a ht))).symm

/-- Convert the proven stiffness and outer-rate limits to a force ratio
and an absolute force limit. Only the normalization of the outer derivative
and its positivity are needed here. -/
theorem thin_forces {E_star : ℝ} (hE : 0 < E_star) (G : ℝ → ℝ → ℝ)
    (hder : ∀ b A : ℝ, 0 < b → b < A →
      HasDerivAt (fun A' => K_ring E_star b A') (4*Real.pi*A*G b A) A)
    (hGout_pos : ∀ b a, 0 < b → b < a → 0 < G b a) :
    ∀ a w : ℝ, 0 < a → 0 < w →
      let F_pin := fun t : ℝ => K_ring E_star (a - t) a * Real.sqrt (w / G (a - t) a)
      let F_eb := fun t : ℝ => F_EB w (K_ring E_star (a - t) a) (Real.pi * (a ^ 2 - (a - t) ^ 2))
      Tendsto (fun t : ℝ => (F_pin t / F_eb t) / Real.sqrt ((1 / 2 : ℝ) * Real.log (32 * a / t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto F_pin (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hK_pos : ∀ b a : ℝ, 0 < b → b < a → 0 < K_ring E_star b a :=
    fun _ _ hb hba => div_pos hE (K_ringInvENN_toReal_pos hb hba)
  intro a w ha hw F_pin F_eb
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK_as := thin_stiffness ha hE
  have hG_as := thin_outer ha hE G hder
  -- Basic helper: log(32 a / t) → +∞ as t → 0⁺
  have hlog_atTop : Tendsto (fun t : ℝ => Real.log (32 * a / t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop := by
    have hdiv : Tendsto (fun t : ℝ => (32 * a) * t⁻¹) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    have hcomp := Real.tendsto_log_atTop.comp hdiv
    refine hcomp.congr (fun t => ?_)
    simp [Function.comp, div_eq_mul_inv]
  -- Area ratio (a^2 - (a - t)^2) / (2 a t) = 1 - t/(2a) → 1 as t → 0⁺
  have hA_as : Tendsto (fun t : ℝ => (a ^ 2 - (a - t) ^ 2) / (2 * a * t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
    have hlim : Tendsto (fun t : ℝ => 1 - t / (2 * a)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun t : ℝ => 1 - t / (2 * a)) 0 :=
        continuousAt_const.sub (continuousAt_id.div_const (2 * a))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ne_of_gt ht
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp [htne, hane]
    ring
  have hprod_one : Tendsto (fun t : ℝ =>
        (G (a - t) a / (K_ring E_star (a - t) a ^ 2 / (4 * Real.pi ^ 3 * E_star * a ^ 2 * t)))⁻¹ *
          (K_ring E_star (a - t) a / (Real.pi ^ 2 * E_star * a / Real.log (32 * a / t)))⁻¹ *
          ((a ^ 2 - (a - t) ^ 2) / (2 * a * t))⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
    have h1 : Tendsto (fun t : ℝ =>
        (G (a - t) a / (K_ring E_star (a - t) a ^ 2 / (4 * Real.pi ^ 3 * E_star * a ^ 2 * t)))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using hG_as.inv₀ one_ne_zero
    have h2 : Tendsto (fun t : ℝ =>
        (K_ring E_star (a - t) a / (Real.pi ^ 2 * E_star * a / Real.log (32 * a / t)))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using hK_as.inv₀ one_ne_zero
    have h3 : Tendsto (fun t : ℝ => ((a ^ 2 - (a - t) ^ 2) / (2 * a * t))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using hA_as.inv₀ one_ne_zero
    simpa using (h1.mul h2).mul h3
  constructor
  · -- Ratio tends to 1 (take sqrt of hprod_one!)
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hprod_one)
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    have hev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < a :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)
    have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 < Real.log (32 * a / t) :=
      hlog_atTop.eventually (eventually_gt_atTop 1)
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with t ht hta hlog1
    have hbt0 : 0 < a - t := sub_pos.mpr hta
    have hbta : a - t < a := sub_lt_self a ht
    have hKt : 0 < K_ring E_star (a - t) a := hK_pos (a - t) a hbt0 hbta
    have hGt : 0 < G (a - t) a := hGout_pos (a - t) a hbt0 hbta
    have hAt : 0 < a ^ 2 - (a - t) ^ 2 := by nlinarith
    have hlog_pos : 0 < Real.log (32 * a / t) := by linarith
    dsimp only [F_pin, F_eb, F_EB]
    simp only [Function.comp_apply]
    have hlhs_nn : 0 ≤ (K_ring E_star (a - t) a * Real.sqrt (w / G (a - t) a) /
        Real.sqrt (4 * w * K_ring E_star (a - t) a * (Real.pi * (a ^ 2 - (a - t) ^ 2)))) /
        Real.sqrt ((1 / 2 : ℝ) * Real.log (32 * a / t)) := by positivity
    rw [← Real.sqrt_sq hlhs_nn]
    congr 1
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hKt_ne : K_ring E_star (a - t) a ≠ 0 := ne_of_gt hKt
    have hGt_ne : G (a - t) a ≠ 0 := ne_of_gt hGt
    have hAt_ne : a ^ 2 - (a - t) ^ 2 ≠ 0 := ne_of_gt hAt
    have hlog_ne : Real.log (32 * a / t) ≠ 0 := ne_of_gt hlog_pos
    have hE_ne : E_star ≠ 0 := ne_of_gt hE
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hw_ne : w ≠ 0 := ne_of_gt hw
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    have ht_ne : t ≠ 0 := ne_of_gt ht
    field_simp [hKt_ne, hGt_ne, hAt_ne, hlog_ne, hE_ne, ha_ne, hw_ne, hpi_ne, ht_ne]
  · -- F_pin t = K * √(w / G_out1) = √(w * 4 π^3 E* a^2 t / (G_out1 / (K^2 / (4 π^3 E* a^2 t)))) → 0!
    have hsq_zero : Tendsto (fun t : ℝ =>
        (4 * Real.pi ^ 3 * E_star * w * a ^ 2 * t) *
          (G (a - t) a / (K_ring E_star (a - t) a ^ 2 / (4 * Real.pi ^ 3 * E_star * a ^ 2 * t)))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht0 : Tendsto (fun t : ℝ => 4 * Real.pi ^ 3 * E_star * w * a ^ 2 * t)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousAt (fun t : ℝ => 4 * Real.pi ^ 3 * E_star * w * a ^ 2 * t) 0 :=
          continuousAt_const.mul continuousAt_id
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hinv1 : Tendsto (fun t : ℝ =>
          (G (a - t) a / (K_ring E_star (a - t) a ^ 2 / (4 * Real.pi ^ 3 * E_star * a ^ 2 * t)))⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using hG_as.inv₀ one_ne_zero
      simpa using ht0.mul hinv1
    have hsqrt0 := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt0
    refine hsqrt0.congr' ?_
    have hev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < a :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)
    filter_upwards [self_mem_nhdsWithin, hev1] with t ht hta
    have hKt : 0 < K_ring E_star (a - t) a := hK_pos (a - t) a (sub_pos.mpr hta) (sub_lt_self a ht)
    have hGt : 0 < G (a - t) a := hGout_pos (a - t) a (sub_pos.mpr hta) (sub_lt_self a ht)
    dsimp only [F_pin]
    simp only [Function.comp_apply]
    have hnn : 0 ≤ K_ring E_star (a - t) a * Real.sqrt (w / G (a - t) a) := by positivity
    rw [← Real.sqrt_sq hnn]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hKt_ne : K_ring E_star (a - t) a ≠ 0 := ne_of_gt hKt
    have hGt_ne : G (a - t) a ≠ 0 := ne_of_gt hGt
    field_simp [hKt_ne, hGt_ne, ne_of_gt hE, ne_of_gt ha, ne_of_gt hpi, ne_of_gt ht]

end AdhesionContactLaw.Radial
