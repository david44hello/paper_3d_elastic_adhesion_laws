-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.EllipseCeiling
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-! The equal-axis model prescribes the two signed stress intensities.
Its inequality over the whole rim follows from those two values.
In the ellipse parameter the radial projection times arc length is
a times b times the angular differential. -/

private theorem edgeRate_formula {E a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hg1 : g ≤ 1) (F : ℝ) (c : ℝ × ℝ) (θ : ℝ) :
    edgeRate E a g F c θ =
      Real.pi / (2 * E * a^2 * (g*a)) *
        ((F/(2*Real.pi) - c.1 - c.2*cos (2*θ))^2 /
          √(1 - (1-g^2)*cos θ^2)) := by
  have h := one_sub_m_cos_sq_pos (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith) θ
  unfold edgeRate edgeIntensity
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.cos_two_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem edgeRate_continuous {E a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hg1 : g ≤ 1) (F : ℝ) (c : ℝ × ℝ) : Continuous (edgeRate E a g F c) := by
  rw [show edgeRate E a g F c = _ from funext (edgeRate_formula (E := E) ha hg hg1 F c)]
  refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) ?_)
  exact fun θ => (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos
    (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith) θ)).ne'

theorem equal_axis_rate {E a g F w : ℝ} {c : ℝ × ℝ}
    (hE : 0 < E) (hw : 0 < w) (hg : 0 < g) (hg1 : g ≤ 1)
    (h0 : edgeIntensity a g F c 0 = √(2*E*w))
    (h1 : edgeIntensity a g F c 1 = √(2*E*w)) (θ : ℝ) :
    edgeRate E a g F c θ ≤ w ∧
    (g < 1 → 0 < cos θ ^ 2 → cos θ ^ 2 < 1 → edgeRate E a g F c θ < w) := by
  let s := cos θ ^ 2
  let T := √(2*E*w)
  let A := √(Real.pi / (a^2 * (g*a)))
  let B := F / (2*Real.pi) - c.1
  have hx : A * (B + c.2) = T := by
    simpa [edgeIntensity, A, B, T] using h0
  have hy : A * (B - c.2) = T * √g := by
    unfold edgeIntensity at h1
    rw [mul_one, mul_one, sub_sub_cancel, Real.sqrt_sq hg.le,
      div_eq_iff (Real.sqrt_pos.mpr hg).ne'] at h1
    norm_num at h1
    exact h1
  have hz : A * (B - c.2 * (2*s-1)) = T * ((1-s) + s*√g) := by
    linear_combination (1-s) * hx + s * hy
  have hden : 0 < 1 - (1-g^2)*s :=
    one_sub_m_cos_sq_pos (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith) θ
  have he : edgeRate E a g F c θ =
      w * (((1-s)+s*√g)^2 / √(1-(1-g^2)*s)) := by
    change (A * (B - c.2 * (2*s-1)) / √(√(1-(1-g^2)*s)))^2 / (2*E) = _
    rw [hz, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hj := theorem_3b_johnson_greenwood_jensen hg hg1 (sq_nonneg (cos θ)) (Real.cos_sq_le_one θ)
  rw [he]
  exact ⟨mul_le_of_le_one_right hw.le hj.2.1, fun h h' h'' =>
    mul_lt_of_lt_one_right hw (hj.2.2 h h' h'').2⟩

theorem equal_axis_integral {E a g F w : ℝ} {c : ℝ × ℝ}
    (hE : 0 < E) (hw : 0 < w) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1)
    (h0 : edgeIntensity a g F c 0 = √(2*E*w))
    (h1 : edgeIntensity a g F c 1 = √(2*E*w)) :
    (∫ θ in (0 : ℝ)..2*Real.pi, edgeRate E a g F c θ) ≤ 2*Real.pi*w ∧
    (g < 1 → (∫ θ in (0 : ℝ)..2*Real.pi, edgeRate E a g F c θ) < 2*Real.pi*w) := by
  have hc := edgeRate_continuous (E := E) ha hg hg1 F c
  have hl := equal_axis_rate hE hw hg hg1 h0 h1
  have hπ : (0 : ℝ) < 2*Real.pi := by positivity
  rw [show 2*Real.pi*w = ∫ _θ in (0 : ℝ)..2*Real.pi, w by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
  constructor
  · exact intervalIntegral.integral_mono_on hπ.le (hc.intervalIntegrable _ _)
      intervalIntegrable_const (fun θ _ => (hl θ).1)
  · intro hglt
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hπ hc.continuousOn continuousOn_const (fun θ _ => (hl θ).1)
    refine ⟨Real.pi/4, ⟨by positivity, by linarith⟩, (hl _).2 hglt ?_ ?_⟩
    · rw [Real.cos_pi_div_four]; positivity
    · rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num

theorem integral_edgeRate {E a g : ℝ} (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1)
    (F : ℝ) (c : ℝ × ℝ) :
    let m := 1-g^2
    let z := c.1 - F/(2*Real.pi)
    (∫ θ in (0 : ℝ)..2*Real.pi, edgeRate E a g F c θ) =
      Real.pi / (2*E*a^2*(g*a)) *
        (M0_closed m * z^2 + 2*M1_closed m*z*c.2 + M2_closed m*c.2^2) := by
  intro m z
  have hm : 0 ≤ m := by unfold m; nlinarith
  have hm' : m < 1 := by unfold m; nlinarith
  let f := fun (j : ℕ) (θ : ℝ) => cos (2*θ)^j / √(1 - m*cos θ^2)
  have hfi (j : ℕ) : IntervalIntegrable (f j) volume 0 (2*Real.pi) := by
    have hc : Continuous (f j) := by
      unfold f
      exact Continuous.div (by fun_prop) (by fun_prop)
        fun θ => (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm hm' θ)).ne'
    exact hc.intervalIntegrable _ _
  have hpt (θ : ℝ) : edgeRate E a g F c θ =
      Real.pi / (2*E*a^2*(g*a)) *
        (z^2*f 0 θ + (2*z*c.2)*f 1 θ + c.2^2*f 2 θ) := by
    rw [edgeRate_formula ha hg hg1]
    dsimp only [f, z, m]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hfi 0).const_mul _).add ((hfi 1).const_mul _))
      ((hfi 2).const_mul _),
    intervalIntegral.integral_add ((hfi 0).const_mul _) ((hfi 1).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  obtain ⟨h0,h1,h2⟩ := theorem_3b_M_closed_form hm hm'
  rw [← h0, ← h1, ← h2]
  unfold M_int f
  ring

end AdhesionContactLaw
