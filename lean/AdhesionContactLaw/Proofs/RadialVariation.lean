-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.RadialQuantile
public import AdhesionContactLaw.Proofs.RadialKernel
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! For a band of fixed width w, the reciprocal capacity is convex in the
inner radius. Linear interpolation of two arbitrary independent charges
could reverse the order of their radii. A common quantile variable prevents
this. Translating a single trial charge in opposite directions gives the
complementary upper bound on centered second differences. -/

private theorem mix_cost {q p : ℝ → ℝ} (hq : Monotone q) (hp : Monotone p)
    (hq0 : ∀ t, 0 < q t) (hp0 : ∀ t, 0 < p t)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    ringEnergyENN (uniform.map (fun t => u * q t + v * p t)) ≤
      ENNReal.ofReal u * ringEnergyENN (uniform.map q) +
      ENNReal.ofReal v * ringEnergyENN (uniform.map p) := by
  have hmix : Measurable (fun t => u * q t + v * p t) :=
    (measurable_const.mul hq.measurable).add (measurable_const.mul hp.measurable)
  rw [cost_map hmix, cost_map hq.measurable, cost_map hp.measurable,
    ← lintegral_const_mul _ (measurable_cost hq.measurable),
    ← lintegral_const_mul _ (measurable_cost hp.measurable),
    ← lintegral_add_left (show Measurable (fun z => ENNReal.ofReal u * cost q z) from
      measurable_const.mul (measurable_cost hq.measurable))]
  refine lintegral_mono fun z => ?_
  rcases le_total z.1 z.2 with hz | hz
  · exact kernelENN_convex (hq0 _) (hq hz) (hp0 _) (hp hz) hu hv huv
  · simp only [cost]
    rw [kernelENN_symm, kernelENN_symm (q z.1), kernelENN_symm (p z.1)]
    exact kernelENN_convex (hq0 _) (hq hz) (hp0 _) (hp hz) hu hv huv

theorem invCost_combo {x X y Y u v : ℝ}
    (hx : 0 < x) (hX : x < X) (hy : 0 < y) (hY : y < Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    invCost (u*x+v*y) (u*X+v*Y) ≤ u * invCost x X + v * invCost y Y := by
  rcases hu.eq_or_lt with h|hu
  · subst u; simp at huv; simp [huv]
  rcases hv.eq_or_lt with h|hv
  · subst v; simp at huv; simp [huv]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q,hq,hxq,hεq⟩ := near_optimal hx hX hε
  obtain ⟨p,hp,hyp,hεp⟩ := near_optimal hy hY hε
  let m := fun t => u * q t + v * p t
  have hm : Measurable m :=
    (measurable_const.mul hq.measurable).add (measurable_const.mul hp.measurable)
  have hs (t : ℝ) : m t ∈ Icc (u*x+v*y) (u*X+v*Y) := by
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left (hxq t).1 hu.le)
      (mul_le_mul_of_nonneg_left (hyp t).1 hv.le), ?_⟩
    have hh := add_le_add (mul_le_mul_of_nonneg_left (hxq t).2 hu.le)
      (mul_le_mul_of_nonneg_left (hyp t).2 hv.le)
    exact hh
  have hcx : 0 < invCost x X := K_ringInvENN_toReal_pos hx hX
  have hcy : 0 < invCost y Y := K_ringInvENN_toReal_pos hy hY
  have hle := (trial_le hm hs).trans ((mix_cost hq hp
    (fun t => hx.trans_le (hxq t).1) (fun t => hy.trans_le (hyp t).1) hu hv huv).trans
    (add_le_add (mul_le_mul_right hεq _) (mul_le_mul_right hεp _)))
  rw [← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul hv.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans_eq ?_
  linear_combination ε * huv

theorem invCost_convex {w : ℝ} (hw : 0 < w) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun b => invCost b (b + w)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  have h := invCost_combo hx (lt_add_of_pos_right x hw) hy (lt_add_of_pos_right y hw) hu hv huv
  rwa [show u*(x+w)+v*(y+w)=u*x+v*y+w by linear_combination w*huv] at h

theorem invCost_unit_convex : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun b => invCost b 1) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  simpa only [mul_one, huv, smul_eq_mul] using invCost_combo hx.1 hx.2 hy.1 hy.2 hu hv huv

private theorem translated_cost {q : ℝ → ℝ} (hq : Monotone q) {b t : ℝ}
    (ht : 0 < t) (htb : t < b) (hqb : ∀ x, b ≤ q x) :
    ringEnergyENN (uniform.map (fun x => q x + t)) +
      ringEnergyENN (uniform.map (fun x => q x - t)) ≤
    ENNReal.ofReal (2 / (1-(t/b)^2)) * ringEnergyENN (uniform.map q) := by
  have hp : Measurable (fun x => q x + t) := hq.measurable.add measurable_const
  have hm : Measurable (fun x => q x - t) := hq.measurable.sub measurable_const
  rw [cost_map hp, cost_map hm, cost_map hq.measurable,
    ← lintegral_add_left (measurable_cost hp), ← lintegral_const_mul _ (measurable_cost hq.measurable)]
  refine lintegral_mono fun z => ?_
  rcases le_total z.1 z.2 with hz|hz
  · exact kernelENN_shift ht htb (hqb _) (hq hz)
  · simp only [cost]
    rw [kernelENN_symm, kernelENN_symm (q z.1 - t), kernelENN_symm (q z.1)]
    exact kernelENN_shift ht htb (hqb _) (hq hz)

theorem invCost_centered {w b t : ℝ} (hw : 0 < w) (ht : 0 < t) (htb : t < b) :
    invCost (b+t) (b+t+w) + invCost (b-t) (b-t+w) ≤
      2/(1-(t/b)^2) * invCost b (b+w) := by
  have hb := ht.trans htb
  have h1 := (div_lt_one hb).mpr htb
  have hz : 0 < 1-(t/b)^2 := by nlinarith [div_pos ht hb]
  let c := 2/(1-(t/b)^2)
  have hc : 0 < c := div_pos (by norm_num) hz
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q,hq,hbq,he⟩ := near_optimal hb (lt_add_of_pos_right b hw) (div_pos hε hc)
  have hp : Measurable (fun x => q x + t) := hq.measurable.add measurable_const
  have hm : Measurable (fun x => q x - t) := hq.measurable.sub measurable_const
  have hsp (x : ℝ) : q x + t ∈ Icc (b+t) (b+t+w) :=
    ⟨by linarith [(hbq x).1], by linarith [(hbq x).2]⟩
  have hsm (x : ℝ) : q x - t ∈ Icc (b-t) (b-t+w) :=
    ⟨by linarith [(hbq x).1], by linarith [(hbq x).2]⟩
  have hle := (add_le_add (trial_le hp hsp) (trial_le hm hsm)).trans
    ((translated_cost hq ht htb (fun x => (hbq x).1)).trans (mul_le_mul_right he _))
  have hj : 0 < invCost b (b+w) := K_ringInvENN_toReal_pos hb (lt_add_of_pos_right b hw)
  rw [← ENNReal.ofReal_mul hc.le] at hle
  have hh := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  rw [ENNReal.toReal_add (K_ringInvENN_lt_top (by positivity) (by linarith)).ne
    (K_ringInvENN_lt_top (by linarith) (by linarith)).ne] at hh
  refine hh.trans_eq ?_
  rw [mul_add, mul_div_cancel₀ _ hc.ne']

end AdhesionContactLaw.Radial
