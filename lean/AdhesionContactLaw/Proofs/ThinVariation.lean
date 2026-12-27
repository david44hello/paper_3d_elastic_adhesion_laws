-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.ThinKernel

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! The comparison of two weighted kernels is preserved by taking
infima. A given charge on [y,y+1] is translated to [x,x+1], so neither
existence nor regularity of a family of optimal charges is needed. -/

noncomputable def band (c x : ℝ) := Real.pi^2 * (x+c) * invCost x (x+1)
noncomputable def logWidth (x : ℝ) := Real.log (32*(x+1))

private lemma cost_ordered {c x y L R : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → scaled c u v x + L ≤ scaled c u v y + R)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ENNReal.ofReal (Real.pi^2*(x+c)) * G_axiENN (x+u) (x+v) + ENNReal.ofReal L ≤
      ENNReal.ofReal (Real.pi^2*(y+c)) * G_axiENN (y+u) (y+v) + ENNReal.ofReal R := by
  have hcx : 0 < Real.pi^2*(x+c) := by positivity
  have hcy : 0 < Real.pi^2*(y+c) := by positivity
  rcases huv.eq_or_lt with e|he
  · subst v
    simp [G_axiENN, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcy).ne']
  have hpx : 0 < x+u := by positivity
  have hpy : 0 < y+u := by positivity
  have hlx : x+u < x+v := by linarith
  have hly : y+u < y+v := by linarith
  rw [kernelENN_eq hpx hlx, kernelENN_eq hpy hly,
    ← ENNReal.ofReal_mul hcx.le, ← ENNReal.ofReal_mul hcy.le,
    ← ENNReal.ofReal_add (mul_pos hcx (kernel_pos hpx hlx)).le hL,
    ← ENNReal.ofReal_add (mul_pos hcy (kernel_pos hpy hly)).le hR]
  exact ENNReal.ofReal_le_ofReal (h u v hu he hv)

theorem transfer {c x y L R : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → scaled c u v x + L ≤ scaled c u v y + R) :
    band c x + L ≤ band c y + R := by
  let X := Real.pi^2*(x+c)
  let Y := Real.pi^2*(y+c)
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q,hq,hs,he⟩ := near_optimal hy (lt_add_of_pos_right y zero_lt_one) (div_pos hε hY)
  let u := fun t => q t - y
  let p := fun t => x + u t
  have hp : Measurable p := measurable_const.add (hq.measurable.sub measurable_const)
  have hps (t : ℝ) : p t ∈ Icc x (x+1) := by
    dsimp only [p,u]
    constructor <;> linarith [(hs t).1,(hs t).2]
  have hu (t : ℝ) : u t ∈ Icc (0:ℝ) 1 := by
    dsimp only [u]
    constructor <;> linarith [(hs t).1,(hs t).2]
  have hcost (z : ℝ × ℝ) :
      ENNReal.ofReal X * cost p z + ENNReal.ofReal L ≤
        ENNReal.ofReal Y * cost q z + ENNReal.ofReal R := by
    have ht (s t : ℝ) (hst : u s ≤ u t) :
        ENNReal.ofReal X * G_axiENN (p s) (p t) + ENNReal.ofReal L ≤
        ENNReal.ofReal Y * G_axiENN (q s) (q t) + ENNReal.ofReal R := by
      have hr := cost_ordered hc hx hy hL hR h (hu s).1 hst (hu t).2
      rw [show y+u s = q s by unfold u; ring, show y+u t = q t by unfold u; ring] at hr
      exact hr
    rcases le_total (u z.1) (u z.2) with hst|hst
    · exact ht _ _ hst
    · unfold cost
      rw [kernelENN_symm, kernelENN_symm (q z.1)]
      exact ht _ _ hst
  have hcomp : ENNReal.ofReal X * ringEnergyENN (uniform.map p) + ENNReal.ofReal L ≤
      ENNReal.ofReal Y * ringEnergyENN (uniform.map q) + ENNReal.ofReal R := by
    have hh := lintegral_mono (μ := uniform.prod uniform) hcost
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_const_mul _ (measurable_cost hp),
      lintegral_const_mul _ (measurable_cost hq.measurable),
      lintegral_const, lintegral_const, measure_univ, mul_one, mul_one] at hh
    rw [cost_map hp,cost_map hq.measurable]
    exact hh
  have hle := (add_le_add (mul_le_mul_right (trial_le hp hps) (ENNReal.ofReal X)) le_rfl).trans
    (hcomp.trans (add_le_add (mul_le_mul_right he (ENNReal.ofReal Y)) le_rfl))
  have ht : K_ringInvENN x (x+1) ≠ ⊤ := (K_ringInvENN_lt_top hx (by linarith)).ne
  have hJ : 0 < invCost y (y+1) := K_ringInvENN_toReal_pos hy (by linarith)
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul hX.le,
    ← ENNReal.ofReal_mul hY.le, ← ENNReal.ofReal_add (by positivity) hL,
    ← ENNReal.ofReal_add (by positivity) hR,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  refine hle.trans_eq ?_
  change Y*(invCost y (y+1) + ε/Y) + R = Y*invCost y (y+1) + R + ε
  rw [mul_add,mul_div_cancel₀ _ hY.ne']
  ring

end AdhesionContactLaw.Radial
