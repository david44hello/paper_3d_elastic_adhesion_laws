-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.QuasiMotion
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

abbrev PairPlane := R2 × R2

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X] [BorelSpace X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)]

/-- Pullbacks with a varying scalar factor, squared-norm multiplier
and continuous spatial motion. The hypotheses below concern only
the change of variables formula, not continuity in the energy norm. -/
structure SquareMotion (T : ℝ → X → X) (a r : ℝ → ℝ) (b : ℝ) : Prop where
  scalar : Tendsto a (𝓝 b) (𝓝 1)
  factor : Tendsto r (𝓝 b) (𝓝 1)
  point : ∀ x, Tendsto (fun t => T t x) (𝓝 b) (𝓝 x)
  spatial : ∀ t, Continuous (T t)
  pull : ∀ᶠ t in 𝓝 b, ∀ f : X → ℝ, Measurable f → MemLp f 2 volume →
    MemLp (fun x => a t * f (T t x)) 2 volume ∧
    (∫ x, (a t * f (T t x))^2) = r t * ∫ x, f x^2

namespace SquareMotion
variable {T : ℝ → X → X} {a r : ℝ → ℝ} {b : ℝ}

theorem compact_limit (M : SquareMotion T a r b) {g : X → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hm : MemLp g 2 volume) :
    Tendsto (fun t => ∫ x, (a t * g (T t x) - g x)^2) (𝓝 b) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hg
  let G := fun t x => a t*g (T t x)
  have hlim : Tendsto (fun t => ∫ x, G t x*g x) (𝓝 b) (𝓝 (∫ x, g x^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (2*C)*‖g x‖)
      (Eventually.of_forall fun t => ((continuous_const.mul (hg.comp
        (M.spatial t))).mul hg).aestronglyMeasurable) ?_
      ((hg.integrable_of_hasCompactSupport hs).norm.const_mul _) ?_
    · filter_upwards [M.scalar.norm.eventually (gt_mem_nhds (by norm_num : ‖(1:ℝ)‖ < 2))]
        with t ht
      filter_upwards with x
      unfold G
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ht.le (hC _) (norm_nonneg _) (by norm_num)) (norm_nonneg _)
    · filter_upwards with x
      simpa [G,pow_two] using (M.scalar.mul (hg.continuousAt.tendsto.comp
        (M.point x))).mul_const (g x)
  have hlim' := ((M.factor.mul_const (∫ x, g x^2)).sub
    (hlim.const_mul 2)).add_const (∫ x, g x^2)
  rw [show 1*(∫ x, g x^2)-2*(∫ x, g x^2)+(∫ x, g x^2)=0 by ring] at hlim'
  apply hlim'.congr'
  filter_upwards [M.pull] with t ht
  obtain ⟨htg,he⟩ := ht g hg.measurable hm
  have hi : Integrable (fun x => G t x * g x) volume := htg.integrable_mul hm
  have hi' : Integrable (fun x => (G t x)^2) volume := htg.integrable_sq
  change r t * (∫ x, g x^2) - 2 * (∫ x, G t x*g x) + (∫ x, g x^2) = _
  rw [← he,← integral_const_mul]
  change (∫ x, G t x ^ 2) - (∫ x, 2*(G t x*g x)) + (∫ x, g x^2) = _
  have hj : Integrable (fun x => G t x^2 - 2*(G t x*g x)) volume := hi'.sub (hi.const_mul 2)
  rw [← integral_sub hi' (hi.const_mul 2),← integral_add hj hm.integrable_sq]
  apply integral_congr_ae
  filter_upwards with x
  unfold G
  ring

theorem strong (M : SquareMotion T a r b) {f : X → ℝ} (hf : Measurable f)
    (hm : MemLp f 2 volume) :
    Tendsto (fun t => ∫ x, (a t * f (T t x) - f x)^2) (𝓝 b) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hm
  obtain ⟨g,hs,he,hg,hgm⟩ := hm'.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num : (0:ℝ)<2) (by positivity : 0 < ε/20)
  norm_num [Real.norm_eq_abs] at he hgm
  have hl := M.compact_limit hg hs hgm
  filter_upwards [hl.eventually (gt_mem_nhds (by positivity : 0 < ε/20)),
    M.factor.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),M.pull] with t hlt hr ht
  let F := fun x => a t*f (T t x)
  let G := fun x => a t*g (T t x)
  let d := fun x => f x-g x
  have hF : MemLp F 2 volume := (ht f hf hm).1
  have hG : MemLp G 2 volume := (ht g hg.measurable hgm).1
  have hd : MemLp d 2 volume := hm.sub hgm
  have h₁ : Integrable (fun x => (F x-G x)^2) volume := (hF.sub hG).integrable_sq
  have h₂ : Integrable (fun x => (G x-g x)^2) volume := (hG.sub hgm).integrable_sq
  have h₃ : Integrable (fun x => (f x-g x)^2) volume := hd.integrable_sq
  have h₄ : Integrable (fun x => (F x-f x)^2) volume := (hF.sub hm).integrable_sq
  have hu : (∫ x, (F x-G x)^2) = r t * (∫ x, (f x-g x)^2) := by
    simp_rw [F,G,← mul_sub]
    exact (ht d (hf.sub hg.measurable) hd).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  have hb : (∫ x, (F x-f x)^2) ≤
      ∫ x, 4*((F x-G x)^2+(G x-g x)^2+(f x-g x)^2) := by
    apply integral_mono h₄ (((h₁.add h₂).add h₃).const_mul 4)
    intro x
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (F x-G x-(G x-g x)),sq_nonneg (F x-g x+(f x-g x)),sq_nonneg (f x-g x)]
  have h12 : Integrable (fun x => (F x-G x)^2+(G x-g x)^2) volume := h₁.add h₂
  rw [integral_const_mul,integral_add h12 h₃,integral_add h₁ h₂,hu] at hb
  change (∫ x, (G x-g x)^2) < ε/20 at hlt
  have hi : 0 ≤ ∫ x, (f x-g x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  change (∫ x, (F x-f x)^2) < ε
  linarith [mul_le_mul_of_nonneg_right hr.le hi]

end SquareMotion
end AdhesionContactLaw
