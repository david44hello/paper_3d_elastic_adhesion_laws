-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
@[expose] public section
open MeasureTheory Set Filter Topology

namespace AdhesionContactLaw

/-- All finite orders of differentiability. The larger top element
of WithTop ℕ∞ would impose analyticity. -/
abbrev SmoothPlane (f : R2 → ℝ) : Prop := ContDiff ℝ (↑(⊤ : ℕ∞)) f

/-- Nontrivial tests on every disk, for both distributional equations. -/
theorem smooth_test_on_ball (x : R2) {r : ℝ} (hr : 0 < r) :
    ∃ f : R2 → ℝ, SmoothPlane f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Metric.ball x r ∧ f x = 1 ∧ 0 < ∫ y, f y := by
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have hb : SmoothPlane (b : R2 → ℝ) := b.contDiff
  have hi := hb.continuous.integrable_of_hasCompactSupport (μ := volume) b.hasCompactSupport
  have he : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  refine ⟨b,hb,b.hasCompactSupport,?_,he,?_⟩
  · rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change r/2 < r; linarith)
  · exact integral_pos_of_integrable_nonneg_ne_zero (x := x)
      hb.continuous hi (fun _ => b.nonneg) (by simp [he])

end AdhesionContactLaw
