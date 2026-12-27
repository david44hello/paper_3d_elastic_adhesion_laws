-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Topology.Compactness.Lindelof
@[expose] public section

open MeasureTheory Filter Set Topology
namespace AdhesionContactLaw

/-- Positive periodic stiffness cannot satisfy the harmonic oscillator equation everywhere. -/
theorem angular_symbol_nonzero {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi))
    (hpos : ∀ θ, 0 < f θ) :
    ∃ θ, deriv (deriv f) θ + f θ ≠ 0 := by
  by_contra h
  have hzero : ∀ θ, deriv (deriv f) θ = -f θ := fun θ => by
    have h0 : deriv (deriv f) θ + f θ = 0 :=
      Classical.byContradiction fun hne => h ⟨θ, hne⟩
    linarith
  have hneg : ∀ θ, deriv (deriv f) θ < 0 := fun θ => by
    rw [hzero θ]
    linarith [hpos θ]
  have hanti : StrictAnti (deriv f) := strictAnti_of_deriv_neg hneg
  have hlt : deriv f (2 * Real.pi) < deriv f 0 := hanti (by linarith [Real.pi_pos])
  have heq : deriv f (2 * Real.pi) = deriv f 0 := by
    have h1 := deriv_comp_add_const f (2 * Real.pi) 0
    rw [zero_add, funext hp] at h1
    exact h1.symm
  linarith

/-- A fixed direction lies in a proper linear subspace of the plane. -/
theorem angular_ray_null (a : ℝ) :
    volume {z : R2 | Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) = a} = 0 := by
  let L : R2 →ₗ[ℝ] ℝ :=
    { toFun := fun z => Real.sin a * z 0 - Real.cos a * z 1
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  have hL_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    let v : R2 := WithLp.toLp 2 ![Real.sin a, -Real.cos a]
    have hv : v ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hv
    have h0 : v 0 = Real.sin a := by simp [v]
    have h1 : v 1 = -Real.cos a := by simp [v]
    have hval : L v = 1 := by
      change Real.sin a * v 0 - Real.cos a * v 1 = 1
      rw [h0, h1]
      calc Real.sin a * Real.sin a - Real.cos a * (-Real.cos a)
          = Real.sin a ^ 2 + Real.cos a ^ 2 := by ring
        _ = 1 := Real.sin_sq_add_cos_sq a
    linarith
  have hsub : {z : R2 | Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) = a} ⊆
      (LinearMap.ker L : Set R2) := by
    intro z hz
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    set w : ℂ := (z 0 : ℂ) + (z 1 : ℂ) * Complex.I with hw
    have hwre : w.re = z 0 := by simp [hw]
    have hwim : w.im = z 1 := by simp [hw]
    have harg : w.arg = a := hz
    change Real.sin a * z 0 - Real.cos a * z 1 = 0
    by_cases hw0 : w = 0
    · have h0 : z 0 = 0 := by rw [← hwre, hw0, Complex.zero_re]
      have h1 : z 1 = 0 := by rw [← hwim, hw0, Complex.zero_im]
      rw [h0, h1]
      ring
    · rw [← harg, Complex.sin_arg, Complex.cos_arg hw0, hwre, hwim]
      ring
  exact measure_mono_null hsub (Measure.addHaar_submodule volume (LinearMap.ker L) hL_ne)

/-- The possible zeros of the rotated density lie on countably many rays. -/
theorem angular_analytic_ae {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hp : Function.Periodic f (2 * Real.pi))
    (hpos : ∀ θ, 0 < f θ) :
    ∀ᵐ z : R2 ∂volume,
      let θ := Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) - Real.pi / 2
      deriv (deriv f) θ + f θ ≠ 0 := by
  let g : ℝ → ℝ := fun θ => deriv (deriv f) θ + f θ
  have hg : AnalyticOnNhd ℝ g univ := hf.deriv.deriv.add hf
  obtain ⟨θ₀, hθ₀⟩ := angular_symbol_nonzero hp hpos
  let Z : Set ℝ := {θ : ℝ | g θ = 0}
  have hiso : ∀ x : ℝ, ∃ ε > 0, ∀ y ∈ Z, |y - x| < ε → y = x := by
    intro x
    have hnot : x ∉ closure (Z \ {x}) := by
      intro hmem
      have h0 : EqOn g 0 univ :=
        hg.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ x) hmem
      exact hθ₀ (h0 (mem_univ θ₀))
    rw [Metric.mem_closure_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hdist⟩ := hnot
    refine ⟨ε, hε, fun y hy hlt => ?_⟩
    by_contra hne
    have h1 : ε ≤ dist x y := hdist y ⟨hy, hne⟩
    rw [Real.dist_eq, abs_sub_comm] at h1
    linarith
  have hZ_count : Z.Countable := by
    have hrat : ∀ x : Z, ∃ pq : ℚ × ℚ,
        (pq.1 : ℝ) < x.1 ∧ (x.1 : ℝ) < (pq.2 : ℝ) ∧
        ∀ y ∈ Z, (pq.1 : ℝ) < y → y < (pq.2 : ℝ) → y = x.1 := by
      intro ⟨x, hx⟩
      obtain ⟨ε, hε, hball⟩ := hiso x
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε / 2 < x by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith)
      refine ⟨(p, q), hp2, hq1, fun y hy hyp hyq => hball y hy ?_⟩
      rw [abs_lt]
      constructor <;> linarith
    choose φ hφ using hrat
    have hinj : Function.Injective φ := by
      intro x y hxy
      have h1 := (hφ x).2.2 y.1 y.2
      rw [hxy] at h1
      exact Subtype.ext (h1 (hφ y).1 (hφ y).2.1).symm
    exact hinj.countable
  rw [ae_iff]
  have hsub :
      {z : R2 | ¬ (let θ := Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) - Real.pi / 2
        deriv (deriv f) θ + f θ ≠ 0)} ⊆
      ⋃ θ ∈ Z, {z : R2 | Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) = θ + Real.pi / 2} := by
    intro z hz
    have hz' : g (Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) - Real.pi / 2) = 0 :=
      Classical.byContradiction hz
    exact mem_biUnion
      (show Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) - Real.pi / 2 ∈ Z from hz')
      (show Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) =
          (Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) - Real.pi / 2) + Real.pi / 2 by ring)
  exact measure_mono_null hsub
    ((measure_biUnion_null_iff hZ_count).mpr fun θ _ => angular_ray_null (θ + Real.pi / 2))

end AdhesionContactLaw
