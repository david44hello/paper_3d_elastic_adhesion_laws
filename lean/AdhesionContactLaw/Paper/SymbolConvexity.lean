-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.Anisotropic
public import AdhesionContactLaw.Proofs.PolarConvexity
public import AdhesionContactLaw.Proofs.Door1FullTheorems
@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw.Paper

/-- Convexity of the actual energy symbol on the entire plane, including
the origin. The angular inversion and transverse derivative are proved. -/
theorem symbol_convexity_iff {γ : R2 → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hπ : Function.Periodic f Real.pi)
    (hdir : ∀ θ : ℝ, f θ = 1 / γ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]))
    (hγ : ∀ r : ℝ, 0 < r → ∀ q : R2, γ (r • q) = γ q) :
    ConvexOn ℝ Set.univ (fun q : R2 => ‖q‖ / γ q) ↔
      ∀ θ, 0 ≤ deriv (deriv f) θ + f θ := by
  refine polar_convexity_iff hf hπ ?_ (angular_inversion hf hπ) ?_
  · intro r hr θ
    let q : R2 := WithLp.toLp 2 ![Real.cos θ,Real.sin θ]
    have hn : ‖q‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [q,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]
    have he : (WithLp.toLp 2 ![r * Real.cos θ,r * Real.sin θ] : R2) = r • q := by
      ext i
      fin_cases i <;> simp [q]
    rw [he,norm_smul,Real.norm_of_nonneg hr,hn,mul_one,hdir]
    rcases hr.eq_or_lt with h | h
    · simp [← h]
    · rw [hγ r h]; ring
  · intro θ
    have hf1 : ContDiff ℝ 1 (deriv f) :=
      ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := f)).mp (by
        rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]; exact hf)).2.2
    have h := door1_thm_6a_polar_convexity_deriv2 (f := f) (θ0 := θ) zero_lt_one
      (Eventually.of_forall fun t => (hf.differentiable (by norm_num) t).hasDerivAt)
      rfl (hf1.differentiable (by norm_num) θ).hasDerivAt
    simpa only [one_pow,div_one] using h.2.1
/-- A convex symbol supplies the nonnegative-kernel field used in
the splitting result. This construction also sets the value at zero. -/
theorem kernel_of_convex {FS : FourierScaling2D} (P : AngularPlancherel FS)
    {γ : R2 → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hπ : Function.Periodic f Real.pi)
    (hdir : ∀ θ : ℝ, f θ = 1 / γ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]))
    (hγ : ∀ r : ℝ, 0 < r → ∀ q : R2, γ (r • q) = γ q)
    (hrad : ∀ q, q ≠ 0 → f (planeAngle q) = 1 / γ q)
    (hc : ConvexOn ℝ Set.univ (fun q : R2 => ‖q‖ / γ q)) :
    ∃ k : R2 → ℝ, Nonempty (AnisoKernelIdentity FS γ k) := by
  have hn := (symbol_convexity_iff hf hπ hdir hγ).mp hc
  let a := fun x : R2 => planeAngle x - Real.pi / 2
  let k := fun x : R2 => 1 / (2 * Real.pi) * (deriv (deriv f) (a x) + f (a x))
  refine ⟨k,⟨⟨f,hdir,hf,hrad,fun _ _ => rfl,fun x => mul_nonneg (by positivity) (hn (a x)),?_,hπ,P⟩⟩⟩
  have hma : Measurable a := by
    unfold a planeAngle
    fun_prop
  exact measurable_const.mul (((measurable_deriv _).comp hma).add (hf.continuous.measurable.comp hma))

end AdhesionContactLaw.Paper
