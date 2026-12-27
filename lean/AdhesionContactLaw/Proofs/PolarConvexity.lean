-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
@[expose] public section
open Filter Set Real Topology MeasureTheory
namespace AdhesionContactLaw

private lemma monotone_deriv_of_convexOn {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) :
    Monotone (deriv g) := by
  intro x y hxy
  by_cases hne : x = y
  · rw [hne]
  · have hxy' : x < y := lt_of_le_of_ne hxy hne
    have hxy_pos : 0 < y - x := sub_pos.mpr hxy'
    have hxy_ne : y - x ≠ 0 := hxy_pos.ne'
    have h1 : deriv g x ≤ (g y - g x) / (y - x) := by
      have htend : Tendsto (fun t : ℝ => t⁻¹ • (g (x + t) - g x))
          (𝓝[>] (0 : ℝ)) (𝓝 (deriv g x)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hg_diff x).hasDerivAt).mono_left
          (nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht))
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxy_pos)] with t ht0 ht1
      simp only [Set.mem_Ioi] at ht0
      simp only [Set.mem_Iio] at ht1
      let b : ℝ := t / (y - x)
      let a : ℝ := 1 - b
      have hb : 0 ≤ b := div_nonneg ht0.le hxy_pos.le
      have hb1 : b ≤ 1 := (div_le_one hxy_pos).mpr ht1.le
      have ha : 0 ≤ a := sub_nonneg.mpr hb1
      have hab : a + b = 1 := by simp only [a, b]; ring
      have hcomb : a • x + b • y = x + t := by
        simp only [a, b, smul_eq_mul]
        calc (1 - t / (y - x)) * x + t / (y - x) * y
            = x + (t / (y - x)) * (y - x) := by ring
          _ = x + t := by rw [div_mul_cancel₀ _ hxy_ne]
      have hstep := hg_conv.2 (mem_univ x) (mem_univ y) ha hb hab
      rw [hcomb] at hstep
      simp only [a, b, smul_eq_mul] at hstep ⊢
      have hring : (1 - t / (y - x)) * g x + t / (y - x) * g y =
          g x + t / (y - x) * (g y - g x) := by ring
      have hsub : g (x + t) - g x ≤ t / (y - x) * (g y - g x) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht0.le)
      have hsimp : t⁻¹ * (t / (y - x) * (g y - g x)) = (g y - g x) / (y - x) := by
        simp only [div_eq_mul_inv]
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul, mul_comm]
      linarith
    have h2 : (g y - g x) / (y - x) ≤ deriv g y := by
      have htend : Tendsto (fun t : ℝ => t⁻¹ • (g (y + t) - g y))
          (𝓝[<] (0 : ℝ)) (𝓝 (deriv g y)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hg_diff y).hasDerivAt).mono_left
          (nhdsWithin_mono 0 (fun _ ht => ne_of_lt ht))
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hxy_pos))] with t ht0 ht1
      simp only [Set.mem_Iio] at ht0
      simp only [Set.mem_Ioi] at ht1
      have ht_pos : 0 < -t := neg_pos.mpr ht0
      let a : ℝ := (-t) / (y - x)
      let b : ℝ := 1 - a
      have ha : 0 ≤ a := div_nonneg ht_pos.le hxy_pos.le
      have ha1 : a ≤ 1 := (div_le_one hxy_pos).mpr (by linarith)
      have hb : 0 ≤ b := sub_nonneg.mpr ha1
      have hab : a + b = 1 := by simp only [a, b]; ring
      have hcomb : a • x + b • y = y + t := by
        simp only [a, b, smul_eq_mul]
        calc (-t) / (y - x) * x + (1 - (-t) / (y - x)) * y
            = y - ((-t) / (y - x)) * (y - x) := by ring
          _ = y - (-t) := by rw [div_mul_cancel₀ _ hxy_ne]
          _ = y + t := by ring
      have hstep := hg_conv.2 (mem_univ x) (mem_univ y) ha hb hab
      rw [hcomb] at hstep
      simp only [a, b, smul_eq_mul] at hstep ⊢
      have hring : (-t) / (y - x) * g x + (1 - (-t) / (y - x)) * g y =
          g y - (-t) / (y - x) * (g y - g x) := by ring
      have hsub : (-t) / (y - x) * (g y - g x) ≤ g y - g (y + t) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht_pos.le)
      have hsimp1 : (-t)⁻¹ * ((-t) / (y - x) * (g y - g x)) = (g y - g x) / (y - x) := by
        simp only [div_eq_mul_inv]
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul, mul_comm]
      have hsimp2 : (-t)⁻¹ * (g y - g (y + t)) = t⁻¹ * (g (y + t) - g y) := by
        rw [inv_neg, neg_mul, ← mul_neg, neg_sub]
      linarith
    exact le_trans h1 h2

private lemma nonneg_of_monotone_hasDerivAt {h : ℝ → ℝ} {d : ℝ}
    (hmono : Monotone h) (hd : HasDerivAt h d 0) : 0 ≤ d := by
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (h (0 + t) - h 0)) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht))
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_Ioi] at ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono ht.le))

private lemma periodic_deriv {u : ℝ → ℝ} {T : ℝ} (h : Function.Periodic u T) :
    Function.Periodic (deriv u) T := by
  intro x
  have heq : (fun y => u (y + T)) = u := funext h
  rw [← deriv_comp_add_const, heq]

private lemma exists_polar (x : R2) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ θ : ℝ, x 0 = r * Real.cos θ ∧ x 1 = r * Real.sin θ := by
  let r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  refine ⟨r, Real.sqrt_nonneg _, ?_⟩
  by_cases hr : r = 0
  · have h0 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have hsq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
      rw [hr] at hsq
      linarith
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    exact ⟨0, by simp [hr, hx0], by simp [hr, hx1]⟩
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hu2 : (x 0 / r) ^ 2 + (x 1 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero 2 hr)]
    have hu_le : x 0 / r ≤ 1 := by
      linarith [sq_nonneg (x 1 / r), sq_nonneg (x 0 / r - 1)]
    have hu_ge : -1 ≤ x 0 / r := by
      linarith [sq_nonneg (x 1 / r), sq_nonneg (x 0 / r + 1)]
    have hsin_sq : 1 - (x 0 / r) ^ 2 = (x 1 / r) ^ 2 := by linarith
    by_cases hv : 0 ≤ x 1
    · refine ⟨Real.arccos (x 0 / r), ?_, ?_⟩
      · rw [Real.cos_arccos hu_ge hu_le, mul_div_cancel₀ _ hr]
      · rw [Real.sin_arccos, hsin_sq, Real.sqrt_sq (div_nonneg hv hrpos.le),
            mul_div_cancel₀ _ hr]
    · refine ⟨-Real.arccos (x 0 / r), ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_arccos hu_ge hu_le, mul_div_cancel₀ _ hr]
      · rw [Real.sin_neg, Real.sin_arccos, hsin_sq,
            show (x 1 / r) ^ 2 = (-x 1 / r) ^ 2 by ring,
            Real.sqrt_sq (div_nonneg (by linarith) hrpos.le),
            neg_div, neg_neg, mul_div_cancel₀ _ hr]

private lemma polar_integral_rep {f : ℝ → ℝ} {F : R2 → ℝ}
    (hpi : Function.Periodic f Real.pi)
    (hpolar : ∀ r : ℝ, 0 ≤ r → ∀ θ : ℝ,
      F (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) = r * f θ)
    (hinv : ∀ θ : ℝ,
      (∫ ψ in θ..(θ + 2 * Real.pi), (deriv (deriv f) ψ + f ψ) * |Real.sin (ψ - θ)|) = 4 * f θ)
    (x : R2) :
    4 * F x = ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (deriv (deriv f) ψ + f ψ) * |Real.sin ψ * x 0 - Real.cos ψ * x 1| := by
  obtain ⟨r, hr, θ, hx0, hx1⟩ := exists_polar x
  have hx_eq : x = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
    ext i
    have hi : i = 0 ∨ i = 1 := by
      rcases h : i.val with _ | _ | k
      · left; exact Fin.ext h
      · right; exact Fin.ext h
      · have := i.isLt; omega
    rcases hi with rfl | rfl
    · simpa using hx0
    · simpa using hx1
  have h2pi : Function.Periodic f (2 * Real.pi) := by
    intro y
    rw [two_mul, ← add_assoc, hpi, hpi]
  have h2pi_d2 : Function.Periodic (deriv (deriv f)) (2 * Real.pi) :=
    periodic_deriv (periodic_deriv h2pi)
  have hper : Function.Periodic
      (fun ψ => (deriv (deriv f) ψ + f ψ) * |Real.sin ψ * x 0 - Real.cos ψ * x 1|)
      (2 * Real.pi) := by
    intro ψ
    dsimp only
    rw [h2pi_d2 ψ, h2pi ψ, Real.sin_periodic ψ, Real.cos_periodic ψ]
  have hshift :
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv f) ψ + f ψ) * |Real.sin ψ * x 0 - Real.cos ψ * x 1|) =
      ∫ ψ in θ..(θ + 2 * Real.pi),
        (deriv (deriv f) ψ + f ψ) * |Real.sin ψ * x 0 - Real.cos ψ * x 1| := by
    simpa only [zero_add] using hper.intervalIntegral_add_eq 0 θ
  have hfun : (fun ψ => (deriv (deriv f) ψ + f ψ) * |Real.sin ψ * x 0 - Real.cos ψ * x 1|) =
      (fun ψ => r * ((deriv (deriv f) ψ + f ψ) * |Real.sin (ψ - θ)|)) := by
    ext ψ
    have htrig : Real.sin ψ * x 0 - Real.cos ψ * x 1 = r * Real.sin (ψ - θ) := by
      rw [hx0, hx1, Real.sin_sub]
      ring
    rw [htrig, abs_mul, abs_of_nonneg hr]
    ring
  rw [hshift, hfun, intervalIntegral.integral_const_mul, hinv θ, hx_eq, hpolar r hr θ]
  ring

/-- The radial extension is convex precisely for nonnegative angular curvature. -/
theorem polar_convexity_iff {f : ℝ → ℝ} {F : R2 → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpi : Function.Periodic f Real.pi)
    (hpolar : ∀ r : ℝ, 0 ≤ r → ∀ θ : ℝ,
      F (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) = r * f θ)
    (hinv : ∀ θ : ℝ,
      (∫ ψ in θ..(θ + 2 * Real.pi), (deriv (deriv f) ψ + f ψ) * |Real.sin (ψ - θ)|) = 4 * f θ)
    (hsecond : ∀ θ : ℝ, HasDerivAt (deriv (fun t : ℝ =>
      Real.sqrt (1 + t^2) * f (θ + Real.arctan t))) (deriv (deriv f) θ + f θ) 0) :
    ConvexOn ℝ Set.univ F ↔ ∀ θ, 0 ≤ deriv (deriv f) θ + f θ := by
  constructor
  · intro hconv θ
    let g : ℝ → ℝ := fun t => Real.sqrt (1 + t ^ 2) * f (θ + Real.arctan t)
    let L : ℝ → R2 := fun t => WithLp.toLp 2 ![Real.cos θ - t * Real.sin θ, Real.sin θ + t * Real.cos θ]
    have hg_eq : ∀ t : ℝ, g t = F (L t) := by
      intro t
      have hsq : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hcos : Real.sqrt (1 + t ^ 2) * Real.cos (θ + Real.arctan t) =
          Real.cos θ - t * Real.sin θ := by
        rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]
        simp only [div_eq_mul_inv, one_mul]
        calc Real.sqrt (1 + t ^ 2) *
              (Real.cos θ * (Real.sqrt (1 + t ^ 2))⁻¹ - Real.sin θ * (t * (Real.sqrt (1 + t ^ 2))⁻¹))
            = (Real.cos θ - t * Real.sin θ) * (Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2))⁻¹) := by
              ring
          _ = Real.cos θ - t * Real.sin θ := by rw [mul_inv_cancel₀ hsq, mul_one]
      have hsin : Real.sqrt (1 + t ^ 2) * Real.sin (θ + Real.arctan t) =
          Real.sin θ + t * Real.cos θ := by
        rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan]
        simp only [div_eq_mul_inv, one_mul]
        calc Real.sqrt (1 + t ^ 2) *
              (Real.sin θ * (Real.sqrt (1 + t ^ 2))⁻¹ + Real.cos θ * (t * (Real.sqrt (1 + t ^ 2))⁻¹))
            = (Real.sin θ + t * Real.cos θ) * (Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2))⁻¹) := by
              ring
          _ = Real.sin θ + t * Real.cos θ := by rw [mul_inv_cancel₀ hsq, mul_one]
      dsimp only [g, L]
      rw [← hcos, ← hsin, hpolar _ (Real.sqrt_nonneg _)]
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      rw [hg_eq, hg_eq, hg_eq]
      have hlin : L (a • x + b • y) = a • L x + b • L y := by
        ext i
        have hi : i = 0 ∨ i = 1 := by
          rcases h : i.val with _ | _ | k
          · left; exact Fin.ext h
          · right; exact Fin.ext h
          · have := i.isLt; omega
        rcases hi with rfl | rfl
        · simp [L]
          conv_lhs => rw [← one_mul (Real.cos θ), ← hab]
          ring
        · simp [L]
          conv_lhs => rw [← one_mul (Real.sin θ), ← hab]
          ring
      rw [hlin]
      exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab
    have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
    have hg_diff : Differentiable ℝ g := by
      intro t
      have hsq_diff : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (1 + s ^ 2)) t := by
        let y : ℝ → ℝ := fun s => Real.sqrt (1 + s ^ 2)
        have hpos : ∀ s : ℝ, 0 < y s := fun s => Real.sqrt_pos.mpr (by positivity)
        have hsq : ∀ s : ℝ, y s ^ 2 = 1 + s ^ 2 := fun s => Real.sq_sqrt (by positivity)
        have hy_cont : Continuous y :=
          Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
        let φ : ℝ → ℝ := fun u => (2 * t + u) / (y (t + u) + y t)
        have hφ_cont : Continuous φ :=
          (continuous_const.add continuous_id).div
            ((hy_cont.comp (continuous_const.add continuous_id)).add continuous_const)
            (fun u => (add_pos (hpos (t + u)) (hpos t)).ne')
        have hφ0 : φ 0 = t / y t := by
          dsimp only [φ]
          simp only [add_zero]
          rw [div_eq_div_iff (add_pos (hpos t) (hpos t)).ne' (hpos t).ne']
          ring
        have hderiv : HasDerivAt y (t / y t) t := by
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hlim : Tendsto φ (𝓝[≠] (0 : ℝ)) (𝓝 (t / y t)) := by
            rw [← hφ0]
            exact (hφ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
          dsimp only [φ]
          rw [smul_eq_mul, div_eq_iff (add_pos (hpos (t + u)) (hpos t)).ne']
          calc 2 * t + u
              = (u⁻¹ * u) * (2 * t + u) := by rw [inv_mul_cancel₀ hu, one_mul]
            _ = u⁻¹ * ((1 + (t + u) ^ 2) - (1 + t ^ 2)) := by ring
            _ = u⁻¹ * (y (t + u) ^ 2 - y t ^ 2) := by rw [← hsq (t + u), ← hsq t]
            _ = u⁻¹ * (y (t + u) - y t) * (y (t + u) + y t) := by ring
        exact hderiv.differentiableAt
      have harg_diff : DifferentiableAt ℝ (fun s : ℝ => θ + Real.arctan s) t :=
        (differentiableAt_const θ).add (Real.hasDerivAt_arctan t).differentiableAt
      have hcomp_diff : DifferentiableAt ℝ (fun s : ℝ => f (θ + Real.arctan s)) t :=
        (hf_diff (θ + Real.arctan t)).comp t harg_diff
      exact hsq_diff.mul hcomp_diff
    exact nonneg_of_monotone_hasDerivAt (monotone_deriv_of_convexOn hg_conv hg_diff) (hsecond θ)
  · intro hcurv
    have hddf_cont : Continuous (deriv (deriv f)) := by
      have h := hf.continuous_iteratedDeriv 2 (by simp)
      have heq : iteratedDeriv 2 f = deriv (deriv f) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rwa [heq] at h
    let k : R2 → ℝ → ℝ := fun z ψ =>
      (deriv (deriv f) ψ + f ψ) * |Real.sin ψ * z 0 - Real.cos ψ * z 1|
    have hk_cont : ∀ z : R2, Continuous (k z) := fun z =>
      (hddf_cont.add hf.continuous).mul
        (((Real.continuous_sin.mul continuous_const).sub
          (Real.continuous_cos.mul continuous_const)).abs)
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    have hrep_xy := polar_integral_rep hpi hpolar hinv (a • x + b • y)
    have hrep_x := polar_integral_rep hpi hpolar hinv x
    have hrep_y := polar_integral_rep hpi hpolar hinv y
    have hk_le : ∀ ψ : ℝ, k (a • x + b • y) ψ ≤ a * k x ψ + b * k y ψ := by
      intro ψ
      have hlin : Real.sin ψ * (a • x + b • y) 0 - Real.cos ψ * (a • x + b • y) 1 =
          a * (Real.sin ψ * x 0 - Real.cos ψ * x 1) +
          b * (Real.sin ψ * y 0 - Real.cos ψ * y 1) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have habs : |Real.sin ψ * (a • x + b • y) 0 - Real.cos ψ * (a • x + b • y) 1| ≤
          a * |Real.sin ψ * x 0 - Real.cos ψ * x 1| +
          b * |Real.sin ψ * y 0 - Real.cos ψ * y 1| := by
        rw [hlin]
        calc |a * (Real.sin ψ * x 0 - Real.cos ψ * x 1) +
              b * (Real.sin ψ * y 0 - Real.cos ψ * y 1)|
            ≤ |a * (Real.sin ψ * x 0 - Real.cos ψ * x 1)| +
              |b * (Real.sin ψ * y 0 - Real.cos ψ * y 1)| := abs_add_le _ _
          _ = a * |Real.sin ψ * x 0 - Real.cos ψ * x 1| +
              b * |Real.sin ψ * y 0 - Real.cos ψ * y 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      dsimp only [k]
      calc (deriv (deriv f) ψ + f ψ) *
            |Real.sin ψ * (a • x + b • y) 0 - Real.cos ψ * (a • x + b • y) 1|
          ≤ (deriv (deriv f) ψ + f ψ) *
            (a * |Real.sin ψ * x 0 - Real.cos ψ * x 1| +
             b * |Real.sin ψ * y 0 - Real.cos ψ * y 1|) :=
            mul_le_mul_of_nonneg_left habs (hcurv ψ)
        _ = a * ((deriv (deriv f) ψ + f ψ) * |Real.sin ψ * x 0 - Real.cos ψ * x 1|) +
            b * ((deriv (deriv f) ψ + f ψ) * |Real.sin ψ * y 0 - Real.cos ψ * y 1|) := by
            ring
    have hkx_int : IntervalIntegrable (fun ψ => a * k x ψ) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hk_cont x)).intervalIntegrable 0 (2 * Real.pi)
    have hky_int : IntervalIntegrable (fun ψ => b * k y ψ) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hk_cont y)).intervalIntegrable 0 (2 * Real.pi)
    have hsum_int : IntervalIntegrable (fun ψ => a * k x ψ + b * k y ψ) volume 0 (2 * Real.pi) :=
      ((continuous_const.mul (hk_cont x)).add
        (continuous_const.mul (hk_cont y))).intervalIntegrable 0 (2 * Real.pi)
    have hle : (∫ ψ in (0 : ℝ)..(2 * Real.pi), k (a • x + b • y) ψ) ≤
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (a * k x ψ + b * k y ψ) :=
      intervalIntegral.integral_mono_on (mul_nonneg zero_le_two Real.pi_pos.le)
        ((hk_cont (a • x + b • y)).intervalIntegrable 0 (2 * Real.pi)) hsum_int
        (fun ψ _ => hk_le ψ)
    rw [intervalIntegral.integral_add hkx_int hky_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    dsimp only [k] at hle
    rw [← hrep_xy, ← hrep_x, ← hrep_y] at hle
    have hle' : 4 * F (a • x + b • y) ≤ 4 * (a * F x + b * F y) := by
      calc 4 * F (a • x + b • y)
          ≤ a * (4 * F x) + b * (4 * F y) := hle
        _ = 4 * (a * F x + b * F y) := by ring
    simp only [smul_eq_mul]
    linarith

end AdhesionContactLaw
