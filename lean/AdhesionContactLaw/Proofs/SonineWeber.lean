module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.EllipticIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

namespace AdhesionContactLaw

/-! ### Part 1 — Exact Dirichlet–Fejér Integral $\int_0^\infty \frac{\sin^2 x}{x^2}\,dx = \frac{\pi}{2}$ -/

/-- Pointwise bound `sin(x)^2 / x^2 ≤ 1` for all `x : ℝ`. -/
lemma sin_sq_div_sq_le_one (x : ℝ) : Real.sin x ^ 2 / x ^ 2 ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [div_le_one (sq_pos_of_ne_zero hx)]
    exact sq_le_sq.mpr (Real.abs_sin_le_abs (x := x))

/-- Pointwise bound `sin(x)^2 / x ≤ 1` for all `x > 0`. -/
lemma sin_sq_div_x_le_one {x : ℝ} (hx : 0 < x) : Real.sin x ^ 2 / x ≤ 1 := by
  rw [div_le_one hx]
  by_cases h1 : x ≤ 1
  · have hsq : Real.sin x ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (Real.abs_sin_le_abs (x := x))
    nlinarith
  · have hsq : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
    linarith

/-- Continuity of `sin(x)^2 / x^2` on `Ioi 0`. -/
lemma continuousOn_sin_sq_div_sq :
    ContinuousOn (fun x : ℝ => Real.sin x ^ 2 / x ^ 2) (Set.Ioi (0 : ℝ)) :=
  (Real.continuous_sin.pow 2).continuousOn.div (continuous_pow 2).continuousOn
    (fun _ hx => pow_ne_zero 2 (ne_of_gt hx))

/-- Integrability of `sin(x)^2 / x^2` on `(0, ∞)`. -/
lemma integrableOn_sin_sq_div_sq :
    IntegrableOn (fun x : ℝ => Real.sin x ^ 2 / x ^ 2) (Set.Ioi (0 : ℝ)) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  apply IntegrableOn.union
  · refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' ?_ ?_
    · exact (continuousOn_sin_sq_div_sq.mono (fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) 1) => hx.1)).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact sin_sq_div_sq_le_one x
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono' ?_ ?_
    · exact (continuousOn_sin_sq_div_sq.mono (fun _ (hx : _ ∈ Set.Ioi (1 : ℝ)) => lt_trans zero_lt_one hx)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hrp : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hx0),
            Real.rpow_natCast, one_div]
      rw [hrp]
      exact div_le_div_of_nonneg_right (Real.sin_sq_le_one x) (sq_nonneg x)

/-- Exact Laplace transform `∫_{x > 0} exp(-t*x) * sin(x)^2 dx = 2 / (t * (t^2 + 4))` for `t > 0`. -/
lemma integral_exp_mul_sin_sq {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * Real.sin x ^ 2 = 2 / (t * (t ^ 2 + 4)) := by
  let A : ℝ → ℝ := fun x =>
    -Real.exp (-t * x) / (2 * t) +
      Real.exp (-t * x) * (t * Real.cos (2 * x) - 2 * Real.sin (2 * x)) / (2 * (t ^ 2 + 4))
  have ht2 : 0 < t ^ 2 + 4 := by positivity
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt A (Real.exp (-t * x) * Real.sin x ^ 2) x := by
    intro x _
    have hexp : HasDerivAt (fun s => Real.exp (-t * s)) (Real.exp (-t * x) * (-t)) x := by
      have hlin : HasDerivAt (fun s => -t * s) (-t) x := by
        simpa using (hasDerivAt_id x).const_mul (-t)
      exact hlin.exp
    have h1 : HasDerivAt (fun s => -Real.exp (-t * s) / (2 * t))
        (-(Real.exp (-t * x) * (-t)) / (2 * t)) x :=
      hexp.neg.div_const (2 * t)
    have h2x : HasDerivAt (fun s => 2 * s) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have htrig : HasDerivAt (fun s => t * Real.cos (2 * s) - 2 * Real.sin (2 * s))
        (t * (-Real.sin (2 * x) * 2) - 2 * (Real.cos (2 * x) * 2)) x :=
      ((h2x.cos).const_mul t).sub ((h2x.sin).const_mul 2)
    have h2 : HasDerivAt
        (fun s => Real.exp (-t * s) * (t * Real.cos (2 * s) - 2 * Real.sin (2 * s)) / (2 * (t ^ 2 + 4)))
        ((Real.exp (-t * x) * (-t) * (t * Real.cos (2 * x) - 2 * Real.sin (2 * x)) +
          Real.exp (-t * x) * (t * (-Real.sin (2 * x) * 2) - 2 * (Real.cos (2 * x) * 2))) /
          (2 * (t ^ 2 + 4))) x :=
      (hexp.mul htrig).div_const (2 * (t ^ 2 + 4))
    convert h1.add h2 using 1
    have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']; ring
    rw [hcos2]
    have htne : t ≠ 0 := ne_of_gt ht
    have ht2ne : t ^ 2 + 4 ≠ 0 := ne_of_gt ht2
    field_simp [htne, ht2ne]
    ring
  have hcont : ContinuousOn A (Set.Ici (0 : ℝ)) := by
    refine Continuous.continuousOn ?_
    have hexp : Continuous (fun s : ℝ => Real.exp (-t * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have htrig : Continuous (fun s : ℝ => t * Real.cos (2 * s) - 2 * Real.sin (2 * s)) :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    exact (hexp.neg.div_const _).add ((hexp.mul htrig).div_const _)
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-t * x) * Real.sin x ^ 2) (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.pow 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.sin_sq_le_one x)
  have hlim : Tendsto A atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun x : ℝ => Real.exp (-t * x)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun x : ℝ => -t * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) tendsto_id
      exact Real.tendsto_exp_atBot.comp hmul
    have h1 : Tendsto (fun x : ℝ => -Real.exp (-t * x) / (2 * t)) atTop (𝓝 0) := by
      have := hexp0.neg.div_const (2 * t)
      rwa [neg_zero, zero_div] at this
    have h2 : Tendsto (fun x : ℝ =>
        Real.exp (-t * x) * (t * Real.cos (2 * x) - 2 * Real.sin (2 * x)) / (2 * (t ^ 2 + 4)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun x => Real.exp (-t * x) * (t + 2) / (2 * (t ^ 2 + 4))) ?_ ?_
      · intro x
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (by positivity : 0 < 2 * (t ^ 2 + 4))]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        have htri := abs_sub (t * Real.cos (2 * x)) (2 * Real.sin (2 * x))
        rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        nlinarith [Real.abs_cos_le_one (2 * x), Real.abs_sin_le_one (2 * x)]
      · have := (hexp0.mul_const (t + 2)).div_const (2 * (t ^ 2 + 4))
        rwa [zero_mul, zero_div] at this
    have hadd := h1.add h2
    rwa [add_zero] at hadd
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hcont 0 (le_refl 0)) hderiv hint hlim
  rw [hftc]
  dsimp only [A]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero]
  have htne : t ≠ 0 := ne_of_gt ht
  have ht2ne : t ^ 2 + 4 ≠ 0 := ne_of_gt ht2
  field_simp [htne, ht2ne]
  ring

/-- Exact first Laplace antiderivative:
`∫_{x > 0} exp(-t*x) * (sin(x)^2 / x) dx = (1/4) * log(t^2 + 4) - (1/2) * log(t)` for `t > 0`. -/
lemma integral_exp_mul_sin_sq_div_x {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (Real.sin x ^ 2 / x) =
      (1 / 4) * Real.log (t ^ 2 + 4) - (1 / 2) * Real.log t := by
  let J : ℝ → ℝ := fun s => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * (Real.sin x ^ 2 / x)
  let Jc : ℝ → ℝ := fun s => (1 / 4) * Real.log (s ^ 2 + 4) - (1 / 2) * Real.log s
  have hJ_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt J (-(2 / (s * (s ^ 2 + 4)))) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hball : Metric.ball s (s / 2) ∈ 𝓝 s := Metric.ball_mem_nhds s (half_pos hs_pos)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun u x => Real.exp (-u * x) * (Real.sin x ^ 2 / x))
      (F' := fun u x => -(Real.exp (-u * x) * Real.sin x ^ 2))
      (bound := fun x => Real.exp (-(s / 2) * x))
      hball
      (by
        filter_upwards [hball] with u _
        have hc : ContinuousOn (fun x : ℝ => Real.exp (-u * x) * (Real.sin x ^ 2 / x)) (Set.Ioi 0) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((Real.continuous_sin.pow 2).continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx))
        exact hc.aestronglyMeasurable measurableSet_Ioi)
      (by
        refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0).mono' ?_ ?_
        · have hc : ContinuousOn (fun x : ℝ => Real.exp (-s * x) * (Real.sin x ^ 2 / x)) (Set.Ioi 0) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
              ((Real.continuous_sin.pow 2).continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx))
          exact hc.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := hx
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (le_of_lt hx0)))]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (sin_sq_div_x_le_one hx0))
      (by
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_sin.pow 2)).neg.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
        have hx0 : 0 < x := hx
        rw [Metric.mem_ball, Real.dist_eq] at hu
        have hu_ge : s / 2 < u := by linarith [(abs_lt.mp hu).1]
        rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        calc
          Real.exp (-u * x) * Real.sin x ^ 2 ≤ Real.exp (-u * x) :=
            mul_le_of_le_one_right (Real.exp_nonneg _) (Real.sin_sq_le_one x)
          _ ≤ Real.exp (-(s / 2) * x) := Real.exp_le_exp.mpr (by nlinarith))
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs_pos)) 0)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u _
        have hx0 : 0 < x := hx
        have hlin : HasDerivAt (fun r => -r * x) (-x) u := by
          simpa using ((hasDerivAt_id u).neg).mul_const x
        have hexp : HasDerivAt (fun r => Real.exp (-r * x)) (Real.exp (-u * x) * (-x)) u :=
          hlin.exp
        convert hexp.mul_const (Real.sin x ^ 2 / x) using 1
        have hxne : x ≠ 0 := ne_of_gt hx0
        field_simp [hxne])
    have hd := hres.2
    rw [integral_neg, integral_exp_mul_sin_sq hs_pos] at hd
    exact hd
  have hJc_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt Jc (-(2 / (s * (s ^ 2 + 4)))) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hs2 : 0 < s ^ 2 + 4 := by positivity
    have h1 : HasDerivAt (fun u => (1 / 4) * Real.log (u ^ 2 + 4))
        ((1 / 4) * ((2 * s) / (s ^ 2 + 4))) s := by
      have hin : HasDerivAt (fun u : ℝ => u ^ 2 + 4) (2 * s) s := by
        simpa [pow_one] using (hasDerivAt_pow 2 s).add_const (4 : ℝ)
      exact (hin.log (ne_of_gt hs2)).const_mul (1 / 4)
    have h2 : HasDerivAt (fun u => (1 / 2) * Real.log u) ((1 / 2) * s⁻¹) s :=
      (Real.hasDerivAt_log (ne_of_gt hs_pos)).const_mul (1 / 2)
    convert h1.sub h2 using 1
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    have hs2ne : s ^ 2 + 4 ≠ 0 := ne_of_gt hs2
    field_simp [hsne, hs2ne]
    ring
  have hconst : ∀ s : ℝ, 0 < s → J s - Jc s = J t - Jc t := by
    intro s hs
    have hfun := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (f := fun r => J r - Jc r)
      (fun u hu => ((hJ_deriv u hu).sub (hJc_deriv u hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hd : HasDerivAt (fun r => J r - Jc r) 0 u := by
          have := (hJ_deriv u hu).sub (hJc_deriv u hu)
          rwa [sub_self] at this
        rw [hd.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 0 u hu)]
        ext; simp)
      hs ht
    exact hfun
  have hJ_lim : Tendsto J atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun s => 1 / s) ?_ ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
      exact setIntegral_nonneg measurableSet_Ioi (fun x hx =>
        mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (le_of_lt hx)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hint_s : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (Real.sin x ^ 2 / x)) (Set.Ioi 0) volume := by
        refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono' ?_ ?_
        · have hc : ContinuousOn (fun x : ℝ => Real.exp (-s * x) * (Real.sin x ^ 2 / x)) (Set.Ioi 0) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
              ((Real.continuous_sin.pow 2).continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx))
          exact hc.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := hx
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (le_of_lt hx0)))]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (sin_sq_div_x_le_one hx0)
      have hle : J s ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) :=
        setIntegral_mono_on hint_s (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0)
          measurableSet_Ioi (fun x hx => mul_le_of_le_one_right (Real.exp_nonneg _) (sin_sq_div_x_le_one hx))
      have hexp_int : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) = 1 / s := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
        simp [div_eq_mul_inv]
      linarith
  have hJc_lim : Tendsto Jc atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun s => 1 / s ^ 2) ?_ ?_
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      dsimp only [Jc]
      have hlog : Real.log (s ^ 2) ≤ Real.log (s ^ 2 + 4) :=
        Real.log_le_log (sq_pos_of_pos hs) (by linarith)
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      dsimp only [Jc]
      have hrew : (1 / 4) * Real.log (s ^ 2 + 4) - (1 / 2) * Real.log s =
          (1 / 4) * Real.log (1 + 4 / s ^ 2) := by
        have h1 : Real.log (1 + 4 / s ^ 2) = Real.log ((s ^ 2 + 4) / s ^ 2) := by
          congr 1; field_simp [ne_of_gt hs]
        rw [h1, Real.log_div (by positivity) (ne_of_gt (sq_pos_of_pos hs)), Real.log_pow]
        push_cast; ring
      rw [hrew]
      have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + 4 / s ^ 2 by positivity)
      have hsim : (1 / 4 : ℝ) * (1 + 4 / s ^ 2 - 1) = 1 / s ^ 2 := by ring
      linarith
  have hdiff_lim : Tendsto (fun s => J s - Jc s) atTop (𝓝 0) := by
    have := hJ_lim.sub hJc_lim
    rwa [sub_self] at this
  have hconst_lim : Tendsto (fun s => J s - Jc s) atTop (𝓝 (J t - Jc t)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact (hconst s hs).symm)
  have h0 : J t - Jc t = 0 := tendsto_nhds_unique hconst_lim hdiff_lim
  dsimp only [J, Jc] at h0
  linarith

/-- Exact second Laplace antiderivative for `t > 0`:
`∫_{x > 0} exp(-t*x) * (sin(x)^2 / x^2) dx = (1/2) t log t - (1/4) t log(t^2 + 4) - arctan(t/2) + π/2`. -/
lemma integral_exp_mul_sin_sq_div_sq {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (Real.sin x ^ 2 / x ^ 2) =
      (1 / 2) * t * Real.log t - (1 / 4) * t * Real.log (t ^ 2 + 4) - Real.arctan (t / 2) + Real.pi / 2 := by
  let I : ℝ → ℝ := fun s => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * (Real.sin x ^ 2 / x ^ 2)
  let F : ℝ → ℝ := fun s =>
    (1 / 2) * s * Real.log s - (1 / 4) * s * Real.log (s ^ 2 + 4) - Real.arctan (s / 2) + Real.pi / 2
  have hI_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt I ((1 / 2) * Real.log s - (1 / 4) * Real.log (s ^ 2 + 4)) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hball : Metric.ball s (s / 2) ∈ 𝓝 s := Metric.ball_mem_nhds s (half_pos hs_pos)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun u x => Real.exp (-u * x) * (Real.sin x ^ 2 / x ^ 2))
      (F' := fun u x => -(Real.exp (-u * x) * (Real.sin x ^ 2 / x)))
      (bound := fun x => Real.exp (-(s / 2) * x))
      hball
      (by
        filter_upwards [hball] with u _
        have hc : ContinuousOn (fun x : ℝ => Real.exp (-u * x) * (Real.sin x ^ 2 / x ^ 2)) (Set.Ioi 0) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            continuousOn_sin_sq_div_sq
        exact hc.aestronglyMeasurable measurableSet_Ioi)
      (by
        refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0).mono' ?_ ?_
        · have hc : ContinuousOn (fun x : ℝ => Real.exp (-s * x) * (Real.sin x ^ 2 / x ^ 2)) (Set.Ioi 0) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
              continuousOn_sin_sq_div_sq
          exact hc.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (sin_sq_div_sq_le_one x))
      (by
        have hc : ContinuousOn (fun x : ℝ => -(Real.exp (-s * x) * (Real.sin x ^ 2 / x))) (Set.Ioi 0) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((Real.continuous_sin.pow 2).continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx))).neg
        exact hc.aestronglyMeasurable measurableSet_Ioi)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
        have hx0 : 0 < x := hx
        rw [Metric.mem_ball, Real.dist_eq] at hu
        have hu_ge : s / 2 < u := by linarith [(abs_lt.mp hu).1]
        rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (le_of_lt hx0)))]
        calc
          Real.exp (-u * x) * (Real.sin x ^ 2 / x) ≤ Real.exp (-u * x) :=
            mul_le_of_le_one_right (Real.exp_nonneg _) (sin_sq_div_x_le_one hx0)
          _ ≤ Real.exp (-(s / 2) * x) := Real.exp_le_exp.mpr (by nlinarith))
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs_pos)) 0)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u _
        have hx0 : 0 < x := hx
        have hlin : HasDerivAt (fun r => -r * x) (-x) u := by
          simpa using ((hasDerivAt_id u).neg).mul_const x
        have hexp : HasDerivAt (fun r => Real.exp (-r * x)) (Real.exp (-u * x) * (-x)) u :=
          hlin.exp
        convert hexp.mul_const (Real.sin x ^ 2 / x ^ 2) using 1
        have hxne : x ≠ 0 := ne_of_gt hx0
        field_simp [hxne])
    have hd := hres.2
    rw [integral_neg, integral_exp_mul_sin_sq_div_x hs_pos] at hd
    convert hd using 1
    ring
  have hF_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F ((1 / 2) * Real.log s - (1 / 4) * Real.log (s ^ 2 + 4)) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hs2 : 0 < s ^ 2 + 4 := by positivity
    have h1 : HasDerivAt (fun u => (1 / 2) * u * Real.log u)
        ((1 / 2) * Real.log s + (1 / 2) * s * s⁻¹) s := by
      have ha : HasDerivAt (fun u => (1 / 2) * u) (1 / 2) s := by
        simpa using (hasDerivAt_id s).const_mul (1 / 2 : ℝ)
      convert ha.mul (Real.hasDerivAt_log (ne_of_gt hs_pos)) using 1
    have h2 : HasDerivAt (fun u => (1 / 4) * u * Real.log (u ^ 2 + 4))
        ((1 / 4) * Real.log (s ^ 2 + 4) + (1 / 4) * s * ((2 * s) / (s ^ 2 + 4))) s := by
      have ha : HasDerivAt (fun u => (1 / 4) * u) (1 / 4) s := by
        simpa using (hasDerivAt_id s).const_mul (1 / 4 : ℝ)
      have hin : HasDerivAt (fun u : ℝ => u ^ 2 + 4) (2 * s) s := by
        simpa [pow_one] using (hasDerivAt_pow 2 s).add_const (4 : ℝ)
      convert ha.mul (hin.log (ne_of_gt hs2)) using 1
    have h3 : HasDerivAt (fun u => Real.arctan (u / 2)) ((1 / (1 + (s / 2) ^ 2)) * (1 / 2)) s := by
      have hdiv : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const (2 : ℝ)
      exact (Real.hasDerivAt_arctan (s / 2)).comp s hdiv
    have hsum := ((h1.sub h2).sub h3).add_const (Real.pi / 2)
    convert hsum using 1
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    have hs2ne : s ^ 2 + 4 ≠ 0 := ne_of_gt hs2
    field_simp [hsne, hs2ne]
    ring
  have hconst : ∀ s : ℝ, 0 < s → I s - F s = I t - F t := by
    intro s hs
    have hfun := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (f := fun r => I r - F r)
      (fun u hu => ((hI_deriv u hu).sub (hF_deriv u hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hd : HasDerivAt (fun r => I r - F r) 0 u := by
          have := (hI_deriv u hu).sub (hF_deriv u hu)
          rwa [sub_self] at this
        rw [hd.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 0 u hu)]
        ext; simp)
      hs ht
    exact hfun
  have hI_lim : Tendsto I atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun s => 1 / s) ?_ ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
      exact setIntegral_nonneg measurableSet_Ioi (fun x _ =>
        mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hint_s : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (Real.sin x ^ 2 / x ^ 2)) (Set.Ioi 0) volume := by
        refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono' ?_ ?_
        · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            continuousOn_sin_sq_div_sq).aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (sin_sq_div_sq_le_one x)
      have hle : I s ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) :=
        setIntegral_mono_on hint_s (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0)
          measurableSet_Ioi (fun x _ => mul_le_of_le_one_right (Real.exp_nonneg _) (sin_sq_div_sq_le_one x))
      have hexp_int : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) = 1 / s := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
        simp [div_eq_mul_inv]
      linarith
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hlog_part : Tendsto (fun s : ℝ => (1 / 4) * s * Real.log (1 + 4 / s ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun s => 1 / s) ?_ ?_
        (tendsto_const_nhds.div_atTop tendsto_id)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have h4nn : 0 ≤ 4 / s ^ 2 := by positivity
        have hln : 0 ≤ Real.log (1 + 4 / s ^ 2) := Real.log_nonneg (by linarith)
        positivity
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + 4 / s ^ 2 by positivity)
        have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (1 / 4) * s by positivity)
        have hsne : s ≠ 0 := ne_of_gt hs
        have hsim : (1 / 4) * s * (1 + 4 / s ^ 2 - 1) = 1 / s := by field_simp [hsne]; ring
        linarith
    have harctan : Tendsto (fun s : ℝ => Real.pi / 2 - Real.arctan (s / 2)) atTop (𝓝 0) := by
      have ht2 : Tendsto (fun s : ℝ => s / 2) atTop atTop :=
        Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
      have ha : Tendsto (fun s : ℝ => Real.arctan (s / 2)) atTop (𝓝 (Real.pi / 2)) :=
        (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp ht2
      have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub ha
      rwa [sub_self] at hsub
    have hcomb : Tendsto (fun s : ℝ =>
        -((1 / 4) * s * Real.log (1 + 4 / s ^ 2)) + (Real.pi / 2 - Real.arctan (s / 2))) atTop (𝓝 0) := by
      have := hlog_part.neg.add harctan
      rwa [neg_zero, add_zero] at this
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [F]
    have h1 : Real.log (1 + 4 / s ^ 2) = Real.log ((s ^ 2 + 4) / s ^ 2) := by
      congr 1; field_simp [ne_of_gt hs]
    rw [h1, Real.log_div (by positivity) (ne_of_gt (sq_pos_of_pos hs)), Real.log_pow]
    push_cast; ring
  have hdiff_lim : Tendsto (fun s => I s - F s) atTop (𝓝 0) := by
    have := hI_lim.sub hF_lim
    rwa [sub_self] at this
  have hconst_lim : Tendsto (fun s => I s - F s) atTop (𝓝 (I t - F t)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact (hconst s hs).symm)
  have h0 : I t - F t = 0 := tendsto_nhds_unique hconst_lim hdiff_lim
  dsimp only [I, F] at h0
  linarith

/-- Elementary limit `t * log t → 0` as `t → 0⁺`. -/
lemma tendsto_self_mul_log_nhdsGT_zero :
    Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsqrt : Tendsto (fun t : ℝ => 2 * Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => 2 * Real.sqrt t) := continuous_const.mul Real.continuous_sqrt
    have ht := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using ht
  refine squeeze_zero_norm' (a := fun t => 2 * Real.sqrt t) ?_ hsqrt
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hIoo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0, abs_of_neg (Real.log_neg ht0 ht1)]
  have hlog : -Real.log t ≤ 2 / Real.sqrt t := by
    have h1 : -Real.log t = 2 * Real.log (Real.sqrt t)⁻¹ := by
      rw [← Real.sqrt_inv, Real.log_sqrt (inv_nonneg.mpr (le_of_lt ht0)), Real.log_inv]; ring
    rw [h1]
    have h2 : Real.log (Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht0))
    have h3 : 2 * (Real.sqrt t)⁻¹ = 2 / Real.sqrt t := by rw [div_eq_mul_inv]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ht0)
  have hsq : t * (2 / Real.sqrt t) = 2 * Real.sqrt t := by
    have hne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht0)
    field_simp [hne]
    rw [Real.sq_sqrt (le_of_lt ht0)]
  linarith

/-- **Exact Dirichlet–Fejér Integral:**
`∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ 2 / x ^ 2 = Real.pi / 2`. -/
theorem integral_sin_sq_div_sq :
    ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ 2 / x ^ 2 = Real.pi / 2 := by
  have hlim_I : Tendsto (fun t : ℝ =>
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (Real.sin x ^ 2 / x ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ 2 / x ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x => Real.sin x ^ 2 / x ^ 2) ?_ ?_ integrableOn_sin_sq_div_sq ?_
    · exact Eventually.of_forall fun t =>
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          continuousOn_sin_sq_div_sq).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
      have hexp : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (sq_nonneg _)) hexp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have h1 : Tendsto (fun t : ℝ => Real.exp (-t * x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : Continuous (fun t : ℝ => Real.exp (-t * x)) :=
          Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
        have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht
      have hm := h1.mul_const (Real.sin x ^ 2 / x ^ 2)
      rwa [one_mul] at hm
  have hlim_F : Tendsto (fun t : ℝ =>
      (1 / 2) * t * Real.log t - (1 / 4) * t * Real.log (t ^ 2 + 4) -
        Real.arctan (t / 2) + Real.pi / 2) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
    have h1 : Tendsto (fun t : ℝ => (1 / 2) * (t * Real.log t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := tendsto_self_mul_log_nhdsGT_zero.const_mul (1 / 2 : ℝ)
      rwa [mul_zero] at this
    have h2 : Tendsto (fun t : ℝ => (1 / 4) * t * Real.log (t ^ 2 + 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => (1 / 4) * t * Real.log (t ^ 2 + 4)) 0 := by
        refine (continuousAt_const.mul continuousAt_id).mul ?_
        exact ((continuousAt_id.pow 2).add continuousAt_const).log (by norm_num)
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    have h3 : Tendsto (fun t : ℝ => Real.arctan (t / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => Real.arctan (t / 2)) :=
        Real.continuous_arctan.comp (continuous_id.div_const 2)
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    have hcomb := ((h1.sub h2).sub h3).add (tendsto_const_nhds (x := Real.pi / 2))
    simpa [mul_assoc] using hcomb
  have hlim_I' : Tendsto (fun t : ℝ =>
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (Real.sin x ^ 2 / x ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) :=
    hlim_F.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (integral_exp_mul_sin_sq_div_sq ht).symm)
  exact tendsto_nhds_unique hlim_I hlim_I'

/-! ### Part 2 — Exact Weber–Schafheitlin Integral $\int_0^\infty j_2(\rho)^2\,d\rho = \frac{\pi}{10}$ -/

/-- Elementary alternating Taylor bounds for `sin` and `cos` on `[0, ∞)` up to order 7. -/
lemma trig_taylor_bounds {t : ℝ} (ht : 0 ≤ t) :
    (1 - t ^ 2 / 2 ≤ Real.cos t ∧ Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 ∧
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t) ∧
    (t - t ^ 3 / 6 ≤ Real.sin t ∧ Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 ∧
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t) := by
  have mono_zero : ∀ (f f' : ℝ → ℝ), Continuous f → (∀ s, HasDerivAt f (f' s) s) →
      (∀ s ≥ 0, 0 ≤ f' s) → f 0 = 0 → ∀ x ≥ 0, 0 ≤ f x := by
    intro f f' hfc hfd hfn hf0 x hx
    have hm : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      hfc.continuousOn (fun s _ => (hfd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; rw [(hfd s).deriv]; exact hfn s (le_of_lt hs.1))
    have := hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    linarith
  have hd_pow : ∀ (n : ℕ) (c : ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ => r ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * s ^ n / c) s := by
    intro n c s
    simpa using (hasDerivAt_pow (n + 1) s).div_const c
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x :=
    mono_zero _ (fun s => 1 - Real.cos s) (continuous_id.sub Real.continuous_sin)
      (fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
      (fun s _ => by linarith [Real.cos_le_one s]) (by simp)
  have h2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    mono_zero _ (fun s => s - Real.sin s)
      (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2)))
      (fun s => by
        have hsub : HasDerivAt (fun r : ℝ => Real.cos r - (1 - r ^ 2 / 2))
            (-Real.sin s - (0 - ((2 : ℕ) : ℝ) * s ^ 1 / 2)) s :=
          (Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub (hd_pow 1 2 s))
        convert hsub using 1; norm_num; ring)
      h1 (by simp)
  have h3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    mono_zero _ (fun s => Real.cos s - (1 - s ^ 2 / 2))
      (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6)))
      (fun s => by
        have hsub : HasDerivAt (fun r : ℝ => Real.sin r - (r - r ^ 3 / 6))
            (Real.cos s - (1 - ((3 : ℕ) : ℝ) * s ^ 2 / 6)) s :=
          (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub (hd_pow 2 6 s))
        convert hsub using 1; norm_num; ring)
      h2 (by simp)
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    mono_zero _ (fun s => Real.sin s - (s - s ^ 3 / 6))
      (((continuous_const.sub ((continuous_pow 2).div_const 2)).add ((continuous_pow 4).div_const 24)).sub
        Real.continuous_cos)
      (fun s => by
        have hsub : HasDerivAt (fun r : ℝ => (1 - r ^ 2 / 2 + r ^ 4 / 24) - Real.cos r)
            ((0 - ((2 : ℕ) : ℝ) * s ^ 1 / 2 + ((4 : ℕ) : ℝ) * s ^ 3 / 24) - (-Real.sin s)) s :=
          (((hasDerivAt_const s (1 : ℝ)).sub (hd_pow 1 2 s)).add (hd_pow 3 24 s)).sub (Real.hasDerivAt_cos s)
        convert hsub using 1; norm_num; ring)
      h3 (by simp)
  have h5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
    mono_zero _ (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (((continuous_id.sub ((continuous_pow 3).div_const 6)).add ((continuous_pow 5).div_const 120)).sub
        Real.continuous_sin)
      (fun s => by
        have hsub : HasDerivAt (fun r : ℝ => (r - r ^ 3 / 6 + r ^ 5 / 120) - Real.sin r)
            ((1 - ((3 : ℕ) : ℝ) * s ^ 2 / 6 + ((5 : ℕ) : ℝ) * s ^ 4 / 120) - Real.cos s) s :=
          (((hasDerivAt_id s).sub (hd_pow 2 6 s)).add (hd_pow 4 120 s)).sub (Real.hasDerivAt_sin s)
        convert hsub using 1; norm_num; ring)
      h4 (by simp)
  have h6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    mono_zero _ (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (Real.continuous_cos.sub (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub ((continuous_pow 6).div_const 720)))
      (fun s => by
        have hsub : HasDerivAt (fun r : ℝ => Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720))
            (-Real.sin s - (0 - ((2 : ℕ) : ℝ) * s ^ 1 / 2 + ((4 : ℕ) : ℝ) * s ^ 3 / 24 - ((6 : ℕ) : ℝ) * s ^ 5 / 720)) s :=
          (Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub (hd_pow 1 2 s)).add (hd_pow 3 24 s)).sub (hd_pow 5 720 s))
        convert hsub using 1; norm_num; ring)
      h5 (by simp)
  have h7 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    mono_zero _ (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (Real.continuous_sin.sub (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub ((continuous_pow 7).div_const 5040)))
      (fun s => by
        have hsub : HasDerivAt (fun r : ℝ => Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040))
            (Real.cos s - (1 - ((3 : ℕ) : ℝ) * s ^ 2 / 6 + ((5 : ℕ) : ℝ) * s ^ 4 / 120 - ((7 : ℕ) : ℝ) * s ^ 6 / 5040)) s :=
          (Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub (hd_pow 2 6 s)).add (hd_pow 4 120 s)).sub (hd_pow 6 5040 s))
        convert hsub using 1; norm_num; ring)
      h6 (by simp)
  exact ⟨⟨by linarith [h2 t ht], by linarith [h4 t ht], by linarith [h6 t ht]⟩,
         ⟨by linarith [h3 t ht], by linarith [h5 t ht], by linarith [h7 t ht]⟩⟩

/-- Uniform small-`ρ` bound `|sphericalBesselJ2 ρ| ≤ ρ^2` for `ρ ∈ (0, 1]`. -/
lemma abs_sphericalBesselJ2_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    |sphericalBesselJ2 ρ| ≤ ρ ^ 2 := by
  unfold sphericalBesselJ2
  rw [ite_eq_right (ne_of_gt hρ0)]
  have htb := trig_taylor_bounds (le_of_lt hρ0)
  have hρne : ρ ≠ 0 := ne_of_gt hρ0
  have hrew : (3 / ρ ^ 3 - 1 / ρ) * Real.sin ρ - 3 / ρ ^ 2 * Real.cos ρ =
      ((3 - ρ ^ 2) * Real.sin ρ - 3 * ρ * Real.cos ρ) / ρ ^ 3 := by
    field_simp [hρne]
  rw [hrew, abs_div, abs_of_pos (pow_pos hρ0 3), div_le_iff₀ (pow_pos hρ0 3), abs_le]
  have h3sub : 0 ≤ 3 - ρ ^ 2 := by nlinarith
  have hpow5 : ρ ^ 5 = ρ ^ 2 * ρ ^ 3 := by ring
  have hpow7 : ρ ^ 7 ≤ ρ ^ 5 := by nlinarith [pow_nonneg (le_of_lt hρ0) 5]
  constructor
  · have hs := htb.2.1
    have hc := htb.1.2.1
    nlinarith [pow_nonneg (le_of_lt hρ0) 3, pow_nonneg (le_of_lt hρ0) 5]
  · have hs := htb.2.2.1
    have hc := htb.1.1
    nlinarith [pow_nonneg (le_of_lt hρ0) 3, pow_nonneg (le_of_lt hρ0) 5]

/-- Integrability of `sphericalBesselJ2 ρ ^ 2` on `(0, ∞)`. -/
lemma integrableOn_sphericalBesselJ2_sq :
    IntegrableOn (fun ρ : ℝ => sphericalBesselJ2 ρ ^ 2) (Set.Ioi (0 : ℝ)) volume := by
  have hcont : ContinuousOn (fun ρ : ℝ => sphericalBesselJ2 ρ ^ 2) (Set.Ioi (0 : ℝ)) := by
    have heq : Set.EqOn (fun ρ : ℝ => sphericalBesselJ2 ρ ^ 2)
        (fun ρ : ℝ => ((3 / ρ ^ 3 - 1 / ρ) * Real.sin ρ - 3 / ρ ^ 2 * Real.cos ρ) ^ 2)
        (Set.Ioi 0) := by
      intro ρ hρ; simp [sphericalBesselJ2, ne_of_gt hρ]
    refine ContinuousOn.congr ?_ heq
    exact (((continuousOn_const.div (continuous_pow 3).continuousOn (fun _ hx => pow_ne_zero 3 (ne_of_gt hx))).sub
      (continuousOn_const.div continuousOn_id (fun _ hx => ne_of_gt hx))).mul Real.continuous_sin.continuousOn
      |>.sub ((continuousOn_const.div (continuous_pow 2).continuousOn (fun _ hx => pow_ne_zero 2 (ne_of_gt hx))).mul
        Real.continuous_cos.continuousOn)).pow 2
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  apply IntegrableOn.union
  · refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono' ?_ ?_
    · exact (hcont.mono (fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) 1) => hx.1)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb := abs_sphericalBesselJ2_le hρ.1 hρ.2
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
      have h1 : |sphericalBesselJ2 ρ| ≤ 1 := le_trans hb hρ2
      nlinarith [sq_abs (sphericalBesselJ2 ρ), abs_nonneg (sphericalBesselJ2 ρ)]
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 49).mono' ?_ ?_
    · exact (hcont.mono (fun _ (hx : _ ∈ Set.Ioi (1 : ℝ)) => lt_trans zero_lt_one hx)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ1 : 1 < ρ := hρ
      have hρ0 : 0 < ρ := lt_trans zero_lt_one hρ1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      unfold sphericalBesselJ2
      rw [ite_eq_right (ne_of_gt hρ0)]
      have h1 : |3 / ρ ^ 3 - 1 / ρ| ≤ 4 / ρ := by
        have htri := abs_sub (3 / ρ ^ 3) (1 / ρ)
        rw [abs_of_pos (by positivity : 0 < 3 / ρ ^ 3), abs_of_pos (by positivity : 0 < 1 / ρ)] at htri
        have h3le : 3 / ρ ^ 3 ≤ 3 / ρ := by
          apply div_le_div_of_nonneg_left (by norm_num) hρ0
          have hρ2 : ρ ≤ ρ ^ 2 := by nlinarith
          nlinarith
        have hsum : 3 / ρ + 1 / ρ = 4 / ρ := by ring
        linarith
      have h2 : |3 / ρ ^ 2| ≤ 3 / ρ := by
        rw [abs_of_pos (by positivity : 0 < 3 / ρ ^ 2)]
        apply div_le_div_of_nonneg_left (by norm_num) hρ0
        nlinarith
      have htot : |(3 / ρ ^ 3 - 1 / ρ) * Real.sin ρ - 3 / ρ ^ 2 * Real.cos ρ| ≤ 7 / ρ := by
        have htri := abs_sub ((3 / ρ ^ 3 - 1 / ρ) * Real.sin ρ) (3 / ρ ^ 2 * Real.cos ρ)
        rw [abs_mul, abs_mul] at htri
        have ha : |3 / ρ ^ 3 - 1 / ρ| * |Real.sin ρ| ≤ 4 / ρ :=
          le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ρ)) h1
        have hb : |3 / ρ ^ 2| * |Real.cos ρ| ≤ 3 / ρ :=
          le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one ρ)) h2
        have hsum : 4 / ρ + 3 / ρ = 7 / ρ := by ring
        linarith
      have hrp : 49 * ρ ^ (-2 : ℝ) = (7 / ρ) ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hρ0),
            Real.rpow_natCast]
        ring
      rw [hrp]
      exact sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < 7 / ρ)]; exact htot)

/-- **Exact Weber–Schafheitlin Integral (Theorem 3b Step 4):**
`∫ ρ in Set.Ioi (0 : ℝ), sphericalBesselJ2 ρ ^ 2 = Real.pi / 10`. -/
theorem integral_sphericalBesselJ2_sq :
    ∫ ρ in Set.Ioi (0 : ℝ), sphericalBesselJ2 ρ ^ 2 = Real.pi / 10 := by
  let P : ℝ → ℝ := fun x =>
    -4 * x ^ 4 - 2 * x ^ 3 * Real.sin (2 * x) - 13 * x ^ 2 * Real.cos (2 * x) -
      5 * x ^ 2 + 18 * x * Real.sin (2 * x) + 9 * Real.cos (2 * x) - 9
  let H : ℝ → ℝ := fun x => P x / (10 * x ^ 5)
  have hH_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt H (sphericalBesselJ2 x ^ 2 - (1 / 5) * (Real.sin x ^ 2 / x ^ 2)) x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have h2x : HasDerivAt (fun s => 2 * s) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hsin2 : HasDerivAt (fun s => Real.sin (2 * s)) (Real.cos (2 * x) * 2) x := h2x.sin
    have hcos2 : HasDerivAt (fun s => Real.cos (2 * s)) (-Real.sin (2 * x) * 2) x := h2x.cos
    have hP : HasDerivAt P
        (-16 * x ^ 3 - (6 * x ^ 2 * Real.sin (2 * x) + 2 * x ^ 3 * (Real.cos (2 * x) * 2)) -
          (26 * x * Real.cos (2 * x) + 13 * x ^ 2 * (-Real.sin (2 * x) * 2)) - 10 * x +
          (18 * Real.sin (2 * x) + 18 * x * (Real.cos (2 * x) * 2)) +
          9 * (-Real.sin (2 * x) * 2)) x := by
      have t1 : HasDerivAt (fun s : ℝ => -4 * s ^ 4) (-16 * x ^ 3) x := by
        convert ((hasDerivAt_pow 4 x).const_mul (-4 : ℝ)) using 1; norm_num; ring
      have t2 : HasDerivAt (fun s : ℝ => 2 * s ^ 3 * Real.sin (2 * s))
          (6 * x ^ 2 * Real.sin (2 * x) + 2 * x ^ 3 * (Real.cos (2 * x) * 2)) x := by
        have ha : HasDerivAt (fun s : ℝ => 2 * s ^ 3) (6 * x ^ 2) x := by
          convert ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)) using 1; norm_num; ring
        exact ha.mul hsin2
      have t3 : HasDerivAt (fun s : ℝ => 13 * s ^ 2 * Real.cos (2 * s))
          (26 * x * Real.cos (2 * x) + 13 * x ^ 2 * (-Real.sin (2 * x) * 2)) x := by
        have ha : HasDerivAt (fun s : ℝ => 13 * s ^ 2) (26 * x) x := by
          convert ((hasDerivAt_pow 2 x).const_mul (13 : ℝ)) using 1; norm_num; ring
        exact ha.mul hcos2
      have t4 : HasDerivAt (fun s : ℝ => 5 * s ^ 2) (10 * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (5 : ℝ)) using 1; norm_num; ring
      have t5 : HasDerivAt (fun s : ℝ => 18 * s * Real.sin (2 * s))
          (18 * Real.sin (2 * x) + 18 * x * (Real.cos (2 * x) * 2)) x := by
        have ha : HasDerivAt (fun s : ℝ => 18 * s) 18 x := by
          simpa using (hasDerivAt_id x).const_mul (18 : ℝ)
        exact ha.mul hsin2
      have t6 : HasDerivAt (fun s : ℝ => 9 * Real.cos (2 * s)) (9 * (-Real.sin (2 * x) * 2)) x :=
        hcos2.const_mul 9
      exact (((((t1.sub t2).sub t3).sub t4).add t5).add t6).sub_const 9
    have hD : HasDerivAt (fun s : ℝ => 10 * s ^ 5) (50 * x ^ 4) x := by
      convert ((hasDerivAt_pow 5 x).const_mul (10 : ℝ)) using 1; norm_num; ring
    have hq := hP.div hD (by positivity : 10 * x ^ 5 ≠ 0)
    convert hq using 1
    unfold sphericalBesselJ2
    rw [ite_eq_right hxne]
    dsimp only [P]
    have hs2 : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
    have hc2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']; ring
    rw [hs2, hc2]
    field_simp [hxne]
    linear_combination (4500 * x ^ 2) * Real.sin_sq_add_cos_sq x
  have hH_zero : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h4x : Tendsto (fun x : ℝ => 4 * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => 4 * x) := continuous_const.mul continuous_id
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    refine squeeze_zero_norm' (a := fun x => 4 * x) ?_ h4x
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have htb := trig_taylor_bounds (show 0 ≤ 2 * x by linarith)
    dsimp only [H, P]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 10 * x ^ 5),
        div_le_iff₀ (by positivity : 0 < 10 * x ^ 5), abs_le]
    have hpow8 : x ^ 8 ≤ x ^ 6 := by nlinarith [pow_nonneg (le_of_lt hx0) 6]
    have hpow10 : x ^ 10 ≤ x ^ 6 := by nlinarith [pow_nonneg (le_of_lt hx0) 6]
    have hc_lo := htb.1.2.2
    have hc_hi := htb.1.2.1
    have hs_lo := htb.2.2.2
    have hs_hi := htb.2.2.1
    constructor
    · nlinarith [pow_nonneg (le_of_lt hx0) 2, pow_nonneg (le_of_lt hx0) 4, pow_nonneg (le_of_lt hx0) 6]
    · nlinarith [pow_nonneg (le_of_lt hx0) 2, pow_nonneg (le_of_lt hx0) 4, pow_nonneg (le_of_lt hx0) 6]
  have hH_top : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => 6 / x) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    dsimp only [H, P]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 10 * x ^ 5)]
    have hP_le : |P x| ≤ 60 * x ^ 4 := by
      dsimp only [P]
      have hs := Real.abs_sin_le_one (2 * x)
      have hc := Real.abs_cos_le_one (2 * x)
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      have hx24 : x ^ 2 ≤ x ^ 4 := by nlinarith
      have hx34 : x ^ 3 ≤ x ^ 4 := by nlinarith
      have hx14 : x ≤ x ^ 4 := by nlinarith
      have h14 : 1 ≤ x ^ 4 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith [abs_le.mp hs, abs_le.mp hc]
    calc
      |P x| / (10 * x ^ 5) ≤ (60 * x ^ 4) / (10 * x ^ 5) :=
        div_le_div_of_nonneg_right hP_le (by positivity)
      _ = 6 / x := by field_simp [ne_of_gt hx0]; ring
  have hdiff_int : IntegrableOn
      (fun x : ℝ => sphericalBesselJ2 x ^ 2 - (1 / 5) * (Real.sin x ^ 2 / x ^ 2))
      (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_sphericalBesselJ2_sq.sub (integrableOn_sin_sq_div_sq.const_mul (1 / 5))
  have h_Ioi_a : ∀ a : ℝ, 0 < a →
      ∫ x in Set.Ioi a, (sphericalBesselJ2 x ^ 2 - (1 / 5) * (Real.sin x ^ 2 / x ^ 2)) = -H a := by
    intro a ha
    have hcont : ContinuousWithinAt H (Set.Ici a) a :=
      (hH_deriv a ha).continuousAt.continuousWithinAt
    have hder : ∀ x ∈ Set.Ioi a,
        HasDerivAt H (sphericalBesselJ2 x ^ 2 - (1 / 5) * (Real.sin x ^ 2 / x ^ 2)) x :=
      fun x hx => hH_deriv x (lt_trans ha hx)
    have hint_a : IntegrableOn
        (fun x : ℝ => sphericalBesselJ2 x ^ 2 - (1 / 5) * (Real.sin x ^ 2 / x ^ 2))
        (Set.Ioi a) volume :=
      hdiff_int.mono_set (fun x hx => lt_trans ha hx)
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hint_a hH_top
  -- Take a → 0⁺ via Dominated Convergence on indicator functions!
  let f : ℝ → ℝ := fun x => sphericalBesselJ2 x ^ 2 - (1 / 5) * (Real.sin x ^ 2 / x ^ 2)
  have hlim_lhs : Tendsto (fun a : ℝ => ∫ x in Set.Ioi a, f x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Set.Ioi (0 : ℝ), f x)) := by
    have hrew : ∀ a : ℝ, ∫ x in Set.Ioi a, f x = ∫ x : ℝ, (Set.Ioi a).indicator f x :=
      fun a => (integral_indicator measurableSet_Ioi).symm
    simp_rw [hrew]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x => ‖(Set.Ioi (0 : ℝ)).indicator f x‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact ((hdiff_int.mono_set (fun x hx => lt_trans ha hx)).integrable_indicator measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha0 : 0 < a := ha
      filter_upwards with x
      by_cases hxa : x ∈ Set.Ioi a
      · have hx0 : x ∈ Set.Ioi (0 : ℝ) := lt_trans ha0 hxa
        simp [Set.indicator_of_mem hxa, Set.indicator_of_mem hx0]
      · simp [Set.indicator_of_notMem hxa]
    · exact (hdiff_int.integrable_indicator measurableSet_Ioi).norm
    · filter_upwards with x
      by_cases hx0 : (0 : ℝ) < x
      · have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (Set.Ioi a).indicator f x = (Set.Ioi (0 : ℝ)).indicator f x := by
          filter_upwards [Ioo_mem_nhdsGT hx0] with a ha
          rw [Set.indicator_of_mem (show x ∈ Set.Ioi a from ha.2),
              Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx0)]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (Set.Ioi a).indicator f x = (Set.Ioi (0 : ℝ)).indicator f x := by
          filter_upwards [self_mem_nhdsWithin] with a ha
          have hna : x ∉ Set.Ioi a := fun h => hx0 (lt_trans ha h)
          rw [Set.indicator_of_notMem hna, Set.indicator_of_notMem hx0]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hlim_rhs : Tendsto (fun a : ℝ => ∫ x in Set.Ioi a, f x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (by have := hH_zero.neg; rwa [neg_zero] at this : Tendsto (fun a => -H a) (𝓝[>] (0 : ℝ)) (𝓝 0)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with a ha; exact (h_Ioi_a a ha).symm)
  have hzero : ∫ x in Set.Ioi (0 : ℝ), f x = 0 := tendsto_nhds_unique hlim_lhs hlim_rhs
  dsimp only [f] at hzero
  rw [integral_sub integrableOn_sphericalBesselJ2_sq (integrableOn_sin_sq_div_sq.const_mul (1 / 5)),
      integral_const_mul, integral_sin_sq_div_sq] at hzero
  linarith

/-! ### Part 3 — Exact Sonine 2D Fourier Transforms of Galin's Unit-Disk Pressure Modes (Theorem 3b Steps 3–4) -/

/-- Exact 1D Legendre-2 cosine Fourier integral:
for every `ρ > 0`, `∫ u in (-1 : ℝ)..1, ((3 * u ^ 2 - 1) / 2) * Real.cos (ρ * u) = -2 * sphericalBesselJ2 ρ`. -/
lemma integral_legendre2_cos {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ u in (-1 : ℝ)..1, ((3 * u ^ 2 - 1) / 2) * Real.cos (ρ * u)) = -2 * sphericalBesselJ2 ρ := by
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  let F : ℝ → ℝ := fun u =>
    ((3 * u ^ 2 - 1) / (2 * ρ) - 3 / ρ ^ 3) * Real.sin (ρ * u) + (3 * u / ρ ^ 2) * Real.cos (ρ * u)
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (((3 * u ^ 2 - 1) / 2) * Real.cos (ρ * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun s => ρ * s) ρ u := by
      simpa using (hasDerivAt_id u).const_mul ρ
    have h1a : HasDerivAt (fun s : ℝ => (3 * s ^ 2 - 1) / (2 * ρ) - 3 / ρ ^ 3) (3 * u / ρ) u := by
      have hp : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 1) (6 * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul (3 : ℝ)).sub_const 1 using 1
        norm_num; ring
      have hd := (hp.div_const (2 * ρ)).sub_const (3 / ρ ^ 3)
      convert hd using 1
      field_simp [hρne]; ring
    have h1 := h1a.mul hlin.sin
    have h2a : HasDerivAt (fun s : ℝ => 3 * s / ρ ^ 2) (3 / ρ ^ 2) u := by
      simpa using ((hasDerivAt_id u).const_mul (3 : ℝ)).div_const (ρ ^ 2)
    have h2 := h2a.mul hlin.cos
    convert h1.add h2 using 1
    field_simp [hρne]
    ring
  have hcont : Continuous (fun u : ℝ => ((3 * u ^ 2 - 1) / 2) * Real.cos (ρ * u)) :=
    (((continuous_const.mul (continuous_pow 2)).sub continuous_const).div_const 2).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]
  unfold sphericalBesselJ2
  rw [ite_eq_right hρne]
  simp only [mul_one, mul_neg, Real.sin_neg, Real.cos_neg]
  field_simp [hρne]
  ring

/-- Oddness: `∫ u in (-1 : ℝ)..1, ((3 * u ^ 2 - 1) / 2) * Real.sin (ρ * u) = 0`. -/
lemma integral_legendre2_sin (ρ : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((3 * u ^ 2 - 1) / 2) * Real.sin (ρ * u)) = 0 := by
  have hneg := intervalIntegral.integral_comp_neg
    (fun u : ℝ => ((3 * u ^ 2 - 1) / 2) * Real.sin (ρ * u)) (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at hneg
  have hrew : (∫ x in (-1 : ℝ)..1, ((3 * (-x) ^ 2 - 1) / 2) * Real.sin (ρ * -x)) =
      -(∫ x in (-1 : ℝ)..1, ((3 * x ^ 2 - 1) / 2) * Real.sin (ρ * x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [neg_sq, mul_neg, Real.sin_neg]
    ring
  linarith

/-- Exact complex 1D Legendre-2 Fourier integral for `ρ > 0`. -/
lemma integral_legendre2_exp {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ u in Set.Ioo (-1 : ℝ) 1,
        (((3 * u ^ 2 - 1) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ))) =
      ((-2 * sphericalBesselJ2 ρ : ℝ) : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hexp : ∀ u : ℝ,
      (((3 * u ^ 2 - 1) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ)) =
        ((((3 * u ^ 2 - 1) / 2) * Real.cos (ρ * u) : ℝ) : ℂ) -
        Complex.I * ((((3 * u ^ 2 - 1) / 2) * Real.sin (ρ * u) : ℝ) : ℂ) := by
    intro u
    have h1 : -Complex.I * ((ρ * u : ℝ) : ℂ) = ((-(ρ * u) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp_rw [hexp]
  have hc_re : Continuous (fun u : ℝ => ((((3 * u ^ 2 - 1) / 2) * Real.cos (ρ * u) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((((continuous_const.mul (continuous_pow 2)).sub continuous_const).div_const 2).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hc_im : Continuous (fun u : ℝ => Complex.I * ((((3 * u ^ 2 - 1) / 2) * Real.sin (ρ * u) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      ((((continuous_const.mul (continuous_pow 2)).sub continuous_const).div_const 2).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  rw [intervalIntegral.integral_sub (hc_re.intervalIntegrable _ _) (hc_im.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_legendre2_cos hρ, integral_legendre2_sin ρ]
  simp

/-- Helper: exact `lintegral` of `(R^2 - v^2)^{-1/2}` on `(-R, R)` equals `π` for every `R > 0`. -/
lemma lintegral_inv_sqrt_semicircle {R : ℝ} (hR : 0 < R) :
    (∫⁻ v in Set.Ioo (-R) R, ENNReal.ofReal ((Real.sqrt (R ^ 2 - v ^ 2))⁻¹)) = ENNReal.ofReal Real.pi := by
  have himg : (fun t : ℝ => R * Real.sin t) '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) = Set.Ioo (-R) R := by
    ext v; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hs1 : -1 < Real.sin t := by
        have := Real.strictMonoOn_sin ⟨le_refl _, by linarith [Real.pi_pos]⟩
          ⟨le_of_lt ht1, le_of_lt ht2⟩ ht1
        simpa [Real.sin_neg, Real.sin_pi_div_two] using this
      have hs2 : Real.sin t < 1 := by
        have := Real.strictMonoOn_sin ⟨le_of_lt ht1, le_of_lt ht2⟩
          ⟨by linarith [Real.pi_pos], le_refl _⟩ ht2
        simpa [Real.sin_pi_div_two] using this
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hv1, hv2⟩
      refine ⟨Real.arcsin (v / R), ⟨?_, ?_⟩, ?_⟩
      · have hgt : -1 < v / R := by rw [lt_div_iff₀ hR]; linarith
        have := Real.strictMonoOn_arcsin ⟨le_refl _, by norm_num⟩
          ⟨le_of_lt hgt, by rw [div_le_one hR]; linarith⟩ hgt
        simpa [Real.arcsin_neg, Real.arcsin_one] using this
      · have hlt : v / R < 1 := by rw [div_lt_one hR]; linarith
        have := Real.strictMonoOn_arcsin ⟨by rw [le_div_iff₀ hR]; linarith, le_of_lt hlt⟩
          ⟨by norm_num, le_refl _⟩ hlt
        simpa [Real.arcsin_one] using this
      · rw [Real.sin_arcsin (by rw [le_div_iff₀ hR]; linarith) (by rw [div_le_one hR]; linarith)]
        exact mul_div_cancel₀ v (ne_of_gt hR)
  have hinj : Set.InjOn (fun t : ℝ => R * Real.sin t) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    fun t1 ht1 t2 ht2 heq => Real.strictMonoOn_sin.injOn ⟨le_of_lt ht1.1, le_of_lt ht1.2⟩
      ⟨le_of_lt ht2.1, le_of_lt ht2.2⟩ (mul_left_cancel₀ (ne_of_gt hR) heq)
  have hderiv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivWithinAt (fun s : ℝ => R * Real.sin s) (R * Real.cos t)
        (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) t :=
    fun t _ => ((Real.hasDerivAt_sin t).const_mul R).hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  have hcongr : ∫⁻ t in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ENNReal.ofReal |R * Real.cos t| * ENNReal.ofReal ((Real.sqrt (R ^ 2 - (R * Real.sin t) ^ 2))⁻¹) =
      ∫⁻ _t in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), (1 : ENNReal) := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have hpos : 0 < R * Real.cos t := mul_pos hR (Real.cos_pos_of_mem_Ioo ht)
    have hsq : R ^ 2 - (R * Real.sin t) ^ 2 = (R * Real.cos t) ^ 2 := by
      linear_combination -(R ^ 2) * Real.sin_sq_add_cos_sq t
    rw [hsq, Real.sqrt_sq (le_of_lt hpos), abs_of_pos hpos,
        ← ENNReal.ofReal_mul (le_of_lt hpos), mul_inv_cancel₀ (ne_of_gt hpos), ENNReal.ofReal_one]
  rw [hcongr, setLIntegral_const, one_mul, Real.volume_Ioo]
  congr 1; ring

/-- Helper: integrability of `(R^2 - v^2)^{-1/2}` on `(-R, R)` for every `R > 0`. -/
lemma integrableOn_inv_sqrt_semicircle {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun v : ℝ => (Real.sqrt (R ^ 2 - v ^ 2))⁻¹) (Set.Ioo (-R) R) volume := by
  have hcont : ContinuousOn (fun v : ℝ => (Real.sqrt (R ^ 2 - v ^ 2))⁻¹) (Set.Ioo (-R) R) :=
    ContinuousOn.inv₀ (Continuous.continuousOn (Continuous.sqrt (continuous_const.sub (continuous_pow 2))))
      (fun v hv => ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hv.1, hv.2])))
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  rw [HasFiniteIntegral]
  have h1 : (∫⁻ v in Set.Ioo (-R) R, ‖(Real.sqrt (R ^ 2 - v ^ 2))⁻¹‖ₑ) =
      ∫⁻ v in Set.Ioo (-R) R, ENNReal.ofReal ((Real.sqrt (R ^ 2 - v ^ 2))⁻¹) :=
    setLIntegral_congr_fun measurableSet_Ioo (fun _ _ => Real.eNorm_eq_ofReal (by positivity))
  rw [h1, lintegral_inv_sqrt_semicircle hR]
  exact ENNReal.ofReal_lt_top

/-- Exact 1D semicircle integrals on `(-R, R)` for `R > 0`:
`∫_{-R}^R (R^2 - v^2)^{-1/2} dv = π`, `∫_{-R}^R v (R^2 - v^2)^{-1/2} dv = 0`,
`∫_{-R}^R v^2 (R^2 - v^2)^{-1/2} dv = (π/2) R^2`. -/
lemma integral_semicircle_moments {R : ℝ} (hR : 0 < R) :
    (∫ v in Set.Ioo (-R) R, (Real.sqrt (R ^ 2 - v ^ 2))⁻¹) = Real.pi ∧
    (∫ v in Set.Ioo (-R) R, v / Real.sqrt (R ^ 2 - v ^ 2)) = 0 ∧
    (∫ v in Set.Ioo (-R) R, v ^ 2 / Real.sqrt (R ^ 2 - v ^ 2)) = (Real.pi / 2) * R ^ 2 := by
  have himg : (fun t : ℝ => R * Real.sin t) '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) = Set.Ioo (-R) R := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hs1 : -1 < Real.sin t := by
        have := Real.strictMonoOn_sin ⟨le_refl _, by linarith [Real.pi_pos]⟩
          ⟨le_of_lt ht1, le_of_lt ht2⟩ ht1
        simpa [Real.sin_neg, Real.sin_pi_div_two] using this
      have hs2 : Real.sin t < 1 := by
        have := Real.strictMonoOn_sin ⟨le_of_lt ht1, le_of_lt ht2⟩
          ⟨by linarith [Real.pi_pos], le_refl _⟩ ht2
        simpa [Real.sin_pi_div_two] using this
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hv1, hv2⟩
      refine ⟨Real.arcsin (v / R), ⟨?_, ?_⟩, ?_⟩
      · have hgt : -1 < v / R := by rw [lt_div_iff₀ hR]; linarith
        have := Real.strictMonoOn_arcsin ⟨le_refl _, by norm_num⟩
          ⟨le_of_lt hgt, by rw [div_le_one hR]; linarith⟩ hgt
        simpa [Real.arcsin_neg, Real.arcsin_one] using this
      · have hlt : v / R < 1 := by rw [div_lt_one hR]; linarith
        have := Real.strictMonoOn_arcsin ⟨by rw [le_div_iff₀ hR]; linarith, le_of_lt hlt⟩
          ⟨by norm_num, le_refl _⟩ hlt
        simpa [Real.arcsin_one] using this
      · rw [Real.sin_arcsin (by rw [le_div_iff₀ hR]; linarith) (by rw [div_le_one hR]; linarith)]
        exact mul_div_cancel₀ v (ne_of_gt hR)
  have hinj : Set.InjOn (fun t : ℝ => R * Real.sin t) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro t1 ht1 t2 ht2 heq
    have hs : Real.sin t1 = Real.sin t2 := mul_left_cancel₀ (ne_of_gt hR) heq
    exact Real.strictMonoOn_sin.injOn ⟨le_of_lt ht1.1, le_of_lt ht1.2⟩ ⟨le_of_lt ht2.1, le_of_lt ht2.2⟩ hs
  have hderiv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivWithinAt (fun s : ℝ => R * Real.sin s) (R * Real.cos t)
        (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) t :=
    fun t _ => ((Real.hasDerivAt_sin t).const_mul R).hasDerivWithinAt
  have hrad : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      Real.sqrt (R ^ 2 - (R * Real.sin t) ^ 2) = R * Real.cos t ∧ 0 < R * Real.cos t := by
    intro t ht
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
    have hpos : 0 < R * Real.cos t := mul_pos hR hc
    refine ⟨?_, hpos⟩
    have hsq : R ^ 2 - (R * Real.sin t) ^ 2 = (R * Real.cos t) ^ 2 := by
      linear_combination -(R ^ 2) * Real.sin_sq_add_cos_sq t
    rw [hsq, Real.sqrt_sq (le_of_lt hpos)]
  have hchg : ∀ (g : ℝ → ℝ),
      (∫ v in Set.Ioo (-R) R, g v) =
        ∫ t in (-(Real.pi / 2))..(Real.pi / 2), (R * Real.cos t) * g (R * Real.sin t) := by
    intro g
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    rw [abs_of_pos (hrad t ht).2, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hchg]
    have hcongr : (∫ t in (-(Real.pi / 2))..(Real.pi / 2),
        R * Real.cos t * (Real.sqrt (R ^ 2 - (R * Real.sin t) ^ 2))⁻¹) =
        ∫ _t in (-(Real.pi / 2))..(Real.pi / 2), (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [(hrad t ht).1, mul_inv_cancel₀ (ne_of_gt (hrad t ht).2)]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [hchg]
    have hcongr : (∫ t in (-(Real.pi / 2))..(Real.pi / 2),
        R * Real.cos t * (R * Real.sin t / Real.sqrt (R ^ 2 - (R * Real.sin t) ^ 2))) =
        ∫ t in (-(Real.pi / 2))..(Real.pi / 2), R * Real.sin t := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [(hrad t ht).1]
      have hcne : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ht)
      field_simp [ne_of_gt hR, hcne]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_neg, sub_self, mul_zero]
  · rw [hchg]
    have hcongr : (∫ t in (-(Real.pi / 2))..(Real.pi / 2),
        R * Real.cos t * ((R * Real.sin t) ^ 2 / Real.sqrt (R ^ 2 - (R * Real.sin t) ^ 2))) =
        ∫ t in (-(Real.pi / 2))..(Real.pi / 2), R ^ 2 * Real.sin t ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [(hrad t ht).1]
      have hcne : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ht)
      field_simp [ne_of_gt hR, hcne]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsin2 : (∫ t in (-(Real.pi / 2))..(Real.pi / 2), Real.sin t ^ 2) = Real.pi / 2 := by
      have hrew : ∀ t : ℝ, Real.sin t ^ 2 = (1 - Real.cos (2 * t)) / 2 := fun t => by
        rw [Real.cos_two_mul', Real.cos_sq']; ring
      simp_rw [hrew]
      have hderiv : ∀ t ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
          HasDerivAt (fun s => s / 2 - Real.sin (2 * s) / 4) ((1 - Real.cos (2 * t)) / 2) t := by
        intro t _
        have h2t : HasDerivAt (fun s => 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have hsub : HasDerivAt (fun s => s / 2 - Real.sin (2 * s) / 4)
            (1 / 2 - Real.cos (2 * t) * 2 / 4) t :=
          ((hasDerivAt_id t).div_const 2).sub ((h2t.sin).div_const 4)
        convert hsub using 1; ring
      have hc : Continuous (fun t : ℝ => (1 - Real.cos (2 * t)) / 2) :=
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, show 2 * -(Real.pi / 2) = -Real.pi by ring,
          Real.sin_pi, Real.sin_neg, Real.sin_pi]
      ring
    rw [hsin2]; ring

/-- Orthogonal 2D rotation by angle `θ` on `R2 = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot2Equiv (θ : ℝ) : R2 ≃ₗᵢ[ℝ] R2 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x => WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
      invFun := fun x => WithLp.toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        ext i; fin_cases i <;> simp
        · linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
        · linear_combination (x 1) * Real.cos_sq_add_sin_sq θ
      right_inv := fun x => by
        ext i; fin_cases i <;> simp
        · linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
        · linear_combination (x 1) * Real.cos_sq_add_sin_sq θ }
    (fun x => by
      change ‖WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]‖ ≤ ‖x‖
      have hsq : ‖WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]‖ ^ 2 =
          ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1])])
    (fun x => by
      change ‖WithLp.toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1]‖ ≤ ‖x‖
      have hsq : ‖WithLp.toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1]‖ ^ 2 =
          ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1])])

lemma rot2Equiv_apply (θ : ℝ) (x : R2) :
    rot2Equiv θ x = WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1] := rfl

/-- Integrability of `(1 - u^2 - v^2)^{-1/2}` on the unit disk in `ℝ × ℝ`. -/
lemma integrable_inv_sqrt_unitDisk :
    Integrable (fun p : ℝ × ℝ =>
      if p.1 ^ 2 + p.2 ^ 2 < 1 then (Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)))⁻¹ else 0)
      (volume.prod volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      if p.1 ^ 2 + p.2 ^ 2 < 1 then (Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)))⁻¹ else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const
    · exact (Real.continuous_sqrt.measurable.comp (measurable_const.sub
        ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))).inv
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h1 : (∫⁻ p : ℝ × ℝ,
      ‖if p.1 ^ 2 + p.2 ^ 2 < 1 then (Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)))⁻¹ else 0‖ₑ ∂(volume.prod volume)) =
      ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (if p.1 ^ 2 + p.2 ^ 2 < 1 then (Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)))⁻¹ else 0)
        ∂(volume.prod volume) := by
    refine lintegral_congr (fun p => ?_)
    rw [Real.eNorm_eq_ofReal]
    split_ifs <;> positivity
  rw [h1, lintegral_prod (f := fun p : ℝ × ℝ =>
    ENNReal.ofReal (if p.1 ^ 2 + p.2 ^ 2 < 1 then (Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)))⁻¹ else 0))
    (ENNReal.measurable_ofReal.comp hmeas).aemeasurable]
  have hinner : ∀ u : ℝ,
      (∫⁻ v : ℝ, ENNReal.ofReal (if u ^ 2 + v ^ 2 < 1 then (Real.sqrt (1 - (u ^ 2 + v ^ 2)))⁻¹ else 0)) =
        if u ∈ Set.Ioo (-1 : ℝ) 1 then ENNReal.ofReal Real.pi else 0 := by
    intro u
    by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1
    · rw [ite_eq_left hu]
      have h1mu : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      set R := Real.sqrt (1 - u ^ 2)
      have hR : 0 < R := Real.sqrt_pos.mpr h1mu
      have hR2 : R ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (le_of_lt h1mu)
      have hset : ∀ v : ℝ, u ^ 2 + v ^ 2 < 1 ↔ v ∈ Set.Ioo (-R) R := by
        intro v; simp only [Set.mem_Ioo]
        constructor
        · intro hlt
          have hv2 : v ^ 2 < R ^ 2 := by linarith
          exact abs_lt.mp (by nlinarith [sq_abs v, abs_nonneg v])
        · intro ⟨h1, h2⟩
          have habs : |v| < R := abs_lt.mpr ⟨h1, h2⟩
          have hv2 : v ^ 2 < R ^ 2 := by nlinarith [sq_abs v, abs_nonneg v]
          linarith
      have heq_ind : (fun v : ℝ => ENNReal.ofReal (if u ^ 2 + v ^ 2 < 1 then (Real.sqrt (1 - (u ^ 2 + v ^ 2)))⁻¹ else 0)) =
          (Set.Ioo (-R) R).indicator (fun v => ENNReal.ofReal ((Real.sqrt (R ^ 2 - v ^ 2))⁻¹)) := by
        ext v
        by_cases hv : v ∈ Set.Ioo (-R) R
        · rw [Set.indicator_of_mem hv, ite_eq_left ((hset v).mpr hv), hR2]; ring_nf
        · rw [Set.indicator_of_notMem hv, ite_eq_right (fun h => hv ((hset v).mp h)), ENNReal.ofReal_zero]
      rw [heq_ind, lintegral_indicator measurableSet_Ioo]
      exact lintegral_inv_sqrt_semicircle hR
    · rw [ite_eq_right hu]
      have h0 : ∀ v : ℝ, ¬(u ^ 2 + v ^ 2 < 1) := by
        intro v hlt
        apply hu
        have hu2 : u ^ 2 < 1 := by nlinarith [sq_nonneg v]
        exact abs_lt.mp (by nlinarith [sq_abs u, abs_nonneg u])
      simp [h0]
  simp_rw [hinner]
  have hind : (fun u : ℝ => if u ∈ Set.Ioo (-1 : ℝ) 1 then ENNReal.ofReal Real.pi else 0) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal Real.pi) := by
    ext u; by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hu]
  rw [hind, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Theorem 3b Step 3(a) — Exact Sonine 2D Fourier Transform of Galin's Radial Mode $\mu_+$:**
For every wavevector $\mathbf{Q} = (\rho\cos\theta, \rho\sin\theta)$ with $\rho > 0$,
`fourierTransform2D galinMuPlus Q = -(2 * π / 3) * sphericalBesselJ2 ρ`. -/
theorem fourierTransform2D_galinMuPlus {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    fourierTransform2D galinMuPlus (WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]) =
      ((-(2 * Real.pi / 3) * sphericalBesselJ2 ρ : ℝ) : ℂ) := by
  unfold fourierTransform2D
  set Q : R2 := WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]
  -- Rotate integration variable by rot2Equiv θ (measure-preserving linear isometry!)
  have hrot_mp : MeasurePreserving (rot2Equiv θ).toHomeomorph.toMeasurableEquiv volume volume :=
    (rot2Equiv θ).measurePreserving
  rw [← hrot_mp.integral_comp']
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hrew_rot : ∀ x : R2,
      Complex.exp (-Complex.I * ((inner ℝ Q ((rot2Equiv θ).toHomeomorph.toMeasurableEquiv x) : ℝ) : ℂ)) *
          (galinMuPlus ((rot2Equiv θ).toHomeomorph.toMeasurableEquiv x) : ℂ) =
      (fun p : ℝ × ℝ =>
        Complex.exp (-Complex.I * ((ρ * p.1 : ℝ) : ℂ)) *
          ((if p.1 ^ 2 + p.2 ^ 2 < 1 then
              (p.1 ^ 2 + p.2 ^ 2 - 2 / 3) / Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)) else 0 : ℝ) : ℂ)) (e x) := by
    intro x
    change Complex.exp (-Complex.I * ((inner ℝ Q (rot2Equiv θ x) : ℝ) : ℂ)) * (galinMuPlus (rot2Equiv θ x) : ℂ) = _
    have hinner : inner ℝ Q (rot2Equiv θ x) = ρ * (e x).1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, rot2Equiv_apply]
      simp only [Fin.sum_univ_two, dotProduct, star_trivial, Q, e,
        MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.finTwoArrow_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (ρ * x 0) * Real.cos_sq_add_sin_sq θ
    have hsq : (rot2Equiv θ x) 0 ^ 2 + (rot2Equiv θ x) 1 ^ 2 = (e x).1 ^ 2 + (e x).2 ^ 2 := by
      rw [rot2Equiv_apply]
      simp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply,
        MeasurableEquiv.finTwoArrow_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
    rw [hinner]
    unfold galinMuPlus
    rw [hsq]
  simp_rw [hrew_rot]
  rw [he_mp.integral_comp' (g := fun p : ℝ × ℝ =>
    Complex.exp (-Complex.I * ((ρ * p.1 : ℝ) : ℂ)) *
      ((if p.1 ^ 2 + p.2 ^ 2 < 1 then
          (p.1 ^ 2 + p.2 ^ 2 - 2 / 3) / Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)) else 0 : ℝ) : ℂ))]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-Complex.I * ((ρ * p.1 : ℝ) : ℂ)) *
        ((if p.1 ^ 2 + p.2 ^ 2 < 1 then
            (p.1 ^ 2 + p.2 ^ 2 - 2 / 3) / Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)) else 0 : ℝ) : ℂ))
      (volume.prod volume) := by
    refine (integrable_inv_sqrt_unitDisk.const_mul (2 : ℝ)).mono' ?_ ?_
    · refine ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))).measurable.mul
        (Complex.continuous_ofReal.measurable.comp ?_)).aestronglyMeasurable
      refine Measurable.ite
        (measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const)
        ((((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).sub measurable_const).div
          (Real.continuous_sqrt.measurable.comp (measurable_const.sub
            ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))))
        measurable_const
    · filter_upwards with p
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-Complex.I * ((ρ * p.1 : ℝ) : ℂ))‖ = 1 := by
        have h1 : -Complex.I * ((ρ * p.1 : ℝ) : ℂ) = ((-(ρ * p.1) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 1
      · rw [ite_eq_left hp, ite_eq_left hp, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
        have habs : |p.1 ^ 2 + p.2 ^ 2 - 2 / 3| ≤ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        exact mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr (Real.sqrt_nonneg (1 - (p.1 ^ 2 + p.2 ^ 2))))
      · simp [hp]
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  -- Evaluate inner v-integral for every u
  have hinner : ∀ u : ℝ,
      (∫ v : ℝ, Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ)) *
        ((if u ^ 2 + v ^ 2 < 1 then
            (u ^ 2 + v ^ 2 - 2 / 3) / Real.sqrt (1 - (u ^ 2 + v ^ 2)) else 0 : ℝ) : ℂ)) =
      (Set.Ioo (-1 : ℝ) 1).indicator
        (fun u => (((Real.pi / 3) * ((3 * u ^ 2 - 1) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ))) u := by
    intro u
    rw [integral_const_mul]
    have hof : (∫ v : ℝ, ((if u ^ 2 + v ^ 2 < 1 then
        (u ^ 2 + v ^ 2 - 2 / 3) / Real.sqrt (1 - (u ^ 2 + v ^ 2)) else 0 : ℝ) : ℂ)) =
        ((∫ v : ℝ, if u ^ 2 + v ^ 2 < 1 then
          (u ^ 2 + v ^ 2 - 2 / 3) / Real.sqrt (1 - (u ^ 2 + v ^ 2)) else 0 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]
    by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have h1mu : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      set R := Real.sqrt (1 - u ^ 2)
      have hR : 0 < R := Real.sqrt_pos.mpr h1mu
      have hR2 : R ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (le_of_lt h1mu)
      have hset : ∀ v : ℝ, u ^ 2 + v ^ 2 < 1 ↔ v ∈ Set.Ioo (-R) R := by
        intro v; simp only [Set.mem_Ioo]
        constructor
        · intro hlt; exact abs_lt.mp (by nlinarith [sq_abs v, abs_nonneg v])
        · intro ⟨h1, h2⟩; have habs : |v| < R := abs_lt.mpr ⟨h1, h2⟩; nlinarith [sq_abs v, abs_nonneg v]
      have hrew_v : (fun v : ℝ => if u ^ 2 + v ^ 2 < 1 then
            (u ^ 2 + v ^ 2 - 2 / 3) / Real.sqrt (1 - (u ^ 2 + v ^ 2)) else 0) =
          (Set.Ioo (-R) R).indicator (fun v =>
            (u ^ 2 - 2 / 3) * (Real.sqrt (R ^ 2 - v ^ 2))⁻¹ + v ^ 2 / Real.sqrt (R ^ 2 - v ^ 2)) := by
        ext v
        by_cases hv : v ∈ Set.Ioo (-R) R
        · rw [Set.indicator_of_mem hv, ite_eq_left ((hset v).mpr hv), hR2]
          have hsub : 1 - (u ^ 2 + v ^ 2) = 1 - u ^ 2 - v ^ 2 := by ring
          rw [hsub]; ring
        · rw [Set.indicator_of_notMem hv, ite_eq_right (fun h => hv ((hset v).mp h))]
      rw [hrew_v, integral_indicator measurableSet_Ioo]
      have hinv_int : IntegrableOn (fun v : ℝ => (Real.sqrt (R ^ 2 - v ^ 2))⁻¹) (Set.Ioo (-R) R) volume :=
        integrableOn_inv_sqrt_semicircle hR
      have hv2_int : IntegrableOn (fun v : ℝ => v ^ 2 / Real.sqrt (R ^ 2 - v ^ 2)) (Set.Ioo (-R) R) volume := by
        refine (hinv_int.const_mul (R ^ 2)).mono' ?_ ?_
        · exact ((continuous_pow 2).continuousOn.div
            (Continuous.continuousOn (Continuous.sqrt (continuous_const.sub (continuous_pow 2))))
            (fun v hv => ne_of_gt (Real.sqrt_pos.mpr (by dsimp only [Pi.sub_apply]; nlinarith [hv.1, hv.2])))).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith [hv.1, hv.2]) (by positivity)
      rw [integral_add (hinv_int.const_mul _) hv2_int, integral_const_mul]
      have hm := integral_semicircle_moments hR
      rw [hm.1, hm.2.2, hR2]
      push_cast; ring
    · rw [Set.indicator_of_notMem hu]
      have h0 : ∀ v : ℝ, ¬(u ^ 2 + v ^ 2 < 1) := by
        intro v hlt; apply hu
        have hu2 : u ^ 2 < 1 := by nlinarith [sq_nonneg v]
        exact abs_lt.mp (by nlinarith [sq_abs u, abs_nonneg u])
      simp [h0]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo]
  have hpull : (∫ u in Set.Ioo (-1 : ℝ) 1,
      (((Real.pi / 3) * ((3 * u ^ 2 - 1) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ))) =
      ((Real.pi / 3 : ℝ) : ℂ) * ∫ u in Set.Ioo (-1 : ℝ) 1,
        (((3 * u ^ 2 - 1) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
    push_cast; ring
  rw [hpull, integral_legendre2_exp hρ]
  push_cast; ring

/-- **Theorem 3b Step 3(b) — Exact Sonine 2D Fourier Transform of Galin's Quadrupolar Mode $\mu_-$:**
For every wavevector $\mathbf{Q} = (\rho\cos\theta, \rho\sin\theta)$ with $\rho > 0$,
`fourierTransform2D galinMuMinus Q = -(2 * π * cos(2θ)) * sphericalBesselJ2 ρ`. -/
theorem fourierTransform2D_galinMuMinus {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    fourierTransform2D galinMuMinus (WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]) =
      ((-(2 * Real.pi * Real.cos (2 * θ)) * sphericalBesselJ2 ρ : ℝ) : ℂ) := by
  unfold fourierTransform2D
  set Q : R2 := WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]
  have hrot_mp : MeasurePreserving (rot2Equiv θ).toHomeomorph.toMeasurableEquiv volume volume :=
    (rot2Equiv θ).measurePreserving
  rw [← hrot_mp.integral_comp']
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hrew_rot : ∀ x : R2,
      Complex.exp (-Complex.I * ((inner ℝ Q ((rot2Equiv θ).toHomeomorph.toMeasurableEquiv x) : ℝ) : ℂ)) *
          (galinMuMinus ((rot2Equiv θ).toHomeomorph.toMeasurableEquiv x) : ℂ) =
      (fun p : ℝ × ℝ =>
        Complex.exp (-Complex.I * ((ρ * p.1 : ℝ) : ℂ)) *
          ((if p.1 ^ 2 + p.2 ^ 2 < 1 then
              (Real.cos (2 * θ) * (p.1 ^ 2 - p.2 ^ 2) - 2 * Real.sin (2 * θ) * (p.1 * p.2)) /
                Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)) else 0 : ℝ) : ℂ)) (e x) := by
    intro x
    change Complex.exp (-Complex.I * ((inner ℝ Q (rot2Equiv θ x) : ℝ) : ℂ)) * (galinMuMinus (rot2Equiv θ x) : ℂ) = _
    have hinner : inner ℝ Q (rot2Equiv θ x) = ρ * (e x).1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, rot2Equiv_apply]
      simp only [Fin.sum_univ_two, dotProduct, star_trivial, Q, e,
        MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.finTwoArrow_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (ρ * x 0) * Real.cos_sq_add_sin_sq θ
    have hsq : (rot2Equiv θ x) 0 ^ 2 + (rot2Equiv θ x) 1 ^ 2 = (e x).1 ^ 2 + (e x).2 ^ 2 := by
      rw [rot2Equiv_apply]
      simp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply,
        MeasurableEquiv.finTwoArrow_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
    have hquad : (rot2Equiv θ x) 0 ^ 2 - (rot2Equiv θ x) 1 ^ 2 =
        Real.cos (2 * θ) * ((e x).1 ^ 2 - (e x).2 ^ 2) - 2 * Real.sin (2 * θ) * ((e x).1 * (e x).2) := by
      rw [rot2Equiv_apply]
      simp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply,
        MeasurableEquiv.finTwoArrow_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_two_mul', Real.sin_two_mul]
      ring
    rw [hinner]
    unfold galinMuMinus
    rw [hsq, hquad]
  simp_rw [hrew_rot]
  rw [he_mp.integral_comp' (g := fun p : ℝ × ℝ =>
    Complex.exp (-Complex.I * ((ρ * p.1 : ℝ) : ℂ)) *
      ((if p.1 ^ 2 + p.2 ^ 2 < 1 then
          (Real.cos (2 * θ) * (p.1 ^ 2 - p.2 ^ 2) - 2 * Real.sin (2 * θ) * (p.1 * p.2)) /
            Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)) else 0 : ℝ) : ℂ))]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-Complex.I * ((ρ * p.1 : ℝ) : ℂ)) *
        ((if p.1 ^ 2 + p.2 ^ 2 < 1 then
            (Real.cos (2 * θ) * (p.1 ^ 2 - p.2 ^ 2) - 2 * Real.sin (2 * θ) * (p.1 * p.2)) /
              Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2)) else 0 : ℝ) : ℂ))
      (volume.prod volume) := by
    refine (integrable_inv_sqrt_unitDisk.const_mul (4 : ℝ)).mono' ?_ ?_
    · refine ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)))).measurable.mul
        (Complex.continuous_ofReal.measurable.comp ?_)).aestronglyMeasurable
      refine Measurable.ite
        (measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const)
        (((measurable_const.mul ((measurable_fst.pow_const 2).sub (measurable_snd.pow_const 2))).sub
          (measurable_const.mul (measurable_fst.mul measurable_snd))).div
          (Real.continuous_sqrt.measurable.comp (measurable_const.sub
            ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))))
        measurable_const
    · filter_upwards with p
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-Complex.I * ((ρ * p.1 : ℝ) : ℂ))‖ = 1 := by
        have h1 : -Complex.I * ((ρ * p.1 : ℝ) : ℂ) = ((-(ρ * p.1) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 1
      · rw [ite_eq_left hp, ite_eq_left hp, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
        have habs : |Real.cos (2 * θ) * (p.1 ^ 2 - p.2 ^ 2) - 2 * Real.sin (2 * θ) * (p.1 * p.2)| ≤ 4 := by
          have hc := abs_le.mp (Real.abs_cos_le_one (2 * θ))
          have hs := abs_le.mp (Real.abs_sin_le_one (2 * θ))
          have h1 : |p.1 ^ 2 - p.2 ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
          have h2 : |p.1 * p.2| ≤ 1 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg (p.1 + p.2)]
          have htri := abs_sub (Real.cos (2 * θ) * (p.1 ^ 2 - p.2 ^ 2)) (2 * Real.sin (2 * θ) * (p.1 * p.2))
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
          nlinarith [Real.abs_cos_le_one (2 * θ), Real.abs_sin_le_one (2 * θ), abs_nonneg (p.1 ^ 2 - p.2 ^ 2),
            abs_nonneg (p.1 * p.2)]
        exact mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr (Real.sqrt_nonneg (1 - (p.1 ^ 2 + p.2 ^ 2))))
      · simp [hp]
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  have hinner : ∀ u : ℝ,
      (∫ v : ℝ, Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ)) *
        ((if u ^ 2 + v ^ 2 < 1 then
            (Real.cos (2 * θ) * (u ^ 2 - v ^ 2) - 2 * Real.sin (2 * θ) * (u * v)) /
              Real.sqrt (1 - (u ^ 2 + v ^ 2)) else 0 : ℝ) : ℂ)) =
      (Set.Ioo (-1 : ℝ) 1).indicator
        (fun u => (((Real.pi * Real.cos (2 * θ)) * ((3 * u ^ 2 - 1) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ))) u := by
    intro u
    rw [integral_const_mul]
    have hof : (∫ v : ℝ, ((if u ^ 2 + v ^ 2 < 1 then
        (Real.cos (2 * θ) * (u ^ 2 - v ^ 2) - 2 * Real.sin (2 * θ) * (u * v)) /
          Real.sqrt (1 - (u ^ 2 + v ^ 2)) else 0 : ℝ) : ℂ)) =
        ((∫ v : ℝ, if u ^ 2 + v ^ 2 < 1 then
          (Real.cos (2 * θ) * (u ^ 2 - v ^ 2) - 2 * Real.sin (2 * θ) * (u * v)) /
            Real.sqrt (1 - (u ^ 2 + v ^ 2)) else 0 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]
    by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have h1mu : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      set R := Real.sqrt (1 - u ^ 2)
      have hR : 0 < R := Real.sqrt_pos.mpr h1mu
      have hR2 : R ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (le_of_lt h1mu)
      have hset : ∀ v : ℝ, u ^ 2 + v ^ 2 < 1 ↔ v ∈ Set.Ioo (-R) R := by
        intro v; simp only [Set.mem_Ioo]
        constructor
        · intro hlt; exact abs_lt.mp (by nlinarith [sq_abs v, abs_nonneg v])
        · intro ⟨h1, h2⟩; have habs : |v| < R := abs_lt.mpr ⟨h1, h2⟩; nlinarith [sq_abs v, abs_nonneg v]
      have hrew_v : (fun v : ℝ => if u ^ 2 + v ^ 2 < 1 then
            (Real.cos (2 * θ) * (u ^ 2 - v ^ 2) - 2 * Real.sin (2 * θ) * (u * v)) /
              Real.sqrt (1 - (u ^ 2 + v ^ 2)) else 0) =
          (Set.Ioo (-R) R).indicator (fun v =>
            ((Real.cos (2 * θ) * u ^ 2) * (Real.sqrt (R ^ 2 - v ^ 2))⁻¹ -
              Real.cos (2 * θ) * (v ^ 2 / Real.sqrt (R ^ 2 - v ^ 2))) -
            (2 * Real.sin (2 * θ) * u) * (v / Real.sqrt (R ^ 2 - v ^ 2))) := by
        ext v
        by_cases hv : v ∈ Set.Ioo (-R) R
        · rw [Set.indicator_of_mem hv, ite_eq_left ((hset v).mpr hv), hR2]
          have hsub : 1 - (u ^ 2 + v ^ 2) = 1 - u ^ 2 - v ^ 2 := by ring
          rw [hsub]; ring
        · rw [Set.indicator_of_notMem hv, ite_eq_right (fun h => hv ((hset v).mp h))]
      rw [hrew_v, integral_indicator measurableSet_Ioo]
      have hinv_int : IntegrableOn (fun v : ℝ => (Real.sqrt (R ^ 2 - v ^ 2))⁻¹) (Set.Ioo (-R) R) volume :=
        integrableOn_inv_sqrt_semicircle hR
      have hv1_int : IntegrableOn (fun v : ℝ => v / Real.sqrt (R ^ 2 - v ^ 2)) (Set.Ioo (-R) R) volume := by
        refine (hinv_int.const_mul R).mono' ?_ ?_
        · exact (continuousOn_id.div
            (Continuous.continuousOn (Continuous.sqrt (continuous_const.sub (continuous_pow 2))))
            (fun v hv => ne_of_gt (Real.sqrt_pos.mpr (by dsimp only [Pi.sub_apply]; nlinarith [hv.1, hv.2])))).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (le_of_lt (abs_lt.mpr hv)) (by positivity)
      have hv2_int : IntegrableOn (fun v : ℝ => v ^ 2 / Real.sqrt (R ^ 2 - v ^ 2)) (Set.Ioo (-R) R) volume := by
        refine (hinv_int.const_mul (R ^ 2)).mono' ?_ ?_
        · exact ((continuous_pow 2).continuousOn.div
            (Continuous.continuousOn (Continuous.sqrt (continuous_const.sub (continuous_pow 2))))
            (fun v hv => ne_of_gt (Real.sqrt_pos.mpr (by dsimp only [Pi.sub_apply]; nlinarith [hv.1, hv.2])))).aestronglyMeasurable
            measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith [hv.1, hv.2]) (by positivity)
      have h12_int : IntegrableOn (fun v : ℝ =>
          Real.cos (2 * θ) * u ^ 2 * (Real.sqrt (R ^ 2 - v ^ 2))⁻¹ -
            Real.cos (2 * θ) * (v ^ 2 / Real.sqrt (R ^ 2 - v ^ 2))) (Set.Ioo (-R) R) volume :=
        (hinv_int.const_mul _).sub (hv2_int.const_mul _)
      rw [integral_sub h12_int (hv1_int.const_mul _),
          integral_sub (hinv_int.const_mul _) (hv2_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
      have hm := integral_semicircle_moments hR
      rw [hm.1, hm.2.1, hm.2.2, hR2]
      push_cast; ring
    · rw [Set.indicator_of_notMem hu]
      have h0 : ∀ v : ℝ, ¬(u ^ 2 + v ^ 2 < 1) := by
        intro v hlt; apply hu
        have hu2 : u ^ 2 < 1 := by nlinarith [sq_nonneg v]
        exact abs_lt.mp (by nlinarith [sq_abs u, abs_nonneg u])
      simp [h0]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo]
  have hpull : (∫ u in Set.Ioo (-1 : ℝ) 1,
      (((Real.pi * Real.cos (2 * θ)) * ((3 * u ^ 2 - 1) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ))) =
      ((Real.pi * Real.cos (2 * θ) : ℝ) : ℂ) * ∫ u in Set.Ioo (-1 : ℝ) 1,
        (((3 * u ^ 2 - 1) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((ρ * u : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
    push_cast; ring
  rw [hpull, integral_legendre2_exp hρ]
  push_cast; ring

/-! ### Part 4 — Exact 2D Fourier Elastic Energy of Galin's Elliptical Pressure Field (Theorem 3b Step 4) -/

/-- Exact diagonal change-of-variables helper on `R2` for `(x 0, x 1) ↦ (a * X, b * Y)` (`a, b > 0`):
`∫ x : R2, f (WithLp.toLp 2 ![x 0 / a, x 1 / b]) = (a * b) • ∫ X : R2, f X`. -/
lemma integral_comp_diag_div_R2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : R2 → E) :
    (∫ x : R2, f (WithLp.toLp 2 ![x 0 / a, x 1 / b])) = (a * b) • ∫ X : R2, f X := by
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let F : ℝ × ℝ → E := fun p => f (WithLp.toLp 2 ![p.1, p.2])
  have h1 : (∫ x : R2, f (WithLp.toLp 2 ![x 0 / a, x 1 / b])) =
      ∫ p : ℝ × ℝ, F (a⁻¹ * p.1, b⁻¹ * p.2) := by
    have hrew : ∀ x : R2, f (WithLp.toLp 2 ![x 0 / a, x 1 / b]) =
        (fun p : ℝ × ℝ => F (a⁻¹ * p.1, b⁻¹ * p.2)) (e x) := by
      intro x; dsimp only [F, e]; simp [div_eq_inv_mul]
    simp_rw [hrew]
    exact he_mp.integral_comp' (g := fun p : ℝ × ℝ => F (a⁻¹ * p.1, b⁻¹ * p.2))
  have h2 : (∫ X : R2, f X) = ∫ p : ℝ × ℝ, F p := by
    have hrew : ∀ X : R2, f X = F (e X) := by
      intro X; dsimp only [F, e]; congr 1; ext i; fin_cases i <;> simp
    simp_rw [hrew]
    exact he_mp.integral_comp' (g := F)
  rw [h1, h2]
  let m1 : ℝ ≃ᵐ ℝ := Homeomorph.toMeasurableEquiv (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero (ne_of_gt ha)))
  let m2 : ℝ ≃ᵐ ℝ := Homeomorph.toMeasurableEquiv (Homeomorph.smulOfNeZero b⁻¹ (inv_ne_zero (ne_of_gt hb)))
  let m12 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := m1.prodCongr m2
  have hm1 : Measure.map m1 (volume : Measure ℝ) = ENNReal.ofReal a • volume := by
    ext s hs
    rw [Measure.map_apply m1.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : m1 ⁻¹' s = a • s := by
      ext x; simp only [Set.mem_preimage, Set.mem_smul_set, m1]
      change a⁻¹ * x ∈ s ↔ ∃ y ∈ s, a * y = x
      constructor
      · intro h; exact ⟨a⁻¹ * x, h, mul_inv_cancel_left₀ (ne_of_gt ha) x⟩
      · rintro ⟨y, hy, rfl⟩; rwa [inv_mul_cancel_left₀ (ne_of_gt ha)]
    rw [hpre, Measure.addHaar_smul (volume : Measure ℝ) a s]
    simp [abs_of_pos ha]
  have hm2 : Measure.map m2 (volume : Measure ℝ) = ENNReal.ofReal b • volume := by
    ext s hs
    rw [Measure.map_apply m2.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : m2 ⁻¹' s = b • s := by
      ext x; simp only [Set.mem_preimage, Set.mem_smul_set, m2]
      change b⁻¹ * x ∈ s ↔ ∃ y ∈ s, b * y = x
      constructor
      · intro h; exact ⟨b⁻¹ * x, h, mul_inv_cancel_left₀ (ne_of_gt hb) x⟩
      · rintro ⟨y, hy, rfl⟩; rwa [inv_mul_cancel_left₀ (ne_of_gt hb)]
    rw [hpre, Measure.addHaar_smul (volume : Measure ℝ) b s]
    simp [abs_of_pos hb]
  have hm12 : Measure.map m12 (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal (a * b) • volume := by
    rw [Measure.volume_eq_prod]
    have hmap : Measure.map m12 (volume.prod volume) =
        (Measure.map m1 volume).prod (Measure.map m2 volume) :=
      (Measure.map_prod_map volume volume m1.measurable m2.measurable).symm
    rw [hmap, hm1, hm2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ← ENNReal.ofReal_mul (le_of_lt ha)]
  have hcomp := integral_map_equiv (μ := (volume : Measure (ℝ × ℝ))) m12 F
  rw [hm12, integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (le_of_lt ha) (le_of_lt hb))] at hcomp
  exact hcomp.symm

/-- **Exact 2D Fourier Transform of Galin's Elliptical Pressure Field `galinPressure a b c1 c2`:**
For any semi-axes `a, b > 0`, mode weights `c1, c2 : ℝ`, and any wavevector
`k = (ρ cos θ / a, ρ sin θ / b)` (`ρ > 0`):
`fourierTransform2D (galinPressure a b c1 c2) k = -(2 π) * (c1 + c2 cos(2θ)) * sphericalBesselJ2 ρ`. -/
theorem fourierTransform2D_galinPressure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c1 c2 : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    fourierTransform2D (galinPressure a b c1 c2)
        (WithLp.toLp 2 ![ρ * Real.cos θ / a, ρ * Real.sin θ / b]) =
      ((-(2 * Real.pi) * (c1 + c2 * Real.cos (2 * θ)) * sphericalBesselJ2 ρ : ℝ) : ℂ) := by
  unfold fourierTransform2D galinPressure
  set k : R2 := WithLp.toLp 2 ![ρ * Real.cos θ / a, ρ * Real.sin θ / b]
  set Q : R2 := WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]
  have hane : a ≠ 0 := ne_of_gt ha
  have hbne : b ≠ 0 := ne_of_gt hb
  have hrew : ∀ x : R2,
      Complex.exp (-Complex.I * ((inner ℝ k x : ℝ) : ℂ)) *
          (((1 / (a * b)) * ((3 * c1) * galinMuPlus (WithLp.toLp 2 ![x 0 / a, x 1 / b]) +
            c2 * galinMuMinus (WithLp.toLp 2 ![x 0 / a, x 1 / b])) : ℝ) : ℂ) =
      (fun X : R2 =>
        Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ)) *
          (((1 / (a * b)) * ((3 * c1) * galinMuPlus X + c2 * galinMuMinus X) : ℝ) : ℂ))
        (WithLp.toLp 2 ![x 0 / a, x 1 / b]) := by
    intro x
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, dotProduct, star_trivial, k, Q, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hane, hbne]
  simp_rw [hrew]
  rw [integral_comp_diag_div_R2 ha hb (f := fun X : R2 =>
    Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ)) *
      (((1 / (a * b)) * ((3 * c1) * galinMuPlus X + c2 * galinMuMinus X) : ℝ) : ℂ))]
  have hcancel : ∀ X : R2,
      Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ)) *
          (((1 / (a * b)) * ((3 * c1) * galinMuPlus X + c2 * galinMuMinus X) : ℝ) : ℂ) =
      (((1 / (a * b) : ℝ) : ℂ)) *
        (((3 * c1 : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ)) * (galinMuPlus X : ℂ)) +
          ((c2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ)) * (galinMuMinus X : ℂ))) := by
    intro X; push_cast; ring
  simp_rw [hcancel]
  rw [integral_const_mul, Complex.real_smul, ← mul_assoc]
  have hab_inv : ((a * b : ℝ) : ℂ) * (((1 / (a * b) : ℝ) : ℂ)) = 1 := by
    push_cast; field_simp [hane, hbne]
  rw [hab_inv, one_mul]
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hint_disk_R2 : Integrable (fun X : R2 =>
      if X 0 ^ 2 + X 1 ^ 2 < 1 then (Real.sqrt (1 - (X 0 ^ 2 + X 1 ^ 2)))⁻¹ else 0) volume := by
    have hcomp := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr integrable_inv_sqrt_unitDisk
    exact hcomp.congr (Eventually.of_forall fun X => by simp [e])
  have hint_plus : Integrable (fun X : R2 =>
      Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ)) * (galinMuPlus X : ℂ)) volume := by
    refine (hint_disk_R2.const_mul (2 : ℝ)).mono' ?_ ?_
    · refine ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).measurable.mul
        (Complex.continuous_ofReal.measurable.comp ?_)).aestronglyMeasurable
      unfold galinMuPlus
      have hp0 : Measurable (fun X : R2 => X 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
      have hp1 : Measurable (fun X : R2 => X 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      exact Measurable.ite
        (measurableSet_lt ((hp0.pow_const 2).add (hp1.pow_const 2)) measurable_const)
        ((((hp0.pow_const 2).add (hp1.pow_const 2)).sub measurable_const).div
          (Real.continuous_sqrt.measurable.comp (measurable_const.sub ((hp0.pow_const 2).add (hp1.pow_const 2)))))
        measurable_const
    · filter_upwards with X
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ))‖ = 1 := by
        have h1 : -Complex.I * ((inner ℝ Q X : ℝ) : ℂ) = ((-(inner ℝ Q X) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs]
      unfold galinMuPlus
      by_cases hX : X 0 ^ 2 + X 1 ^ 2 < 1
      · rw [ite_eq_left hX, ite_eq_left hX, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
        have habs : |X 0 ^ 2 + X 1 ^ 2 - 2 / 3| ≤ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
        exact mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr (Real.sqrt_nonneg _))
      · simp [hX]
  have hint_minus : Integrable (fun X : R2 =>
      Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ)) * (galinMuMinus X : ℂ)) volume := by
    refine (hint_disk_R2.const_mul (2 : ℝ)).mono' ?_ ?_
    · refine ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).measurable.mul
        (Complex.continuous_ofReal.measurable.comp ?_)).aestronglyMeasurable
      unfold galinMuMinus
      have hp0 : Measurable (fun X : R2 => X 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
      have hp1 : Measurable (fun X : R2 => X 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      exact Measurable.ite
        (measurableSet_lt ((hp0.pow_const 2).add (hp1.pow_const 2)) measurable_const)
        (((hp0.pow_const 2).sub (hp1.pow_const 2)).div
          (Real.continuous_sqrt.measurable.comp (measurable_const.sub ((hp0.pow_const 2).add (hp1.pow_const 2)))))
        measurable_const
    · filter_upwards with X
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-Complex.I * ((inner ℝ Q X : ℝ) : ℂ))‖ = 1 := by
        have h1 : -Complex.I * ((inner ℝ Q X : ℝ) : ℂ) = ((-(inner ℝ Q X) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs]
      unfold galinMuMinus
      by_cases hX : X 0 ^ 2 + X 1 ^ 2 < 1
      · rw [ite_eq_left hX, ite_eq_left hX, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
        have habs : |X 0 ^ 2 - X 1 ^ 2| ≤ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
        exact mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr (Real.sqrt_nonneg _))
      · simp [hX]
  rw [integral_add (hint_plus.const_mul _) (hint_minus.const_mul _),
      integral_const_mul, integral_const_mul]
  change ((3 * c1 : ℝ) : ℂ) * fourierTransform2D galinMuPlus Q +
      ((c2 : ℝ) : ℂ) * fourierTransform2D galinMuMinus Q = _
  rw [fourierTransform2D_galinMuPlus hρ θ, fourierTransform2D_galinMuMinus hρ θ]
  push_cast; ring

/-- **Theorem 3b Step 4 — Exact 2D Fourier Elastic Energy of Galin's Elliptical Pressure Field:**
For any elastic modulus `E_star > 0`, semi-axis `a > 0`, aspect ratio `g ∈ (0, 1]` (`b = g * a`,
`m = 1 - g ^ 2`), and mode weights `c1, c2 : ℝ`, evaluating the 2D Fourier-space half-space
elastic strain energy of `galinPressure a (g * a) c1 c2` via Sonine's 2D Fourier transforms and
the Weber–Schafheitlin integral `∫_0^∞ j_2(ρ)^2 dρ = π / 10` yields:
$$\frac{1}{E^*}\int_{\mathbb{R}^2} \frac{d^2\mathbf{k}}{(2\pi)^2} \frac{|\widehat{p_0}(\mathbf{k})|^2}{\|\mathbf{k}\|}
  = \frac{\pi}{10 E^* a}\Big(M_0(m)\,c_1^2 + 2 M_1(m)\,c_1 c_2 + M_2(m)\,c_2^2\Big).$$ -/
theorem theorem_3b_galin_fourier_energy {E_star a g : ℝ}
    (hE : 0 < E_star) (ha : 0 < a) (hg0 : 0 < g) (hg1 : g ≤ 1) (c1 c2 : ℝ) :
    let b := g * a
    let m := 1 - g ^ 2
    (1 / E_star) * ∫ k : R2, (1 / (2 * Real.pi) ^ 2) *
        (‖fourierTransform2D (galinPressure a b c1 c2) k‖ ^ 2 / ‖k‖) =
      (Real.pi / (10 * E_star * a)) *
        (M0_closed m * c1 ^ 2 + 2 * M1_closed m * c1 * c2 + M2_closed m * c2 ^ 2) := by
  intro b m
  have hb : 0 < b := mul_pos hg0 ha
  have hm0 : 0 ≤ m := by dsimp only [m]; nlinarith
  have hm1 : m < 1 := by dsimp only [m]; nlinarith
  have hdiag : (∫ k : R2, (1 / (2 * Real.pi) ^ 2) *
        (‖fourierTransform2D (galinPressure a b c1 c2) k‖ ^ 2 / ‖k‖)) =
      (a * b)⁻¹ * ∫ Q : R2, (1 / (2 * Real.pi) ^ 2) *
        (‖fourierTransform2D (galinPressure a b c1 c2) (WithLp.toLp 2 ![Q 0 / a, Q 1 / b])‖ ^ 2 /
          ‖WithLp.toLp 2 ![Q 0 / a, Q 1 / b]‖) := by
    have hclean := integral_comp_diag_div_R2 (inv_pos.mpr ha) (inv_pos.mpr hb)
      (f := fun Q : R2 => (1 / (2 * Real.pi) ^ 2) *
        (‖fourierTransform2D (galinPressure a b c1 c2) (WithLp.toLp 2 ![Q 0 / a, Q 1 / b])‖ ^ 2 /
          ‖WithLp.toLp 2 ![Q 0 / a, Q 1 / b]‖))
    have hsimpl : ∀ k : R2,
        WithLp.toLp 2 ![WithLp.toLp 2 ![k 0 / a⁻¹, k 1 / b⁻¹] 0 / a,
          WithLp.toLp 2 ![k 0 / a⁻¹, k 1 / b⁻¹] 1 / b] = k := by
      intro k; ext i; fin_cases i <;> simp [div_inv_eq_mul, mul_div_cancel_right₀ _ (ne_of_gt ha),
        mul_div_cancel_right₀ _ (ne_of_gt hb)]
    simp_rw [hsimpl] at hclean
    rw [hclean, smul_eq_mul]
    congr 1
    field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [hdiag]
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let F : ℝ × ℝ → ℝ := fun p =>
    (1 / (2 * Real.pi) ^ 2) *
      (‖fourierTransform2D (galinPressure a b c1 c2) (WithLp.toLp 2 ![p.1 / a, p.2 / b])‖ ^ 2 /
        ‖WithLp.toLp 2 ![p.1 / a, p.2 / b]‖)
  have htoProd : (∫ Q : R2, (1 / (2 * Real.pi) ^ 2) *
      (‖fourierTransform2D (galinPressure a b c1 c2) (WithLp.toLp 2 ![Q 0 / a, Q 1 / b])‖ ^ 2 /
        ‖WithLp.toLp 2 ![Q 0 / a, Q 1 / b]‖)) = ∫ p : ℝ × ℝ, F p := by
    have hrew : ∀ Q : R2, (1 / (2 * Real.pi) ^ 2) *
        (‖fourierTransform2D (galinPressure a b c1 c2) (WithLp.toLp 2 ![Q 0 / a, Q 1 / b])‖ ^ 2 /
          ‖WithLp.toLp 2 ![Q 0 / a, Q 1 / b]‖) = F (e Q) := fun _ => rfl
    simp_rw [hrew]
    exact he_mp.integral_comp' (g := F)
  rw [htoProd, ← integral_comp_polarCoord_symm F, polarCoord_target, Measure.volume_eq_prod]
  have hpol_eq : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • F (polarCoord.symm p) =
        b * (sphericalBesselJ2 p.1 ^ 2 *
          ((c1 + c2 * Real.cos (2 * p.2)) ^ 2 / Real.sqrt (1 - m * Real.cos p.2 ^ 2))) := by
    intro p hp
    have hρ : 0 < p.1 := hp.1
    dsimp only [F]
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [fourierTransform2D_galinPressure ha hb c1 c2 hρ p.2]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm_k : ‖WithLp.toLp 2 ![p.1 * Real.cos p.2 / a, p.1 * Real.sin p.2 / b]‖ =
        (p.1 / b) * Real.sqrt (1 - m * Real.cos p.2 ^ 2) := by
      have hrad_pos : 0 < 1 - m * Real.cos p.2 ^ 2 := one_sub_m_cos_sq_pos hm0 hm1 p.2
      have hsq : ‖WithLp.toLp 2 ![p.1 * Real.cos p.2 / a, p.1 * Real.sin p.2 / b]‖ ^ 2 =
          ((p.1 / b) * Real.sqrt (1 - m * Real.cos p.2 ^ 2)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [b, m]
        field_simp [ne_of_gt ha, ne_of_gt hg0]
        ring_nf
        rw [Real.sin_sq]
        ring
      have hrhs_nn : 0 ≤ (p.1 / b) * Real.sqrt (1 - m * Real.cos p.2 ^ 2) := by positivity
      nlinarith [norm_nonneg (WithLp.toLp 2 ![p.1 * Real.cos p.2 / a, p.1 * Real.sin p.2 / b])]
    rw [hnorm_k]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hρ_ne : p.1 ≠ 0 := ne_of_gt hρ
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have hrad_ne : Real.sqrt (1 - m * Real.cos p.2 ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm0 hm1 p.2))
    field_simp [hpi_ne, hρ_ne, hb_ne, hrad_ne]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol_eq,
      integral_const_mul,
      setIntegral_prod_mul (f := fun ρ : ℝ => sphericalBesselJ2 ρ ^ 2)
        (g := fun θ : ℝ => (c1 + c2 * Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2))
        (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)]
  rw [integral_sphericalBesselJ2_sq]
  have hang : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (c1 + c2 * Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2)) =
      M0_closed m * c1 ^ 2 + 2 * M1_closed m * c1 * c2 + M2_closed m * c2 ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    let hθ : ℝ → ℝ := fun θ => (c1 + c2 * Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2)
    have hcont_h : Continuous hθ := by
      refine ((continuous_const.add (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).pow 2).div
        (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2)))) ?_
      intro θ; exact ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm0 hm1 θ))
    have hshift : (∫ θ in (-Real.pi)..Real.pi, hθ θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), hθ θ := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont_h.intervalIntegrable (-Real.pi) 0 (μ := volume))
        (hcont_h.intervalIntegrable 0 Real.pi (μ := volume))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont_h.intervalIntegrable 0 Real.pi (μ := volume))
        (hcont_h.intervalIntegrable Real.pi (2 * Real.pi) (μ := volume))).symm
      have hneg_eq : (∫ θ in (-Real.pi)..0, hθ θ) = ∫ θ in Real.pi..(2 * Real.pi), hθ θ := by
        have htr := intervalIntegral.integral_comp_add_right hθ (2 * Real.pi) (a := -Real.pi) (b := 0)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at htr
        rw [← htr]
        refine intervalIntegral.integral_congr (fun θ _ => ?_)
        dsimp only [hθ]
        have hcos1 : Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
          rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
              Real.cos_add_two_pi, Real.cos_add_two_pi]
        have hcos2 : Real.cos (θ + 2 * Real.pi) = Real.cos θ := Real.cos_add_two_pi θ
        rw [hcos1, hcos2]
      linarith
    change (∫ θ in (-Real.pi)..Real.pi, hθ θ) = _
    rw [hshift]
    dsimp only [hθ]
    have hsplit : ∀ θ : ℝ,
        (c1 + c2 * Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2) =
          (c1 ^ 2 * ((Real.cos (2 * θ)) ^ 0 / Real.sqrt (1 - m * Real.cos θ ^ 2)) +
            (2 * c1 * c2) * ((Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2))) +
          c2 ^ 2 * ((Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2)) := by
      intro θ; ring
    simp_rw [hsplit]
    have hcm : ∀ j : ℕ, Continuous (fun θ : ℝ => (Real.cos (2 * θ)) ^ j / Real.sqrt (1 - m * Real.cos θ ^ 2)) := by
      intro j
      refine ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow j).div
        (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2)))) ?_
      intro θ; exact ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm0 hm1 θ))
    have hc0 : Continuous (fun θ : ℝ => c1 ^ 2 * ((Real.cos (2 * θ)) ^ 0 / Real.sqrt (1 - m * Real.cos θ ^ 2))) :=
      (hcm 0).const_mul (c1 ^ 2)
    have hc1 : Continuous (fun θ : ℝ => (2 * c1 * c2) * ((Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2))) :=
      (hcm 1).const_mul (2 * c1 * c2)
    have hc2 : Continuous (fun θ : ℝ => c2 ^ 2 * ((Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2))) :=
      (hcm 2).const_mul (c2 ^ 2)
    have hc01 : Continuous (fun θ : ℝ =>
        c1 ^ 2 * ((Real.cos (2 * θ)) ^ 0 / Real.sqrt (1 - m * Real.cos θ ^ 2)) +
        (2 * c1 * c2) * ((Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2))) :=
      hc0.add hc1
    rw [intervalIntegral.integral_add (hc01.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hc1.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    change c1 ^ 2 * M_int 0 m + 2 * c1 * c2 * M_int 1 m + c2 ^ 2 * M_int 2 m = _
    have hM := theorem_3b_M_closed_form hm0 hm1
    rw [hM.1, hM.2.1, hM.2.2]
    ring
  rw [hang]
  have hane : a ≠ 0 := ne_of_gt ha
  have hbne : b ≠ 0 := ne_of_gt hb
  have hEne : E_star ≠ 0 := ne_of_gt hE
  field_simp [hane, hbne, hEne]

end AdhesionContactLaw
