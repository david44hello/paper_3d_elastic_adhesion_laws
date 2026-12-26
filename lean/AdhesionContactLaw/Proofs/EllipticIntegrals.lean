module

public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open MeasureTheory Set Filter Topology Real intervalIntegral

namespace AdhesionContactLaw

/-! ### Core Properties of Complete Elliptic Integrals `ellipticK` and `ellipticE` -/

/-- Elementary derivative of `Real.sqrt` at any `x > 0`, proved directly via `rpow_const`. -/
lemma hasDerivAt_real_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt ((2 * Real.sqrt x)⁻¹) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have h2 : HasDerivAt Real.sqrt ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x := by
    simpa only [← Real.sqrt_eq_rpow] using h1
  convert h2 using 1
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hneg : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hx),
        ← Real.sqrt_eq_rpow]
  rw [hneg]
  field_simp [ne_of_gt hsq_pos]

/-- For `m ∈ [0, 1)` and any `θ : ℝ`, `1 - m ≤ 1 - m * sin(θ)^2` and `0 < 1 - m * sin(θ)^2`. -/
lemma one_sub_m_sin_sq_pos {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (θ : ℝ) :
    0 < 1 - m * Real.sin θ ^ 2 := by
  have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  nlinarith

lemma one_sub_m_cos_sq_pos {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (θ : ℝ) :
    0 < 1 - m * Real.cos θ ^ 2 := by
  have hcos : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  nlinarith

/-- Exact values at `m = 0`: `ellipticK 0 = π / 2` and `ellipticE 0 = π / 2`. -/
theorem ellipticK_zero : ellipticK 0 = Real.pi / 2 := by
  unfold ellipticK
  simp [intervalIntegral.integral_const]

theorem ellipticE_zero : ellipticE 0 = Real.pi / 2 := by
  unfold ellipticE
  simp [intervalIntegral.integral_const]

/-- Strict positivity: `0 < ellipticK m` and `0 < ellipticE m` for all `m ∈ [0, 1)`. -/
theorem ellipticK_pos {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) : 0 < ellipticK m := by
  unfold ellipticK
  have hcont : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) := by
    refine Continuous.inv₀ (Continuous.sqrt ?_) (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm0 hm1 θ)))
    exact continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))
  exact intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 2)
    hcont.continuousOn
    (fun θ _ => le_of_lt (inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm0 hm1 θ))))
    ⟨0, Set.left_mem_Icc.mpr (by positivity), by simp⟩

theorem ellipticE_pos {m : ℝ} (_hm0 : 0 ≤ m) (_hm1 : m < 1) : 0 < ellipticE m := by
  unfold ellipticE
  have hcont : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  exact intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 2)
    hcont.continuousOn
    (fun θ _ => Real.sqrt_nonneg _)
    ⟨0, Set.left_mem_Icc.mpr (by positivity), by simp⟩

/-- Strict inequality `ellipticE m < ellipticK m` for every `m ∈ (0, 1)`. -/
theorem ellipticE_lt_ellipticK {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ellipticE m < ellipticK m := by
  unfold ellipticE ellipticK
  have hcont1 : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  have hcont2 : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
    hcont1.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
  have hdiff_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ - Real.sqrt (1 - m * Real.sin θ ^ 2)) := by
    apply intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 2)
      (hcont2.sub hcont1).continuousOn
    · intro θ _
      have hs : 0 < Real.sqrt (1 - m * Real.sin θ ^ 2) :=
        Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)
      have hle1 : 1 - m * Real.sin θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin θ)]
      have hsq_le : Real.sqrt (1 - m * Real.sin θ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hle1
      have h1 : 1 ≤ (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ := (one_le_inv₀ hs).mpr hsq_le
      dsimp only [Pi.sub_apply]
      linarith
    · refine ⟨Real.pi / 2, Set.right_mem_Icc.mpr (by positivity), ?_⟩
      dsimp only [Pi.sub_apply]
      simp only [Real.sin_pi_div_two, one_pow, mul_one]
      have hs : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr (by linarith)
      have hlt1 : Real.sqrt (1 - m) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      have h1 : 1 < (Real.sqrt (1 - m))⁻¹ := (one_lt_inv₀ hs).mpr hlt1
      linarith
  rw [intervalIntegral.integral_sub (hcont2.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _)] at hdiff_pos
  linarith

/-! ### Exact Legendre Derivative `dK/dm = (E(m) - (1 - m) K(m)) / (2 m (1 - m))` -/

/-- Exact elementary integral identity for `m ∈ (0, 1)`:
`∫_0^(π/2) (1 - m sin²θ)^(-3/2) dθ = E(m) / (1 - m)` (proved via FTC on `sin θ cos θ / √(1 - m sin²θ)`). -/
lemma integral_inv_pow32_eq {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3) =
      ellipticE m / (1 - m) := by
  -- Antiderivative F(θ) = m * sin θ * cos θ / √(1 - m sin²θ)
  let F : ℝ → ℝ := fun θ => m * Real.sin θ * Real.cos θ / Real.sqrt (1 - m * Real.sin θ ^ 2)
  let f : ℝ → ℝ := fun θ =>
    Real.sqrt (1 - m * Real.sin θ ^ 2) - (1 - m) * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (f θ) θ := by
    intro θ _
    set u := 1 - m * Real.sin θ ^ 2
    have hu : 0 < u := one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsu_ne : Real.sqrt u ≠ 0 := ne_of_gt hsu
    have hu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
    have hnum : HasDerivAt (fun t => m * Real.sin t * Real.cos t)
        (m * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
      have h1 : HasDerivAt (fun t => m * Real.sin t) (m * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul m
      convert h1.mul (Real.hasDerivAt_cos θ) using 1
      ring
    have hden_in : HasDerivAt (fun t => 1 - m * Real.sin t ^ 2)
        (-2 * m * Real.sin θ * Real.cos θ) θ := by
      have hs2 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        convert (Real.hasDerivAt_sin θ).pow 2 using 1; ring
      convert (hs2.const_mul m).const_sub (1 : ℝ) using 1
      ring
    have hden : HasDerivAt (fun t => Real.sqrt (1 - m * Real.sin t ^ 2))
        ((-2 * m * Real.sin θ * Real.cos θ) / (2 * Real.sqrt u)) θ := by
      have hsq : HasDerivAt (fun t => Real.sqrt (1 - m * Real.sin t ^ 2))
          ((2 * Real.sqrt u)⁻¹ * (-2 * m * Real.sin θ * Real.cos θ)) θ :=
        (hasDerivAt_real_sqrt hu).comp θ hden_in
      rwa [inv_mul_eq_div] at hsq
    have hq := hnum.div hden hsu_ne
    convert hq using 1
    dsimp only [f]
    have htrig : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
    set s := Real.sqrt u with hs_def
    have hs2 : s ^ 2 = u := hu_sq
    have hs4 : s ^ 4 = u ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
    change s - (1 - m) * s⁻¹ ^ 3 = _
    have hsne : s ≠ 0 := hsu_ne
    field_simp
    rw [hs4, hs2, htrig]
    dsimp only [u]
    ring
  have hcont_f : Continuous f := by
    have h1 : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
      Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
    have h2 : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3) :=
      (h1.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))).pow 3
    exact h1.sub (h2.const_mul (1 - m))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_f.intervalIntegrable _ _)
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F (Real.pi / 2) = 0 := by simp [F]
  rw [hFpi, hF0, sub_self] at hftc
  have h1c : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  have h2c : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3) :=
    (h1c.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))).pow 3
  have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ =
      ellipticE m - (1 - m) * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3 := by
    dsimp only [f, ellipticE]
    rw [intervalIntegral.integral_sub (h1c.intervalIntegrable _ _) ((h2c.const_mul (1 - m)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  have h1m_ne : 1 - m ≠ 0 := by linarith
  rw [eq_div_iff h1m_ne]
  linarith

/-- **Exact Legendre Derivative of `ellipticK` on `(0, 1)`:**
`HasDerivAt ellipticK ((ellipticE m - (1 - m) * ellipticK m) / (2 * m * (1 - m))) m`. -/
theorem hasDerivAt_ellipticK {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    HasDerivAt ellipticK ((ellipticE m - (1 - m) * ellipticK m) / (2 * m * (1 - m))) m := by
  set ε := min m (1 - m) / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hball_bounds : ∀ x ∈ Metric.ball m ε, 0 < x ∧ x < 1 := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h1 : |x - m| < m / 2 := lt_of_lt_of_le hx (by dsimp only [ε]; linarith [min_le_left m (1 - m)])
    have h2 : |x - m| < (1 - m) / 2 := lt_of_lt_of_le hx (by dsimp only [ε]; linarith [min_le_right m (1 - m)])
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hlow : ∀ x ∈ Metric.ball m ε, ∀ θ : ℝ, (1 - m) / 2 ≤ 1 - x * Real.sin θ ^ 2 := by
    intro x hx θ
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h2 : |x - m| < (1 - m) / 2 := lt_of_lt_of_le hx (by dsimp only [ε]; linarith [min_le_right m (1 - m)])
    have hx_lt : x < m + (1 - m) / 2 := by linarith [(abs_lt.mp h2).2]
    have hx_pos : 0 < x := (hball_bounds x hx).1
    have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith
  set B := (1 / 2 : ℝ) * (Real.sqrt ((1 - m) / 2))⁻¹ ^ 3
  have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (μ := (volume : Measure ℝ))
    (F := fun x θ => (Real.sqrt (1 - x * Real.sin θ ^ 2))⁻¹)
    (F' := fun x θ => (1 / 2) * Real.sin θ ^ 2 * (Real.sqrt (1 - x * Real.sin θ ^ 2))⁻¹ ^ 3)
    (s := Metric.ball m ε) (Metric.ball_mem_nhds m hε)
    (by
      filter_upwards [Metric.ball_mem_nhds m hε] with x hx
      have hxb := hball_bounds x hx
      have hc : Continuous (fun θ : ℝ => (Real.sqrt (1 - x * Real.sin θ ^ 2))⁻¹) :=
        (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
          (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hxb.1) hxb.2 θ)))
      exact hc.aestronglyMeasurable)
    (by
      have hc : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
        (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
          (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
      exact hc.intervalIntegrable _ _)
    (by
      have hc : Continuous (fun θ : ℝ => (1 / 2) * Real.sin θ ^ 2 * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3) :=
        (continuous_const.mul (Real.continuous_sin.pow 2)).mul
          (((Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
            (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))).pow 3)
      exact hc.aestronglyMeasurable)
    (Eventually.of_forall fun θ _ x hx => by
      have hxb := hball_bounds x hx
      have hu : 0 < 1 - x * Real.sin θ ^ 2 := one_sub_m_sin_sq_pos (le_of_lt hxb.1) hxb.2 θ
      have hlo : (1 - m) / 2 ≤ 1 - x * Real.sin θ ^ 2 := hlow x hx θ
      have hlo_pos : 0 < (1 - m) / 2 := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq_le : Real.sqrt ((1 - m) / 2) ≤ Real.sqrt (1 - x * Real.sin θ ^ 2) :=
        Real.sqrt_le_sqrt hlo
      have hinv_le : (Real.sqrt (1 - x * Real.sin θ ^ 2))⁻¹ ≤ (Real.sqrt ((1 - m) / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hlo_pos) hsq_le
      have hpow_le : (Real.sqrt (1 - x * Real.sin θ ^ 2))⁻¹ ^ 3 ≤ (Real.sqrt ((1 - m) / 2))⁻¹ ^ 3 :=
        pow_le_pow_left₀ (by positivity) hinv_le 3
      have hsin_le : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      calc
        (1 / 2) * Real.sin θ ^ 2 * (Real.sqrt (1 - x * Real.sin θ ^ 2))⁻¹ ^ 3
            ≤ (1 / 2) * 1 * (Real.sqrt ((1 - m) / 2))⁻¹ ^ 3 := by
              nlinarith [sq_nonneg (Real.sin θ), pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ((1 - m) / 2))) 3]
        _ = B := by dsimp only [B]; ring)
    (intervalIntegrable_const)
    (Eventually.of_forall fun θ _ x hx => by
      have hxb := hball_bounds x hx
      have hu : 0 < 1 - x * Real.sin θ ^ 2 := one_sub_m_sin_sq_pos (le_of_lt hxb.1) hxb.2 θ
      have hsu : 0 < Real.sqrt (1 - x * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hu
      have hin : HasDerivAt (fun t : ℝ => 1 - t * Real.sin θ ^ 2) (-Real.sin θ ^ 2) x := by
        simpa using ((hasDerivAt_id x).mul_const (Real.sin θ ^ 2)).const_sub (1 : ℝ)
      have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t * Real.sin θ ^ 2))
          ((2 * Real.sqrt (1 - x * Real.sin θ ^ 2))⁻¹ * (-Real.sin θ ^ 2)) x :=
        (hasDerivAt_real_sqrt hu).comp x hin
      have hinv := hsq.inv (ne_of_gt hsu)
      convert hinv using 1
      set s := Real.sqrt (1 - x * Real.sin θ ^ 2)
      have hsne : s ≠ 0 := ne_of_gt hsu
      field_simp)
  have hderiv_val :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), (1 / 2) * Real.sin θ ^ 2 * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3) =
      (ellipticE m - (1 - m) * ellipticK m) / (2 * m * (1 - m)) := by
    have hpt : ∀ θ : ℝ,
        (1 / 2) * Real.sin θ ^ 2 * (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3 =
        (1 / (2 * m)) * ((Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3 -
          (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) := by
      intro θ
      have hu : 0 < 1 - m * Real.sin θ ^ 2 := one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ
      set s := Real.sqrt (1 - m * Real.sin θ ^ 2)
      have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
      have hs2 : s ^ 2 = 1 - m * Real.sin θ ^ 2 := Real.sq_sqrt (le_of_lt hu)
      have hm_ne : m ≠ 0 := ne_of_gt hm0
      field_simp
      rw [hs2]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    have hc1 : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
      (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
        (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
    have hi3 : IntervalIntegrable (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ^ 3) volume 0 (Real.pi / 2) :=
      (hc1.pow 3).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) volume 0 (Real.pi / 2) :=
      hc1.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi3 hi1, integral_inv_pow32_eq hm0 hm1]
    change (1 / (2 * m)) * (ellipticE m / (1 - m) - ellipticK m) =
      (ellipticE m - (1 - m) * ellipticK m) / (2 * m * (1 - m))
    have h1m_ne : 1 - m ≠ 0 := by linarith
    have hm_ne : m ≠ 0 := ne_of_gt hm0
    field_simp
  have hres := hparam.2
  rw [hderiv_val] at hres
  exact hres

/-! ### Theorem 2c Step 4 — Exact Area-Preserving Ring-Kernel Derivative `d/dλ G_axi < 0` -/

/-- **Theorem 2c Step 4 (Unconditional Ring-Kernel Monotonicity under $T_\lambda(r) = \sqrt{r^2 + \lambda}$):**
For any two distinct positive radii $0 < r_{\min} < r_{\max}$ with $m = r_{\min}^2 / r_{\max}^2 \in (0, 1)$,
the area-preserving outward shift $T_\lambda(r) = \sqrt{r^2 + \lambda}$ strictly lowers the
axisymmetric Boussinesq ring kernel $G_{\mathrm{axi}}$ with exact derivative
$$\left.\frac{d}{d\lambda} G_{\mathrm{axi}}\!\left(\sqrt{r_{\min}^2 + \lambda}, \sqrt{r_{\max}^2 + \lambda}\right)\right|_{\lambda=0}
  = \frac{E(m) - K(m)}{\pi^2 r_{\max} r_{\min}^2} < 0.$$ -/
theorem theorem_2c_ring_kernel_deriv {r_min r_max : ℝ} (hmin : 0 < r_min) (hlt : r_min < r_max) :
    let m := r_min ^ 2 / r_max ^ 2
    HasDerivAt (fun lam : ℝ => G_axi (Real.sqrt (r_min ^ 2 + lam)) (Real.sqrt (r_max ^ 2 + lam)))
      ((ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2)) 0 ∧
    (ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2) < 0 := by
  intro m
  have hmax : 0 < r_max := lt_trans hmin hlt
  have hm0 : 0 < m := div_pos (sq_pos_of_pos hmin) (sq_pos_of_pos hmax)
  have hm1 : m < 1 := by
    dsimp only [m]
    rw [div_lt_one (sq_pos_of_pos hmax)]
    nlinarith
  have hneg : (ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2) < 0 := by
    apply div_neg_of_neg_of_pos
    · linarith [ellipticE_lt_ellipticK hm0 hm1]
    · positivity
  refine ⟨?_, hneg⟩
  -- Rewrite G_axi (√(r_min² + λ)) (√(r_max² + λ)) locally near λ = 0
  have hev : (fun lam : ℝ => G_axi (Real.sqrt (r_min ^ 2 + lam)) (Real.sqrt (r_max ^ 2 + lam))) =ᶠ[𝓝 (0 : ℝ)]
      (fun lam : ℝ => (2 / Real.pi ^ 2) * (Real.sqrt (r_max ^ 2 + lam))⁻¹ *
        ellipticK ((r_min ^ 2 + lam) / (r_max ^ 2 + lam))) := by
    filter_upwards [eventually_gt_nhds (show -(r_min ^ 2) < 0 by nlinarith)] with lam hlam
    unfold G_axi
    have h1 : 0 ≤ r_min ^ 2 + lam := by linarith
    have h2 : 0 ≤ r_max ^ 2 + lam := by nlinarith
    rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  have h1 : HasDerivAt (fun lam : ℝ => (Real.sqrt (r_max ^ 2 + lam))⁻¹)
      (-(1 / (2 * r_max ^ 3))) 0 := by
    have hin : HasDerivAt (fun lam : ℝ => r_max ^ 2 + lam) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (r_max ^ 2)
    have hsq : HasDerivAt (fun lam : ℝ => Real.sqrt (r_max ^ 2 + lam))
        ((2 * Real.sqrt (r_max ^ 2 + 0))⁻¹ * 1) 0 :=
      (hasDerivAt_real_sqrt (by positivity : 0 < r_max ^ 2 + 0)).comp 0 hin
    have hval0 : Real.sqrt (r_max ^ 2 + 0) = r_max := by rw [add_zero, Real.sqrt_sq (le_of_lt hmax)]
    rw [hval0, mul_one] at hsq
    have hinv := hsq.inv (by rw [hval0]; exact ne_of_gt hmax)
    convert hinv using 1
    rw [hval0]
    have hmax_ne : r_max ≠ 0 := ne_of_gt hmax
    field_simp
  have hm_deriv : HasDerivAt (fun lam : ℝ => (r_min ^ 2 + lam) / (r_max ^ 2 + lam))
      ((1 - m) / r_max ^ 2) 0 := by
    have ha : HasDerivAt (fun lam : ℝ => r_min ^ 2 + lam) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (r_min ^ 2)
    have hb : HasDerivAt (fun lam : ℝ => r_max ^ 2 + lam) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (r_max ^ 2)
    have hq := ha.div hb (by positivity : r_max ^ 2 + 0 ≠ 0)
    convert hq using 1
    dsimp only [m]
    have hmax_ne : r_max ≠ 0 := ne_of_gt hmax
    field_simp
    ring
  have hK_comp : HasDerivAt (fun lam : ℝ => ellipticK ((r_min ^ 2 + lam) / (r_max ^ 2 + lam)))
      (((ellipticE m - (1 - m) * ellipticK m) / (2 * m * (1 - m))) * ((1 - m) / r_max ^ 2)) 0 := by
    have hK := hasDerivAt_ellipticK hm0 hm1
    have hval0 : (r_min ^ 2 + (0 : ℝ)) / (r_max ^ 2 + (0 : ℝ)) = m := by simp [m]
    have hK' : HasDerivAt ellipticK
        ((ellipticE m - (1 - m) * ellipticK m) / (2 * m * (1 - m)))
        ((r_min ^ 2 + (0 : ℝ)) / (r_max ^ 2 + (0 : ℝ))) := by
      rwa [hval0]
    exact hK'.comp (0 : ℝ) hm_deriv
  have hprod := (h1.const_mul (2 / Real.pi ^ 2)).mul hK_comp
  have hfinal : HasDerivAt
      (fun lam : ℝ => (2 / Real.pi ^ 2) * (Real.sqrt (r_max ^ 2 + lam))⁻¹ *
        ellipticK ((r_min ^ 2 + lam) / (r_max ^ 2 + lam)))
      ((ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2)) 0 := by
    convert hprod using 1
    simp only [add_zero, Real.sqrt_sq (le_of_lt hmax)]
    change (ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2) =
      2 / Real.pi ^ 2 * -(1 / (2 * r_max ^ 3)) * ellipticK m +
        2 / Real.pi ^ 2 * r_max⁻¹ *
          ((ellipticE m - (1 - m) * ellipticK m) / (2 * m * (1 - m)) * ((1 - m) / r_max ^ 2))
    have h1m_ne : 1 - m ≠ 0 := by linarith
    have hm_ne : m ≠ 0 := ne_of_gt hm0
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hmax_ne : r_max ≠ 0 := ne_of_gt hmax
    have hmin_ne : r_min ≠ 0 := ne_of_gt hmin
    have hm_eq : m * r_max ^ 2 = r_min ^ 2 := by
      dsimp only [m]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hmax_ne)
    field_simp [h1m_ne, hm_ne, hpi_ne, hmax_ne, hmin_ne]
    rw [← hm_eq]
    ring
  exact hfinal.congr_of_eventuallyEq hev

/-! ### Exact Elliptical Integral Matrix Entries `M_0, M_1, M_2` and Positivity (Theorem 3b) -/

/-- `M_int 0 0 = 2 * π`, `M_int 1 0 = 0`, `M_int 2 0 = π` (smooth circular limit `M(0) = diag(2π, π)`). -/
theorem M_int_at_zero :
    M_int 0 0 = 2 * Real.pi ∧ M_int 1 0 = 0 ∧ M_int 2 0 = Real.pi := by
  unfold M_int
  refine ⟨?_, ?_, ?_⟩
  · simp [intervalIntegral.integral_const]
  · simp only [zero_mul, sub_zero, Real.sqrt_one, div_one, pow_one]
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 2) (Real.cos (2 * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
      convert (h1.sin).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show (2 : ℝ) * (2 * Real.pi) = (4 : ℕ) * Real.pi by norm_num; ring, Real.sin_nat_mul_pi]
    simp [h4pi]
  · simp only [zero_mul, sub_zero, Real.sqrt_one, div_one]
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => t / 2 + Real.sin (4 * t) / 8) (Real.cos (2 * θ) ^ 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by simpa using (hasDerivAt_id θ).div_const 2
      have h4 : HasDerivAt (fun t : ℝ => 4 * t) 4 θ := by simpa using (hasDerivAt_id θ).const_mul 4
      have h2 := (h4.sin).div_const 8
      convert h1.add h2 using 1
      have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
        rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _)]
    have h8pi : Real.sin (4 * (2 * Real.pi)) = 0 := by
      rw [show (4 : ℝ) * (2 * Real.pi) = (8 : ℕ) * Real.pi by norm_num; ring, Real.sin_nat_mul_pi]
    simp [h8pi]

/-- Four-fold symmetry of even `π`-periodic integrands on `[0, 2π]`:
`∫_0^(2π) f(cos²θ) dθ = 4 * ∫_0^(π/2) f(sin²θ) dθ`. -/
lemma integral_zero_two_pi_cos_sq (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f (Real.cos θ ^ 2)) =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), f (Real.sin θ ^ 2) := by
  have hc : Continuous (fun θ : ℝ => f (Real.cos θ ^ 2)) := hf.comp (Real.continuous_cos.pow 2)
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (Real.cos θ ^ 2)) =
      (∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ ^ 2)) +
      (∫ θ in Real.pi..(2 * Real.pi), f (Real.cos θ ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hper : (∫ θ in Real.pi..(2 * Real.pi), f (Real.cos θ ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ ^ 2) := by
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun θ : ℝ => f (Real.cos θ ^ 2)) (a := (0 : ℝ)) (b := Real.pi) Real.pi
    have heq : ∀ θ : ℝ, Real.cos (θ + Real.pi) ^ 2 = Real.cos θ ^ 2 := by
      intro θ; rw [Real.cos_add_pi, neg_sq]
    simp_rw [heq] at hshift
    simpa [two_mul] using hshift.symm
  have h2 : (∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ ^ 2)) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f (Real.cos θ ^ 2)) +
      (∫ θ in (Real.pi / 2)..Real.pi, f (Real.cos θ ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hsym : (∫ θ in (Real.pi / 2)..Real.pi, f (Real.cos θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), f (Real.sin θ ^ 2) := by
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun θ : ℝ => f (Real.cos θ ^ 2)) (a := (0 : ℝ)) (b := Real.pi / 2) (Real.pi / 2)
    have heq : ∀ θ : ℝ, Real.cos (θ + Real.pi / 2) ^ 2 = Real.sin θ ^ 2 := by
      intro θ; rw [Real.cos_add_pi_div_two, neg_sq]
    simp_rw [heq] at hshift
    simpa [add_halves] using hshift.symm
  have hcs : (∫ θ in (0 : ℝ)..(Real.pi / 2), f (Real.cos θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), f (Real.sin θ ^ 2) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun θ : ℝ => f (Real.cos θ ^ 2)) (a := (0 : ℝ)) (b := Real.pi / 2) (Real.pi / 2)
    have heq : ∀ θ : ℝ, Real.cos (Real.pi / 2 - θ) ^ 2 = Real.sin θ ^ 2 := by
      intro θ; rw [Real.cos_pi_div_two_sub]
    simp_rw [heq] at hsub
    simpa using hsub.symm
  linarith

/-- Exact elementary reduction for `∫_0^(π/2) sin⁴θ / √(1 - m sin²θ) dθ` (Theorem 3b Step 4):
for `m ∈ (0, 1)`,
`∫_0^(π/2) sin⁴θ / √(1 - m sin²θ) dθ = ((2 + m) K(m) - 2 (1 + m) E(m)) / (3 m^2)`. -/
lemma integral_sin_pow4_elliptic {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2)) =
      ((2 + m) * ellipticK m - 2 * (1 + m) * ellipticE m) / (3 * m ^ 2) := by
  -- Antiderivative F(θ) = sin θ * cos θ * √(1 - m sin²θ)
  let F : ℝ → ℝ := fun θ => Real.sin θ * Real.cos θ * Real.sqrt (1 - m * Real.sin θ ^ 2)
  let f : ℝ → ℝ := fun θ =>
    (1 - 2 * Real.sin θ ^ 2 + m * Real.sin θ ^ 2 * (3 * Real.sin θ ^ 2 - 2)) /
      Real.sqrt (1 - m * Real.sin θ ^ 2)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (f θ) θ := by
    intro θ _
    set u := 1 - m * Real.sin θ ^ 2
    have hu : 0 < u := one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ
    have hsu_ne : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
    have hu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
    have h1 : HasDerivAt (fun t => Real.sin t * Real.cos t) (Real.cos θ ^ 2 - Real.sin θ ^ 2) θ := by
      convert (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ) using 1; ring
    have hin : HasDerivAt (fun t => 1 - m * Real.sin t ^ 2) (-2 * m * Real.sin θ * Real.cos θ) θ := by
      have hs2 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        convert (Real.hasDerivAt_sin θ).pow 2 using 1; ring
      convert (hs2.const_mul m).const_sub (1 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun t => Real.sqrt (1 - m * Real.sin t ^ 2))
        ((-2 * m * Real.sin θ * Real.cos θ) / (2 * Real.sqrt u)) θ := by
      have hsq : HasDerivAt (fun t => Real.sqrt (1 - m * Real.sin t ^ 2))
          ((2 * Real.sqrt u)⁻¹ * (-2 * m * Real.sin θ * Real.cos θ)) θ :=
        (hasDerivAt_real_sqrt hu).comp θ hin
      rwa [inv_mul_eq_div] at hsq
    convert h1.mul h2 using 1
    dsimp only [f]
    have htrig : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
    set s := Real.sqrt u
    have hs2 : s ^ 2 = u := hu_sq
    have hsne : s ≠ 0 := hsu_ne
    change (1 - 2 * Real.sin θ ^ 2 + m * Real.sin θ ^ 2 * (3 * Real.sin θ ^ 2 - 2)) / s =
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) * s + Real.sin θ * Real.cos θ * (-2 * m * Real.sin θ * Real.cos θ / (2 * s))
    field_simp
    rw [hs2, htrig]
    dsimp only [u]
    ring
  have hcont_f : Continuous f := by
    have hnum : Continuous (fun θ : ℝ =>
        1 - 2 * Real.sin θ ^ 2 + m * Real.sin θ ^ 2 * (3 * Real.sin θ ^ 2 - 2)) := by
      continuity
    have hden : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
      Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
    exact hnum.div hden (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_f.intervalIntegrable _ _)
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F (Real.pi / 2) = 0 := by simp [F]
  rw [hFpi, hF0, sub_self] at hftc
  -- Compute ∫ sin²θ / √(1 - m sin²θ) = (K - E) / m
  have hsin2 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) =
      (ellipticK m - ellipticE m) / m := by
    have hpt : ∀ θ : ℝ, Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2) =
        m⁻¹ * ((Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ - Real.sqrt (1 - m * Real.sin θ ^ 2)) := by
      intro θ
      have hu := one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ
      set s := Real.sqrt (1 - m * Real.sin θ ^ 2)
      have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
      have hs2 : s ^ 2 = 1 - m * Real.sin θ ^ 2 := Real.sq_sqrt (le_of_lt hu)
      have hm_ne : m ≠ 0 := ne_of_gt hm0
      field_simp
      rw [hs2]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    have h1c : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
      Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
    have h2c : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
      h1c.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
    rw [intervalIntegral.integral_sub (h2c.intervalIntegrable _ _) (h1c.intervalIntegrable _ _)]
    change m⁻¹ * (ellipticK m - ellipticE m) = (ellipticK m - ellipticE m) / m
    rw [div_eq_inv_mul]
  -- Split f(θ) = 1/√u - (2 + 2m) sin²θ / √u + 3 m sin⁴θ / √u
  have hf_split : ∀ θ : ℝ, f θ =
      (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ -
      (2 + 2 * m) * (Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) +
      (3 * m) * (Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2)) := by
    intro θ
    have hu := one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ
    have hsu_ne : Real.sqrt (1 - m * Real.sin θ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
    dsimp only [f]
    field_simp [hsu_ne]
    ring
  have hden_c : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  have hinv_c : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
    hden_c.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
  have hs2_c : Continuous (fun θ : ℝ => Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
    (Real.continuous_sin.pow 2).div hden_c
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
  have hs4_c : Continuous (fun θ : ℝ => Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
    (Real.continuous_sin.pow 4).div hden_c
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
  have hi_sub : IntervalIntegrable
      (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ -
        (2 + 2 * m) * (Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2))) volume 0 (Real.pi / 2) :=
    (hinv_c.sub (hs2_c.const_mul (2 + 2 * m))).intervalIntegrable _ _
  have hi_s4 : IntervalIntegrable
      (fun θ : ℝ => (3 * m) * (Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2))) volume 0 (Real.pi / 2) :=
    (hs4_c.const_mul (3 * m)).intervalIntegrable _ _
  have hi_s2 : IntervalIntegrable
      (fun θ : ℝ => (2 + 2 * m) * (Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2))) volume 0 (Real.pi / 2) :=
    (hs2_c.const_mul (2 + 2 * m)).intervalIntegrable _ _
  simp_rw [hf_split] at hftc
  rw [intervalIntegral.integral_add hi_sub hi_s4,
      intervalIntegral.integral_sub (hinv_c.intervalIntegrable _ _) hi_s2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin2] at hftc
  change ellipticK m - (2 + 2 * m) * ((ellipticK m - ellipticE m) / m) +
      3 * m * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2) = 0 at hftc
  have hm_ne : m ≠ 0 := ne_of_gt hm0
  rw [eq_div_iff (show 3 * m ^ 2 ≠ 0 by positivity)]
  have hmul := congrArg (fun z => m * z) hftc
  have hdiv : m * ((2 + 2 * m) * ((ellipticK m - ellipticE m) / m)) =
      (2 + 2 * m) * (ellipticK m - ellipticE m) := by
    field_simp [hm_ne]
  linear_combination hmul + hdiv

/-- **Exact Elliptical Matrix Reduction (Theorem 3b, eq. (3.7)):**
For every `m ∈ [0, 1)`, the angular integrals `M_int 0 m`, `M_int 1 m`, `M_int 2 m`
equal their closed-form complete-elliptic-integral formulas `M0_closed m`, `M1_closed m`, `M2_closed m`. -/
theorem theorem_3b_M_closed_form {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    M_int 0 m = M0_closed m ∧ M_int 1 m = M1_closed m ∧ M_int 2 m = M2_closed m := by
  rcases eq_or_lt_of_le hm0 with rfl | hm_pos
  · have h0 := M_int_at_zero
    refine ⟨?_, ?_, ?_⟩
    · rw [h0.1]; unfold M0_closed; rw [ellipticK_zero]; ring
    · rw [h0.2.1]; unfold M1_closed; simp
    · rw [h0.2.2]; unfold M2_closed; simp
  · have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    have hden_c : Continuous (fun t : ℝ => Real.sqrt (1 - m * t)) :=
      Continuous.sqrt (continuous_const.sub (continuous_const.mul continuous_id))
    -- Use 4-fold symmetry on a continuous wrapper on [0, 1] (clamped safely via min t 1 for continuity on ℝ)
    let g0 : ℝ → ℝ := fun t => (Real.sqrt (1 - m * min t 1))⁻¹
    let g1 : ℝ → ℝ := fun t => (2 * t - 1) / Real.sqrt (1 - m * min t 1)
    let g2 : ℝ → ℝ := fun t => (2 * t - 1) ^ 2 / Real.sqrt (1 - m * min t 1)
    have hg_pos : ∀ t : ℝ, 0 < 1 - m * min t 1 := fun t => by
      have : min t 1 ≤ 1 := min_le_right t 1
      nlinarith
    have hg0_c : Continuous g0 :=
      (Continuous.sqrt (continuous_const.sub (continuous_const.mul (continuous_id.min continuous_const)))).inv₀
        (fun t => ne_of_gt (Real.sqrt_pos.mpr (hg_pos t)))
    have hg1_c : Continuous g1 :=
      ((continuous_const.mul continuous_id).sub continuous_const).div
        (Continuous.sqrt (continuous_const.sub (continuous_const.mul (continuous_id.min continuous_const))))
        (fun t => ne_of_gt (Real.sqrt_pos.mpr (hg_pos t)))
    have hg2_c : Continuous g2 :=
      (((continuous_const.mul continuous_id).sub continuous_const).pow 2).div
        (Continuous.sqrt (continuous_const.sub (continuous_const.mul (continuous_id.min continuous_const))))
        (fun t => ne_of_gt (Real.sqrt_pos.mpr (hg_pos t)))
    have hmin_cos : ∀ θ : ℝ, min (Real.cos θ ^ 2) 1 = Real.cos θ ^ 2 :=
      fun θ => min_eq_left (Real.cos_sq_le_one θ)
    have hmin_sin : ∀ θ : ℝ, min (Real.sin θ ^ 2) 1 = Real.sin θ ^ 2 :=
      fun θ => min_eq_left (Real.sin_sq_le_one θ)
    have hsin2 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) =
        (ellipticK m - ellipticE m) / m := by
      have hpt : ∀ θ : ℝ, Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2) =
          m⁻¹ * ((Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ - Real.sqrt (1 - m * Real.sin θ ^ 2)) := by
        intro θ
        have hu := one_sub_m_sin_sq_pos (le_of_lt hm_pos) hm1 θ
        set s := Real.sqrt (1 - m * Real.sin θ ^ 2)
        have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
        have hs2 : s ^ 2 = 1 - m * Real.sin θ ^ 2 := Real.sq_sqrt (le_of_lt hu)
        field_simp; rw [hs2]; ring
      simp_rw [hpt]; rw [intervalIntegral.integral_const_mul]
      have h1c : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
        Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
      have h2c : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
        h1c.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm_pos) hm1 θ)))
      rw [intervalIntegral.integral_sub (h2c.intervalIntegrable _ _) (h1c.intervalIntegrable _ _)]
      change m⁻¹ * (ellipticK m - ellipticE m) = (ellipticK m - ellipticE m) / m
      rw [div_eq_inv_mul]
    have hsin4 := integral_sin_pow4_elliptic hm_pos hm1
    have hden_s : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
      Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
    have hinv_s : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
      hden_s.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm_pos) hm1 θ)))
    have hs2_c : Continuous (fun θ : ℝ => Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
      (Real.continuous_sin.pow 2).div hden_s
        (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm_pos) hm1 θ)))
    have hs4_c : Continuous (fun θ : ℝ => Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
      (Real.continuous_sin.pow 4).div hden_s
        (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm_pos) hm1 θ)))
    refine ⟨?_, ?_, ?_⟩
    · -- M0
      unfold M_int M0_closed ellipticK
      have hrew : (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * θ)) ^ 0 / Real.sqrt (1 - m * Real.cos θ ^ 2)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g0 (Real.cos θ ^ 2) := by
        congr 1; ext θ; simp [g0, hmin_cos]
      rw [hrew, integral_zero_two_pi_cos_sq g0 hg0_c]
      congr 1; congr 1; ext θ; simp [g0, hmin_sin]
    · -- M1
      unfold M_int M1_closed
      rw [ite_eq_right_iff.mpr (fun h => absurd h hm_ne)]
      have hrew : (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g1 (Real.cos θ ^ 2) := by
        congr 1; ext θ; simp only [pow_one, g1, hmin_cos, Real.cos_two_mul]
      rw [hrew, integral_zero_two_pi_cos_sq g1 hg1_c]
      have hsplit : (∫ θ in (0 : ℝ)..(Real.pi / 2), g1 (Real.sin θ ^ 2)) =
          2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) -
            ellipticK m := by
        have hpt : ∀ θ : ℝ, g1 (Real.sin θ ^ 2) =
            2 * (Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) -
              (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ := by
          intro θ; dsimp only [g1]; rw [hmin_sin]; ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub ((hs2_c.const_mul 2).intervalIntegrable _ _)
            (hinv_s.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
        rfl
      rw [hsplit, hsin2]
      field_simp [hm_ne]
      ring
    · -- M2
      unfold M_int M2_closed
      rw [ite_eq_right_iff.mpr (fun h => absurd h hm_ne)]
      have hrew : (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g2 (Real.cos θ ^ 2) := by
        congr 1; ext θ; simp only [g2, hmin_cos, Real.cos_two_mul]
      rw [hrew, integral_zero_two_pi_cos_sq g2 hg2_c]
      have hsplit : (∫ θ in (0 : ℝ)..(Real.pi / 2), g2 (Real.sin θ ^ 2)) =
          4 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2)) -
          4 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) +
          ellipticK m := by
        have hpt : ∀ θ : ℝ, g2 (Real.sin θ ^ 2) =
            4 * (Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2)) -
            4 * (Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2)) +
            (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ := by
          intro θ; dsimp only [g2]; rw [hmin_sin]; ring
        have hi_4s4 : IntervalIntegrable
            (fun θ : ℝ => 4 * (Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2))) volume 0 (Real.pi / 2) :=
          (hs4_c.const_mul 4).intervalIntegrable _ _
        have hi_4s2 : IntervalIntegrable
            (fun θ : ℝ => 4 * (Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2))) volume 0 (Real.pi / 2) :=
          (hs2_c.const_mul 4).intervalIntegrable _ _
        have hi_diff : IntervalIntegrable
            (fun θ : ℝ => 4 * (Real.sin θ ^ 4 / Real.sqrt (1 - m * Real.sin θ ^ 2)) -
              4 * (Real.sin θ ^ 2 / Real.sqrt (1 - m * Real.sin θ ^ 2))) volume 0 (Real.pi / 2) :=
          ((hs4_c.const_mul 4).sub (hs2_c.const_mul 4)).intervalIntegrable _ _
        simp_rw [hpt]
        rw [intervalIntegral.integral_add hi_diff (hinv_s.intervalIntegrable _ _),
            intervalIntegral.integral_sub hi_4s4 hi_4s2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rfl
      rw [hsplit, hsin4, hsin2]
      field_simp [hm_ne]
      ring

/-- Strict positivity `0 < M1_closed m` for every `m ∈ (0, 1)` (Theorem 3b Step 7):
proved by pairing `θ ∈ (0, π/4)` with `π/2 - θ` in the integral `M_int 1 m`. -/
theorem M1_closed_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 0 < M1_closed m := by
  rw [← (theorem_3b_M_closed_form (le_of_lt hm0) hm1).2.1]
  unfold M_int
  -- Express M_int 1 m = 4 * ∫_0^(π/2) cos(2θ) / √(1 - m cos²θ) dθ
  -- = 4 * ∫_0^(π/4) cos(2θ) * ((1 - m cos²θ)^(-1/2) - (1 - m sin²θ)^(-1/2)) dθ > 0!
  let h : ℝ → ℝ := fun θ => Real.cos (2 * θ) / Real.sqrt (1 - m * Real.cos θ ^ 2)
  have hh_c : Continuous h :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div
      (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))))
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos (le_of_lt hm0) hm1 θ)))
  have h4fold : (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2)) =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
    simp only [pow_one]
    have hsplit1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ) =
        (∫ θ in (0 : ℝ)..Real.pi, h θ) + (∫ θ in Real.pi..(2 * Real.pi), h θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hh_c.intervalIntegrable _ _) (hh_c.intervalIntegrable _ _)).symm
    have hper : (∫ θ in Real.pi..(2 * Real.pi), h θ) = ∫ θ in (0 : ℝ)..Real.pi, h θ := by
      have hs := intervalIntegral.integral_comp_add_right (f := h) (a := (0 : ℝ)) (b := Real.pi) Real.pi
      have heq : ∀ θ : ℝ, h (θ + Real.pi) = h θ := by
        intro θ; dsimp only [h]
        rw [show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi,
            Real.cos_add_pi, neg_sq]
      simp_rw [heq] at hs; simpa [two_mul] using hs.symm
    have hsplit2 : (∫ θ in (0 : ℝ)..Real.pi, h θ) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), h θ) + (∫ θ in (Real.pi / 2)..Real.pi, h θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hh_c.intervalIntegrable _ _) (hh_c.intervalIntegrable _ _)).symm
    have href : (∫ θ in (Real.pi / 2)..Real.pi, h θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
      have hs := intervalIntegral.integral_comp_sub_left (f := h) (a := (0 : ℝ)) (b := Real.pi / 2) Real.pi
      have heq : ∀ θ : ℝ, h (Real.pi - θ) = h θ := by
        intro θ; dsimp only [h]
        rw [show 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ by ring, Real.cos_two_pi_sub,
            Real.cos_pi_sub, neg_sq]
      simp_rw [heq] at hs
      have hpi2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      simpa [hpi2] using hs.symm
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = _
    linarith
  rw [h4fold]
  apply mul_pos (by norm_num)
  have hsplit3 : (∫ θ in (0 : ℝ)..(Real.pi / 2), h θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 4), h θ) + (∫ θ in (Real.pi / 4)..(Real.pi / 2), h θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hh_c.intervalIntegrable _ _) (hh_c.intervalIntegrable _ _)).symm
  rw [hsplit3]
  -- Change variables θ ↦ π/2 - θ on [π/4, π/2]
  have hsecond : (∫ θ in (Real.pi / 4)..(Real.pi / 2), h θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 4), (-Real.cos (2 * θ) / Real.sqrt (1 - m * Real.sin θ ^ 2)) := by
    have hs := intervalIntegral.integral_comp_sub_left (f := h) (a := (0 : ℝ)) (b := Real.pi / 4) (Real.pi / 2)
    have heq : ∀ θ : ℝ, h (Real.pi / 2 - θ) = -Real.cos (2 * θ) / Real.sqrt (1 - m * Real.sin θ ^ 2) := by
      intro θ; dsimp only [h]
      rw [show 2 * (Real.pi / 2 - θ) = Real.pi - 2 * θ by ring, Real.cos_pi_sub, Real.cos_pi_div_two_sub]
    simp_rw [heq] at hs
    have hpi4 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simpa [hpi4] using hs.symm
  rw [hsecond]
  have hneg_c : Continuous (fun θ : ℝ => -Real.cos (2 * θ) / Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.div
      (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))))
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hm0) hm1 θ)))
  rw [← intervalIntegral.integral_add (hh_c.intervalIntegrable _ _) (hneg_c.intervalIntegrable _ _)]
  apply intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 4) (hh_c.add hneg_c).continuousOn
  · intro θ hθ
    have hc2_nn : 0 ≤ Real.cos (2 * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hcs_ge : Real.sin θ ^ 2 ≤ Real.cos θ ^ 2 := by
      have : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
      linarith
    have hrad_le : 1 - m * Real.cos θ ^ 2 ≤ 1 - m * Real.sin θ ^ 2 := by nlinarith
    have hsq_le : Real.sqrt (1 - m * Real.cos θ ^ 2) ≤ Real.sqrt (1 - m * Real.sin θ ^ 2) :=
      Real.sqrt_le_sqrt hrad_le
    have hinv_ge : (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹ ≤ (Real.sqrt (1 - m * Real.cos θ ^ 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos (le_of_lt hm0) hm1 θ)) hsq_le
    change 0 ≤ h θ + (-Real.cos (2 * θ) / Real.sqrt (1 - m * Real.sin θ ^ 2))
    dsimp only [h]
    have hrew : Real.cos (2 * θ) / Real.sqrt (1 - m * Real.cos θ ^ 2) +
        -Real.cos (2 * θ) / Real.sqrt (1 - m * Real.sin θ ^ 2) =
        Real.cos (2 * θ) * ((Real.sqrt (1 - m * Real.cos θ ^ 2))⁻¹ -
          (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) := by ring
    rw [hrew]
    exact mul_nonneg hc2_nn (sub_nonneg.mpr hinv_ge)
  · refine ⟨0, Set.left_mem_Icc.mpr (by positivity), ?_⟩
    change 0 < h 0 + (-Real.cos (2 * 0) / Real.sqrt (1 - m * Real.sin 0 ^ 2))
    dsimp only [h]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
      mul_one, sub_zero, Real.sqrt_one, div_one]
    have hlt1 : Real.sqrt (1 - m) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have h1 : 1 < (Real.sqrt (1 - m))⁻¹ := (one_lt_inv₀ (Real.sqrt_pos.mpr (by linarith))).mpr hlt1
    rw [one_div]
    linarith

/-- Strict positive-definiteness of the $2\times 2$ elliptical matrix $\mathbf{M}(m)$:
`0 < M0_closed m * M2_closed m - M1_closed m ^ 2` for every `m ∈ [0, 1)`. -/
theorem M_det_pos {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    0 < M0_closed m * M2_closed m - M1_closed m ^ 2 := by
  have hM := theorem_3b_M_closed_form hm0 hm1
  rw [← hM.1, ← hM.2.1, ← hM.2.2]
  have hM0_pos : 0 < M_int 0 m := by rw [hM.1]; unfold M0_closed; linarith [ellipticK_pos hm0 hm1]
  set t := -(M_int 1 m / M_int 0 m)
  have hquad_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (t + Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2) := by
    have hcont : Continuous (fun θ : ℝ => (t + Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2)) :=
      ((continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow 2).div
        (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))))
        (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm0 hm1 θ)))
    -- Pick either θ = 0 (where cos(2θ) = 1) or θ = π/2 (where cos(2θ) = -1): t + 1 and t - 1 cannot both be 0!
    apply intervalIntegral.integral_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hcont.continuousOn
      (fun θ _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    by_cases ht : t + 1 = 0
    · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      have hc : Real.cos (2 * (Real.pi / 2)) = -1 := by
        rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
      rw [hc]
      apply div_pos (sq_pos_of_ne_zero (by linarith)) (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm0 hm1 _))
    · refine ⟨0, Set.left_mem_Icc.mpr (by positivity), ?_⟩
      simp only [mul_zero, Real.cos_zero]
      exact div_pos (sq_pos_of_ne_zero ht) (Real.sqrt_pos.mpr (by nlinarith))
  -- Expand the integral as t^2 M_0 + 2 t M_1 + M_2 = (M_0 M_2 - M_1^2) / M_0
  have hden_c : Continuous (fun θ : ℝ => Real.sqrt (1 - m * Real.cos θ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2)))
  have hne : ∀ θ : ℝ, Real.sqrt (1 - m * Real.cos θ ^ 2) ≠ 0 :=
    fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm0 hm1 θ))
  have hc0 : Continuous (fun θ : ℝ => (Real.cos (2 * θ)) ^ 0 / Real.sqrt (1 - m * Real.cos θ ^ 2)) :=
    continuous_const.div hden_c hne
  have hc1 : Continuous (fun θ : ℝ => (Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 1).div hden_c hne
  have hc2 : Continuous (fun θ : ℝ => (Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).div hden_c hne
  have hexp : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (t + Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2)) =
      t ^ 2 * M_int 0 m + 2 * t * M_int 1 m + M_int 2 m := by
    have hpt : ∀ θ : ℝ, (t + Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2) =
        t ^ 2 * ((Real.cos (2 * θ)) ^ 0 / Real.sqrt (1 - m * Real.cos θ ^ 2)) +
        (2 * t) * ((Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2)) +
        ((Real.cos (2 * θ)) ^ 2 / Real.sqrt (1 - m * Real.cos θ ^ 2)) := by
      intro θ; ring
    have hi0 : IntervalIntegrable
        (fun θ : ℝ => t ^ 2 * ((Real.cos (2 * θ)) ^ 0 / Real.sqrt (1 - m * Real.cos θ ^ 2)))
        volume 0 (2 * Real.pi) := (hc0.const_mul (t ^ 2)).intervalIntegrable _ _
    have hi1 : IntervalIntegrable
        (fun θ : ℝ => (2 * t) * ((Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2)))
        volume 0 (2 * Real.pi) := (hc1.const_mul (2 * t)).intervalIntegrable _ _
    have hi01 : IntervalIntegrable
        (fun θ : ℝ => t ^ 2 * ((Real.cos (2 * θ)) ^ 0 / Real.sqrt (1 - m * Real.cos θ ^ 2)) +
          (2 * t) * ((Real.cos (2 * θ)) ^ 1 / Real.sqrt (1 - m * Real.cos θ ^ 2)))
        volume 0 (2 * Real.pi) :=
      ((hc0.const_mul (t ^ 2)).add (hc1.const_mul (2 * t))).intervalIntegrable _ _
    simp_rw [hpt]
    rw [intervalIntegral.integral_add hi01 (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_add hi0 hi1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hexp] at hquad_pos
  have hmul := mul_pos hM0_pos hquad_pos
  have halg : M_int 0 m * (t ^ 2 * M_int 0 m + 2 * t * M_int 1 m + M_int 2 m) =
      M_int 0 m * M_int 2 m - M_int 1 m ^ 2 := by
    dsimp only [t]
    field_simp [ne_of_gt hM0_pos]
    ring
  linarith

/-- Continuity of `M_int j` on `[0, 1)` for every `j : ℕ` (including across the `m = 0` limit!). -/
theorem continuousOn_M_int (j : ℕ) : ContinuousOn (M_int j) (Set.Ico (0 : ℝ) 1) := by
  intro m hm
  -- Work on any closed subinterval [0, r] ⊂ [0, 1) with r = (m + 1) / 2
  set r := (m + 1) / 2
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith [hm.2]
  have hm_lt_r : m < r := by dsimp only [r]; linarith [hm.2]
  have hr_nn : 0 ≤ r := by dsimp only [r]; linarith [hm.1]
  have h1mr : 0 < 1 - r := by linarith
  have hmem : Set.Ico (0 : ℝ) r ∈ 𝓝[Set.Ico (0 : ℝ) 1] m :=
    mem_nhdsWithin.mpr ⟨Set.Iio r, isOpen_Iio, hm_lt_r, fun x ⟨hx1, hx2⟩ => ⟨hx2.1, hx1⟩⟩
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ hmem
  -- Apply continuousWithinAt_of_dominated on intervalIntegral over [0, 2π]
  unfold M_int
  have hcont_pt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ContinuousWithinAt (fun x : ℝ => (Real.cos (2 * θ)) ^ j / Real.sqrt (1 - x * Real.cos θ ^ 2))
        (Set.Ico (0 : ℝ) r) m := by
    intro θ _
    have hc : ContinuousOn (fun x : ℝ => (Real.cos (2 * θ)) ^ j / Real.sqrt (1 - x * Real.cos θ ^ 2))
        (Set.Ico (0 : ℝ) r) := by
      refine continuousOn_const.div ?_ (fun x hx => ne_of_gt (Real.sqrt_pos.mpr
        (one_sub_m_cos_sq_pos hx.1 (lt_trans hx.2 hr_lt1) θ)))
      exact ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
    exact hc m ⟨hm.1, hm_lt_r⟩
  have hdom : ∀ᶠ x in 𝓝[Set.Ico (0 : ℝ) r] m,
      ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖(Real.cos (2 * θ)) ^ j / Real.sqrt (1 - x * Real.cos θ ^ 2)‖ ≤ (Real.sqrt (1 - r))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with x hx θ _
    have hcos_le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    have hrad : 1 - r ≤ 1 - x * Real.cos θ ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq_ge : Real.sqrt (1 - r) ≤ Real.sqrt (1 - x * Real.cos θ ^ 2) := Real.sqrt_le_sqrt hrad
    have hinv_le : (Real.sqrt (1 - x * Real.cos θ ^ 2))⁻¹ ≤ (Real.sqrt (1 - r))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr h1mr) hsq_ge
    rw [norm_div, norm_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
    have hc1 : ‖Real.cos (2 * θ)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (by simpa using Real.abs_cos_le_one (2 * θ))
    calc
      ‖Real.cos (2 * θ)‖ ^ j * (Real.sqrt (1 - x * Real.cos θ ^ 2))⁻¹
          ≤ 1 * (Real.sqrt (1 - r))⁻¹ :=
            mul_le_mul hc1 hinv_le (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by norm_num)
      _ = (Real.sqrt (1 - r))⁻¹ := one_mul _
  exact intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ : ℝ => (Real.sqrt (1 - r))⁻¹)
    (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hc : Continuous (fun θ : ℝ => (Real.cos (2 * θ)) ^ j / Real.sqrt (1 - x * Real.cos θ ^ 2)) :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow j).div
          (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))))
          (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hx.1 (lt_trans hx.2 hr_lt1) θ)))
      exact hc.aestronglyMeasurable)
    (by filter_upwards [hdom] with x hx; exact Eventually.of_forall hx)
    intervalIntegrable_const
    (Eventually.of_forall hcont_pt)

/-- Continuity of `ellipticK`, `M0_closed`, `M1_closed`, and `M2_closed` on `[0, 1)`. -/
theorem continuousOn_elliptic_M :
    ContinuousOn ellipticK (Set.Ico (0 : ℝ) 1) ∧
    ContinuousOn M0_closed (Set.Ico (0 : ℝ) 1) ∧
    ContinuousOn M1_closed (Set.Ico (0 : ℝ) 1) ∧
    ContinuousOn M2_closed (Set.Ico (0 : ℝ) 1) := by
  have h0 : ContinuousOn M0_closed (Set.Ico (0 : ℝ) 1) :=
    (continuousOn_M_int 0).congr (fun m hm => (theorem_3b_M_closed_form hm.1 hm.2).1.symm)
  have h1 : ContinuousOn M1_closed (Set.Ico (0 : ℝ) 1) :=
    (continuousOn_M_int 1).congr (fun m hm => (theorem_3b_M_closed_form hm.1 hm.2).2.1.symm)
  have h2 : ContinuousOn M2_closed (Set.Ico (0 : ℝ) 1) :=
    (continuousOn_M_int 2).congr (fun m hm => (theorem_3b_M_closed_form hm.1 hm.2).2.2.symm)
  have hK : ContinuousOn ellipticK (Set.Ico (0 : ℝ) 1) := by
    have : ContinuousOn (fun m : ℝ => M0_closed m / 4) (Set.Ico (0 : ℝ) 1) := h0.div_const 4
    exact this.congr (fun m _ => by unfold M0_closed; ring)
  exact ⟨hK, h0, h1, h2⟩

end AdhesionContactLaw
