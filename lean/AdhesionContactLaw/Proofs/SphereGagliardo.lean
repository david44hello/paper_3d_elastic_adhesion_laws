module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.EllipticIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

open MeasureTheory Set Filter Topology Real intervalIntegral

namespace AdhesionContactLaw

/-! ### Part 1 — Exact Elementary Elliptic Moments on $[0, 1]$ (Theorem 4a Step 3) -/

/-- Exact 1D `u`-integral: for `θ ∈ (0, π/2)`,
`∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹ = 2 / (1 + Real.cos θ)`. -/
lemma integral_inv_sqrt_one_sub_u_sin_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    (∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) = 2 / (1 + Real.cos θ) := by
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hs2_ne : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs_pos)
  have h1pc_ne : 1 + Real.cos θ ≠ 0 := by linarith
  let F : ℝ → ℝ := fun u => -2 * Real.sqrt (1 - u * Real.sin θ ^ 2) / Real.sin θ ^ 2
  have hrad_pos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - u * Real.sin θ ^ 2 := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [sq_pos_of_pos hc_pos, sq_pos_of_pos hs_pos, hu.1, hu.2]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) u := by
    intro u hu
    have hr := hrad_pos u hu
    have hsr : Real.sqrt (1 - u * Real.sin θ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
    have hin : HasDerivAt (fun t : ℝ => 1 - t * Real.sin θ ^ 2) (-Real.sin θ ^ 2) u := by
      simpa using ((hasDerivAt_id u).mul_const (Real.sin θ ^ 2)).const_sub (1 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t * Real.sin θ ^ 2))
        ((2 * Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹ * (-Real.sin θ ^ 2)) u :=
      (hasDerivAt_real_sqrt hr).comp u hin
    have hF := (hsq.const_mul (-2 : ℝ)).div_const (Real.sin θ ^ 2)
    convert hF using 1
    field_simp [hs2_ne, hsr]
  have hcont : ContinuousOn (fun u : ℝ => (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) (Set.uIcc 0 1) := by
    refine ContinuousOn.inv₀ (Continuous.continuousOn (Continuous.sqrt ?_)) ?_
    · exact continuous_const.sub (continuous_id.mul continuous_const)
    · intro u hu; exact ne_of_gt (Real.sqrt_pos.mpr (hrad_pos u hu))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  dsimp only [F]
  have h1ms : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  simp only [one_mul, zero_mul, sub_zero, Real.sqrt_one]
  rw [h1ms, Real.sqrt_sq (le_of_lt hc_pos)]
  have hdiff : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hs2_ne, h1pc_ne]
  rw [hdiff]
  ring

/-- Exact 1D `u`-integral: for `θ ∈ (0, π/2)`,
`∫ u in (0 : ℝ)..1, Real.sqrt (1 - u * Real.sin θ ^ 2) = (2 / 3) * (Real.cos θ + 1 / (1 + Real.cos θ))`. -/
lemma integral_sqrt_one_sub_u_sin_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    (∫ u in (0 : ℝ)..1, Real.sqrt (1 - u * Real.sin θ ^ 2)) =
      (2 / 3) * (Real.cos θ + 1 / (1 + Real.cos θ)) := by
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hs2_ne : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs_pos)
  have h1pc_ne : 1 + Real.cos θ ≠ 0 := by linarith
  let F : ℝ → ℝ := fun u => -(2 / 3) * (Real.sqrt (1 - u * Real.sin θ ^ 2)) ^ 3 / Real.sin θ ^ 2
  have hrad_pos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - u * Real.sin θ ^ 2 := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [sq_pos_of_pos hc_pos, sq_pos_of_pos hs_pos, hu.1, hu.2]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sqrt (1 - u * Real.sin θ ^ 2)) u := by
    intro u hu
    have hr := hrad_pos u hu
    have hsr : Real.sqrt (1 - u * Real.sin θ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
    have hin : HasDerivAt (fun t : ℝ => 1 - t * Real.sin θ ^ 2) (-Real.sin θ ^ 2) u := by
      simpa using ((hasDerivAt_id u).mul_const (Real.sin θ ^ 2)).const_sub (1 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t * Real.sin θ ^ 2))
        ((2 * Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹ * (-Real.sin θ ^ 2)) u :=
      (hasDerivAt_real_sqrt hr).comp u hin
    have hF := ((hsq.pow 3).const_mul (-(2 / 3 : ℝ))).div_const (Real.sin θ ^ 2)
    convert hF using 1
    field_simp [hs2_ne, hsr]
    ring
  have hcont : Continuous (fun u : ℝ => Real.sqrt (1 - u * Real.sin θ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub (continuous_id.mul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]
  have h1ms : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  simp only [one_mul, zero_mul, sub_zero, Real.sqrt_one, one_pow]
  rw [h1ms, Real.sqrt_sq (le_of_lt hc_pos)]
  have hdiff : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hs2_ne, h1pc_ne]
  rw [hdiff]
  ring

/-- Exact 1D `u`-integral: for `θ ∈ (0, π/2)`,
`∫ u in (0 : ℝ)..1, u * (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹ = (2 / 3) * (2 + Real.cos θ) / (1 + Real.cos θ) ^ 2`. -/
lemma integral_u_mul_inv_sqrt_one_sub_u_sin_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    (∫ u in (0 : ℝ)..1, u * (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) =
      (2 / 3) * (2 + Real.cos θ) / (1 + Real.cos θ) ^ 2 := by
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hs2_ne : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs_pos)
  have h1pc_ne : 1 + Real.cos θ ≠ 0 := by linarith
  have hrad_pos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - u * Real.sin θ ^ 2 := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [sq_pos_of_pos hc_pos, sq_pos_of_pos hs_pos, hu.1, hu.2]
  have hrew : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      u * (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹ =
        (Real.sin θ ^ 2)⁻¹ * ((Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹ - Real.sqrt (1 - u * Real.sin θ ^ 2)) := by
    intro u hu
    have hr := hrad_pos u hu
    have hsr : Real.sqrt (1 - u * Real.sin θ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
    have hsq : Real.sqrt (1 - u * Real.sin θ ^ 2) ^ 2 = 1 - u * Real.sin θ ^ 2 :=
      Real.sq_sqrt (le_of_lt hr)
    field_simp [hs2_ne, hsr]
    rw [hsq]
    ring
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun u : ℝ => (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (Continuous.continuousOn (Continuous.sqrt ?_)) ?_
    · exact continuous_const.sub (continuous_id.mul continuous_const)
    · intro u hu; exact ne_of_gt (Real.sqrt_pos.mpr (hrad_pos u hu))
  have hint2 : IntervalIntegrable (fun u : ℝ => Real.sqrt (1 - u * Real.sin θ ^ 2)) volume 0 1 :=
    (Continuous.sqrt (continuous_const.sub (continuous_id.mul continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2,
      integral_inv_sqrt_one_sub_u_sin_sq hθ0 hθ1,
      integral_sqrt_one_sub_u_sin_sq hθ0 hθ1]
  have hdiff : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hs2_ne, h1pc_ne]
  rw [hdiff]
  ring

/-- Derivative of `tan(θ/2)` on `[0, π/2]`: `HasDerivAt (fun θ => tan (θ / 2)) (1 / (1 + cos θ)) θ`. -/
lemma hasDerivAt_tan_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    HasDerivAt (fun t : ℝ => Real.tan (t / 2)) (1 / (1 + Real.cos θ)) θ := by
  have hc_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have htan : HasDerivAt Real.tan (1 / Real.cos (θ / 2) ^ 2) (θ / 2) :=
    Real.hasDerivAt_tan (ne_of_gt hc_pos)
  have hcomp : HasDerivAt (fun t : ℝ => Real.tan (t / 2)) ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ :=
    HasDerivAt.comp (h₂ := Real.tan) θ htan hdiv
  convert hcomp using 1
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    exact h2
  rw [hcos]
  have hc2ne : Real.cos (θ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc_pos)
  field_simp [hc2ne]
  ring

/-- Exact `θ`-integral: `∫ θ in 0..(π/2), 2 / (1 + cos θ) = 2`. -/
lemma integral_two_div_one_add_cos :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), 2 / (1 + Real.cos θ)) = 2 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => 2 * Real.tan (t / 2)) (2 / (1 + Real.cos θ)) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    convert (hasDerivAt_tan_half hθ.1 hθ.2).const_mul (2 : ℝ) using 1
    ring
  have hcont : ContinuousOn (fun θ : ℝ => 2 / (1 + Real.cos θ)) (Set.uIcc 0 (Real.pi / 2)) := by
    refine continuousOn_const.div (continuousOn_const.add Real.continuous_cos.continuousOn) ?_
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  simp

/-- Exact `θ`-integral: `∫ θ in 0..(π/2), (2/3) * (cos θ + 1 / (1 + cos θ)) = 4 / 3`. -/
lemma integral_two_thirds_cos_add_inv :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (2 / 3) * (Real.cos θ + 1 / (1 + Real.cos θ))) = 4 / 3 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => (2 / 3) * (Real.sin t + Real.tan (t / 2)))
        ((2 / 3) * (Real.cos θ + 1 / (1 + Real.cos θ))) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    exact ((Real.hasDerivAt_sin θ).add (hasDerivAt_tan_half hθ.1 hθ.2)).const_mul (2 / 3)
  have hcont : ContinuousOn (fun θ : ℝ => (2 / 3) * (Real.cos θ + 1 / (1 + Real.cos θ)))
      (Set.uIcc 0 (Real.pi / 2)) := by
    refine continuousOn_const.mul (Real.continuous_cos.continuousOn.add
      (continuousOn_const.div (continuousOn_const.add Real.continuous_cos.continuousOn) ?_))
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_two, Real.tan_pi_div_four]
  norm_num

/-- Exact `θ`-integral: `∫ θ in 0..(π/2), (2/3) * (2 + cos θ) / (1 + cos θ)^2 = 10 / 9`. -/
lemma integral_two_thirds_moment_theta :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (2 / 3) * (2 + Real.cos θ) / (1 + Real.cos θ) ^ 2) = 10 / 9 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => Real.tan (t / 2) + (1 / 9) * Real.tan (t / 2) ^ 3)
        ((2 / 3) * (2 + Real.cos θ) / (1 + Real.cos θ) ^ 2) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have htan := hasDerivAt_tan_half hθ.1 hθ.2
    have h1 := htan.add (((htan.pow 3).const_mul (1 / 9 : ℝ)))
    convert h1 using 1
    have hc_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    have h1pc_ne : 1 + Real.cos θ ≠ 0 := by
      have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      linarith
    have htan_sq : Real.tan (θ / 2) ^ 2 = (1 - Real.cos θ) / (1 + Real.cos θ) := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        have h2 := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h2
        exact h2
      have hsin : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      rw [hcos, hsin]
      have hc2ne : Real.cos (θ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc_pos)
      field_simp [hc2ne]
      ring
    rw [show (3 - 1 : ℕ) = 2 by rfl, htan_sq]
    field_simp [h1pc_ne]
    ring
  have hcont : ContinuousOn (fun θ : ℝ => (2 / 3) * (2 + Real.cos θ) / (1 + Real.cos θ) ^ 2)
      (Set.uIcc 0 (Real.pi / 2)) := by
    refine (continuousOn_const.mul (continuousOn_const.add Real.continuous_cos.continuousOn)).div
      ((continuousOn_const.add Real.continuous_cos.continuousOn).pow 2) ?_
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    exact pow_ne_zero 2 (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  norm_num

/-- Helper: Tonelli swap on `(0, 1) × (0, π/2)` for nonnegative measurable kernels `F u θ`,
converting directly to real interval integrals when the swapped outer integral is finite. -/
lemma intervalIntegral_swap_tonelli
    {F : ℝ → ℝ → ℝ} (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 ≤ F u θ)
    {g : ℝ → ℝ} (hg_nn : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 ≤ g θ)
    (hg_int : IntervalIntegrable g volume 0 (Real.pi / 2))
    (hinner : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      (∫ u in (0 : ℝ)..1, F u θ) = g θ ∧
      IntegrableOn (fun u => F u θ) (Set.Ioo (0 : ℝ) 1) volume)
    (houter_int : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun θ => F u θ) (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume) :
    (∫ u in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2), F u θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  -- Convert outer interval integrals to set integrals over Ioo
  have hrew_lhs : (∫ u in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2), F u θ) =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
    rw [intervalIntegral.integral_of_le hpi2, integral_Ioc_eq_integral_Ioo]
  have hrew_rhs : (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) = ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), g θ := by
    rw [intervalIntegral.integral_of_le hpi2, integral_Ioc_eq_integral_Ioo]
  rw [hrew_lhs, hrew_rhs]
  -- Compute via lintegral_lintegral_swap on μ₁ = volume.restrict (Ioo 0 1), μ₂ = volume.restrict (Ioo 0 (π/2))
  let μ1 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ2 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))
  have hswap : (∫⁻ u, ∫⁻ θ, ENNReal.ofReal (F u θ) ∂μ2 ∂μ1) =
      ∫⁻ θ, ∫⁻ u, ENNReal.ofReal (F u θ) ∂μ1 ∂μ2 :=
    lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable
  have hl_inner : ∀ᵐ θ ∂μ2, (∫⁻ u, ENNReal.ofReal (F u θ) ∂μ1) = ENNReal.ofReal (g θ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hi := hinner θ hθ
    rw [← ofReal_integral_eq_lintegral_ofReal hi.2
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hF_nn u hu θ hθ)]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hi.1]
  have hl_rhs : (∫⁻ θ, ∫⁻ u, ENNReal.ofReal (F u θ) ∂μ1 ∂μ2) =
      ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), g θ) := by
    rw [lintegral_congr_ae hl_inner]
    have hg_ioo : IntegrableOn g (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2).mp hg_int
      exact h1.mono_set Set.Ioo_subset_Ioc_self
    exact (ofReal_integral_eq_lintegral_ofReal hg_ioo
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ; exact hg_nn θ hθ)).symm
  have hl_lhs_inner : ∀ᵐ u ∂μ1,
      (∫⁻ θ, ENNReal.ofReal (F u θ) ∂μ2) =
        ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (ofReal_integral_eq_lintegral_ofReal (houter_int u hu)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ; exact hF_nn u hu θ hθ)).symm
  have hfin_tot : (∫⁻ u, ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ) ∂μ1) ≠ ⊤ := by
    rw [← lintegral_congr_ae hl_lhs_inner, hswap, hl_rhs]
    exact ENNReal.ofReal_ne_top
  have hinner_nn : ∀ᵐ u ∂μ1, 0 ≤ ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact setIntegral_nonneg measurableSet_Ioo (fun θ hθ => hF_nn u hu θ hθ)
  have hinner_aem : AEStronglyMeasurable
      (fun u => ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ) μ1 :=
    (hF_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hinner_int : Integrable (fun u => ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ) μ1 := by
    refine ⟨hinner_aem, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ u, ‖∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ‖ₑ ∂μ1) =
        ∫⁻ u, ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ) ∂μ1 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hinner_nn] with u hu
      rw [Real.eNorm_eq_ofReal hu]
    rw [heq]
    exact lt_top_iff_ne_top.mpr hfin_tot
  have hl_eq : ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1, ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ) =
      ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), g θ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hinner_int hinner_nn, ← lintegral_congr_ae hl_lhs_inner,
        hswap, hl_rhs]
  have hnn1 : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) 1, ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), F u θ :=
    setIntegral_nonneg measurableSet_Ioo (fun u hu =>
      setIntegral_nonneg measurableSet_Ioo (fun θ hθ => hF_nn u hu θ hθ))
  have hnn2 : 0 ≤ ∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), g θ :=
    setIntegral_nonneg measurableSet_Ioo (fun θ hθ => hg_nn θ hθ)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hl_eq

/-- **Exact Elliptic Moment 1 (Theorem 4a Step 3):** `∫ u in 0..1, ellipticK u = 2`. -/
theorem integral_ellipticK_Icc :
    (∫ u in (0 : ℝ)..1, ellipticK u) = 2 := by
  unfold ellipticK
  have h := intervalIntegral_swap_tonelli
    (F := fun u θ => (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹)
    (by fun_prop)
    (fun _ _ _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (g := fun θ => 2 / (1 + Real.cos θ))
    (fun θ hθ => by
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      positivity)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (continuousOn_const.add Real.continuous_cos.continuousOn) ?_
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      linarith)
    (fun θ hθ => by
      refine ⟨integral_inv_sqrt_one_sub_u_sin_sq hθ.1 hθ.2, ?_⟩
      have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hcont : ContinuousOn (fun u : ℝ => (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) (Set.Icc 0 1) := by
        refine ContinuousOn.inv₀ (Continuous.continuousOn (Continuous.sqrt ?_)) ?_
        · exact continuous_const.sub (continuous_id.mul continuous_const)
        · intro u hu
          have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
          exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hc_pos, sq_nonneg (Real.sin θ), hu.1, hu.2]))
      exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
    (fun u hu => by
      have hcont : ContinuousOn (fun θ : ℝ => (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) (Set.Icc 0 (Real.pi / 2)) := by
        refine ContinuousOn.inv₀ (Continuous.continuousOn (Continuous.sqrt ?_)) ?_
        · exact continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))
        · intro θ _
          exact ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hu.1) hu.2 θ))
      exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
  rw [h, integral_two_div_one_add_cos]

/-- **Exact Elliptic Moment 2 (Theorem 4a Step 3):** `∫ u in 0..1, ellipticE u = 4 / 3`. -/
theorem integral_ellipticE_Icc :
    (∫ u in (0 : ℝ)..1, ellipticE u) = 4 / 3 := by
  unfold ellipticE
  have h := intervalIntegral_swap_tonelli
    (F := fun u θ => Real.sqrt (1 - u * Real.sin θ ^ 2))
    (by fun_prop)
    (fun _ _ _ _ => Real.sqrt_nonneg _)
    (g := fun θ => (2 / 3) * (Real.cos θ + 1 / (1 + Real.cos θ)))
    (fun θ hθ => by
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      positivity)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (Real.continuous_cos.continuousOn.add
        (continuousOn_const.div (continuousOn_const.add Real.continuous_cos.continuousOn) ?_))
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      linarith)
    (fun θ hθ => by
      refine ⟨integral_sqrt_one_sub_u_sin_sq hθ.1 hθ.2, ?_⟩
      exact ((Continuous.sqrt (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
    (fun u _ => by
      exact ((Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
  rw [h, integral_two_thirds_cos_add_inv]

/-- **Exact Elliptic Moment 3 (Theorem 4a Step 3):** `∫ u in 0..1, u * ellipticK u = 10 / 9`. -/
theorem integral_mul_ellipticK_Icc :
    (∫ u in (0 : ℝ)..1, u * ellipticK u) = 10 / 9 := by
  have hrew : (∫ u in (0 : ℝ)..1, u * ellipticK u) =
      ∫ u in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(Real.pi / 2), u * (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹ := by
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    unfold ellipticK
    rw [← intervalIntegral.integral_const_mul]
  rw [hrew]
  have h := intervalIntegral_swap_tonelli
    (F := fun u θ => u * (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹)
    (by fun_prop)
    (fun u hu _ _ => mul_nonneg (le_of_lt hu.1) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (g := fun θ => (2 / 3) * (2 + Real.cos θ) / (1 + Real.cos θ) ^ 2)
    (fun θ hθ => by
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      positivity)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_const.mul (continuousOn_const.add Real.continuous_cos.continuousOn)).div
        ((continuousOn_const.add Real.continuous_cos.continuousOn).pow 2) ?_
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      exact pow_ne_zero 2 (by linarith))
    (fun θ hθ => by
      refine ⟨integral_u_mul_inv_sqrt_one_sub_u_sin_sq hθ.1 hθ.2, ?_⟩
      have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hcont : ContinuousOn (fun u : ℝ => u * (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) (Set.Icc 0 1) := by
        refine continuousOn_id.mul (ContinuousOn.inv₀ (Continuous.continuousOn (Continuous.sqrt ?_)) ?_)
        · exact continuous_const.sub (continuous_id.mul continuous_const)
        · intro u hu
          have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
          exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hc_pos, sq_nonneg (Real.sin θ), hu.1, hu.2]))
      exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
    (fun u hu => by
      have hcont : ContinuousOn (fun θ : ℝ => u * (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) (Set.Icc 0 (Real.pi / 2)) := by
        refine continuousOn_const.mul (ContinuousOn.inv₀ (Continuous.continuousOn (Continuous.sqrt ?_)) ?_)
        · exact continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))
        · intro θ _
          exact ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hu.1) hu.2 θ))
      exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
  rw [h, integral_two_thirds_moment_theta]

/-! ### Part 2 — Exact Landen Transformation for `ellipticE` and Sphere Ratio `1 / 2` -/

/-- Symmetry of `∫_0^π f(sin²φ) dφ = 2 * ∫_0^(π/2) f(sin²φ) dφ`. -/
lemma integral_zero_pi_sin_sq (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ φ in (0 : ℝ)..Real.pi, f (Real.sin φ ^ 2)) =
      2 * ∫ φ in (0 : ℝ)..(Real.pi / 2), f (Real.sin φ ^ 2) := by
  have h1 : IntervalIntegrable (fun φ => f (Real.sin φ ^ 2)) volume 0 (Real.pi / 2) :=
    (hf.comp (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun φ => f (Real.sin φ ^ 2)) volume (Real.pi / 2) Real.pi :=
    (hf.comp (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hsub : (∫ φ in (Real.pi / 2)..Real.pi, f (Real.sin φ ^ 2)) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), f (Real.sin φ ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun φ => f (Real.sin φ ^ 2)) Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 2)
    have hpi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, hpi] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr (fun φ _ => ?_)
    rw [Real.sin_pi_sub]
  rw [hsub]
  ring

/-- **Exact Landen Transformation for Complete Elliptic Integrals (Theorem 4a Step 3):**
For every `t ∈ [0, 1)`,
`(1 + t) * ellipticE (4 * t / (1 + t) ^ 2) = 2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2)`. -/
theorem landen_ellipticE {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 + t) * ellipticE (4 * t / (1 + t) ^ 2) =
      2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2) := by
  -- Step 1: LHS * 2 = ∫_0^π √(1 + t^2 + 2 t cos θ) dθ via θ = 2α
  have hlhs : ∫ θ in (0 : ℝ)..Real.pi, Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos θ) =
      2 * ((1 + t) * ellipticE (4 * t / (1 + t) ^ 2)) := by
    have hsc := intervalIntegral.integral_comp_mul_left
      (fun θ => Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos θ)) (a := (0 : ℝ)) (b := Real.pi / 2) (c := (2 : ℝ))
    have hsc' := hsc (by norm_num : (2 : ℝ) ≠ 0)
    simp only [mul_zero, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, smul_eq_mul] at hsc'
    have h2 : (∫ θ in (0 : ℝ)..Real.pi, Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos θ)) =
        2 * ∫ α in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (2 * α)) := by
      linarith
    rw [h2]
    congr 1
    unfold ellipticE
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun α _ => ?_)
    have hcos2 : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']; ring
    rw [hcos2]
    have h1pt_pos : 0 < 1 + t := by linarith
    have hrad : 1 + t ^ 2 + 2 * t * (1 - 2 * Real.sin α ^ 2) =
        (1 + t) ^ 2 * (1 - (4 * t / (1 + t) ^ 2) * Real.sin α ^ 2) := by
      field_simp [ne_of_gt h1pt_pos]; ring
    rw [hrad, Real.sqrt_mul (sq_nonneg (1 + t)), Real.sqrt_sq (le_of_lt h1pt_pos)]
  -- Step 2: Chord substitution θ(φ) = φ + arcsin(t sin φ) on [0, π]
  let g : ℝ → ℝ := fun φ => φ + Real.arcsin (t * Real.sin φ)
  let g' : ℝ → ℝ := fun φ => 1 + t * Real.cos φ / Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2)
  have ht2_lt : t ^ 2 < 1 := by nlinarith
  have hrad_pos : ∀ φ : ℝ, 0 < 1 - t ^ 2 * Real.sin φ ^ 2 :=
    fun φ => one_sub_m_sin_sq_pos (sq_nonneg t) ht2_lt φ
  have htsin_lt1 : ∀ φ : ℝ, |t * Real.sin φ| < 1 := by
    intro φ
    rw [abs_mul, abs_of_nonneg ht0]
    calc t * |Real.sin φ| ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) ht0
      _ = t := mul_one t
      _ < 1 := ht1
  have hg_deriv : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt g (g' φ) φ := by
    intro φ _
    have hlt := htsin_lt1 φ
    have hne1 : t * Real.sin φ ≠ -1 := by linarith [(abs_lt.mp hlt).1]
    have hne2 : t * Real.sin φ ≠ 1 := by linarith [(abs_lt.mp hlt).2]
    have hin : HasDerivAt (fun s => t * Real.sin s) (t * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul t
    have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (t * Real.sin φ) ^ 2)) (t * Real.sin φ) :=
      Real.hasDerivAt_arcsin hne1 hne2
    have hcomp_arc : HasDerivAt (fun s => Real.arcsin (t * Real.sin s))
        ((1 / Real.sqrt (1 - (t * Real.sin φ) ^ 2)) * (t * Real.cos φ)) φ :=
      HasDerivAt.comp (h₂ := Real.arcsin) φ harc hin
    have hsum : HasDerivAt g (1 + (1 / Real.sqrt (1 - (t * Real.sin φ) ^ 2)) * (t * Real.cos φ)) φ :=
      (hasDerivAt_id φ).add hcomp_arc
    convert hsum using 1
    dsimp only [g']
    rw [mul_pow]
    ring
  have hg'_cont : Continuous g' := by
    refine continuous_const.add ((continuous_const.mul Real.continuous_cos).div ?_ ?_)
    · exact Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
    · intro φ; exact ne_of_gt (Real.sqrt_pos.mpr (hrad_pos φ))
  have hf_cont : Continuous (fun θ : ℝ => Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos θ)) :=
    Continuous.sqrt (continuous_const.add (continuous_const.mul Real.continuous_cos))
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := g) (f' := g') (g := fun θ => Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos θ))
    (a := (0 : ℝ)) (b := Real.pi)
    hg_deriv hg'_cont.continuousOn hf_cont
  have hg0 : g 0 = 0 := by simp [g]
  have hgpi : g Real.pi = Real.pi := by simp [g]
  rw [hg0, hgpi] at hsub
  -- Simplify integrand √(1 + t^2 + 2 t cos(g φ)) * g'(φ)
  have hint_eq : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
      Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (g φ)) * g' φ =
        2 * Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) -
          (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2))⁻¹ +
          2 * t * Real.cos φ := by
    intro φ _
    have hr := hrad_pos φ
    have hsr_pos : 0 < Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) := Real.sqrt_pos.mpr hr
    have hsr_ne : Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) ≠ 0 := ne_of_gt hsr_pos
    have hcos_g : Real.cos (g φ) =
        Real.cos φ * Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) - t * Real.sin φ ^ 2 := by
      dsimp only [g]
      rw [Real.cos_add, Real.cos_arcsin, Real.sin_arcsin]
      · rw [mul_pow]; ring
      · exact le_of_lt (abs_lt.mp (htsin_lt1 φ)).1
      · exact le_of_lt (abs_lt.mp (htsin_lt1 φ)).2
    have hnn_sum : 0 ≤ Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) + t * Real.cos φ := by
      have hsq_diff : (t * Real.cos φ) ^ 2 < (Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hr)]
        have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        nlinarith [ht2_lt, hcs]
      nlinarith [hsr_pos]
    have hsqrt_g : Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (g φ)) =
        Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) + t * Real.cos φ := by
      rw [hcos_g]
      have hsq_id : 1 + t ^ 2 + 2 * t * (Real.cos φ * Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) - t * Real.sin φ ^ 2) =
          (Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) + t * Real.cos φ) ^ 2 := by
        have hsq : Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) ^ 2 = 1 - t ^ 2 * Real.sin φ ^ 2 :=
          Real.sq_sqrt (le_of_lt hr)
        have hcs : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
        linear_combination -hsq - t ^ 2 * hcs
      rw [hsq_id, Real.sqrt_sq hnn_sum]
    rw [hsqrt_g]
    dsimp only [g']
    have hsq : Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) ^ 2 = 1 - t ^ 2 * Real.sin φ ^ 2 :=
      Real.sq_sqrt (le_of_lt hr)
    have hcs : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    field_simp [hsr_ne]
    ring_nf
    rw [hsq, hcs]
    ring
  -- Evaluate the integral on [0, π]
  have hrhs : ∫ φ in (0 : ℝ)..Real.pi, Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (g φ)) * g' φ =
      2 * (2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2)) := by
    rw [intervalIntegral.integral_congr hint_eq]
    have hc1 : Continuous (fun φ : ℝ => 2 * Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2)) :=
      continuous_const.mul (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))))
    have hc2 : Continuous (fun φ : ℝ => (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2))⁻¹) :=
      continuous_const.mul ((Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
        (fun φ => ne_of_gt (Real.sqrt_pos.mpr (hrad_pos φ))))
    have hc3 : Continuous (fun φ : ℝ => 2 * t * Real.cos φ) := continuous_const.mul Real.continuous_cos
    have hc12 : Continuous (fun φ : ℝ => 2 * Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2) -
        (1 - t ^ 2) * (Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2))⁻¹) := hc1.sub hc2
    rw [intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
        intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hcos0 : (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ) = 0 := by simp [integral_cos]
    rw [hcos0, mul_zero, add_zero]
    have hE_pi : (∫ φ in (0 : ℝ)..Real.pi, Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2)) =
        2 * ellipticE (t ^ 2) := by
      unfold ellipticE
      exact integral_zero_pi_sin_sq (fun s => Real.sqrt (1 - t ^ 2 * s))
        (Continuous.sqrt (continuous_const.sub (continuous_const.mul continuous_id)))
    have hK_pi : (∫ φ in (0 : ℝ)..Real.pi, (Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2))⁻¹) =
        2 * ellipticK (t ^ 2) := by
      unfold ellipticK
      -- Continuous extension on [0, 1] using max/clamp? No: sin^2 φ ≤ 1, use Continuous.inv₀ directly on a clamped function!
      have hsub : (∫ φ in (0 : ℝ)..Real.pi, (Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2))⁻¹) =
          ∫ φ in (0 : ℝ)..Real.pi, (Real.sqrt (1 - t ^ 2 * min (Real.sin φ ^ 2) 1))⁻¹ :=
        intervalIntegral.integral_congr (fun φ _ => by rw [min_eq_left (Real.sin_sq_le_one φ)])
      have hsub2 : (∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2))⁻¹) =
          ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - t ^ 2 * min (Real.sin φ ^ 2) 1))⁻¹ :=
        intervalIntegral.integral_congr (fun φ _ => by rw [min_eq_left (Real.sin_sq_le_one φ)])
      rw [hsub, hsub2]
      exact integral_zero_pi_sin_sq (fun s => (Real.sqrt (1 - t ^ 2 * min s 1))⁻¹)
        ((Continuous.sqrt (continuous_const.sub (continuous_const.mul (continuous_id.min continuous_const)))).inv₀
          (fun s => ne_of_gt (Real.sqrt_pos.mpr (by
            dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]
            have hle : min s 1 ≤ 1 := min_le_right s 1
            nlinarith [sq_nonneg t, ht2_lt]))))
    rw [hE_pi, hK_pi]
    ring
  have htot : 2 * ((1 + t) * ellipticE (4 * t / (1 + t) ^ 2)) =
      2 * (2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2)) := by
    dsimp only [Function.comp_apply] at hsub
    rw [← hlhs, ← hsub, hrhs]
  linarith

/-- **Exact Sphere Landen Integral (Theorem 4a Step 3):**
`∫ t in (0 : ℝ)..1, t * (1 + t) * ellipticE (4 * t / (1 + t) ^ 2) = 8 / 9`. -/
theorem integral_sphere_landen :
    (∫ t in (0 : ℝ)..1, t * (1 + t) * ellipticE (4 * t / (1 + t) ^ 2)) = 8 / 9 := by
  -- Equal a.e. on (0, 1) to t * (2 * ellipticE (t^2) - (1 - t^2) * ellipticK (t^2))
  have hae : (∫ t in (0 : ℝ)..1, t * (1 + t) * ellipticE (4 * t / (1 + t) ^ 2)) =
      ∫ t in (0 : ℝ)..1, (1 / 2) * ((2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2)) * (2 * t)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have hL := landen_ellipticE (le_of_lt ht.1) ht.2
    calc
      t * (1 + t) * ellipticE (4 * t / (1 + t) ^ 2)
          = t * ((1 + t) * ellipticE (4 * t / (1 + t) ^ 2)) := by ring
      _ = t * (2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2)) := by rw [hL]
      _ = (1 / 2) * ((2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2)) * (2 * t)) := by ring
  rw [hae, intervalIntegral.integral_const_mul]
  -- Substitute u = t^2 (du = 2t dt) via change of variables on (0, 1)!
  -- Compute ∫_0^1 (2 E(t^2) - (1 - t^2) K(t^2)) * (2t) dt = ∫_0^1 (2 E(u) - (1 - u) K(u)) du
  have hsub : (∫ t in (0 : ℝ)..1, (2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2)) * (2 * t)) =
      ∫ u in (0 : ℝ)..1, (2 * ellipticE u - (1 - u) * ellipticK u) := by
    -- Split into E(u) and (1 - u) K(u), both continuous on [0, 1] except u = 1 for K(u) — wait:
    -- (1 - u) * K(u) → 0 as u → 1⁻, so it's even bounded & continuous on [0, 1)!
    -- Better yet: use MeasureTheory.integral_image_eq_integral_abs_deriv_smul on Ioo 0 1!
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have himg : (fun t : ℝ => t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
      · rintro ⟨hu0, hu1⟩
        exact ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, by rw [Real.sqrt_lt' (by norm_num)]; linarith⟩,
          Real.sq_sqrt (le_of_lt hu0)⟩
    have hinj : Set.InjOn (fun t : ℝ => t ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      nlinarith [hx.1, hy.1]
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * t) (Set.Ioo (0 : ℝ) 1) t :=
      fun t _ => by simpa [pow_one] using (hasDerivAt_pow 2 t).hasDerivWithinAt
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun u : ℝ => 2 * ellipticE u - (1 - u) * ellipticK u)
    rw [himg] at hchg
    rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    rw [abs_of_pos (by linarith [ht.1] : 0 < 2 * t), smul_eq_mul]
    ring
  rw [hsub]
  -- Evaluate ∫_0^1 (2 E(u) - (1 - u) K(u)) du = 2 * (4/3) - (2 - 10/9) = 16/9
  have hE_int : IntervalIntegrable ellipticE volume 0 1 := by
    have h1 : IntegrableOn ellipticE (Set.Ioo (0 : ℝ) 1) volume := by
      -- ellipticE u ≤ π/2 on (0, 1) and continuous on [0, 1)
      refine (integrableOn_const (C := Real.pi / 2) (hs := by simp)).mono' ?_ ?_
      · have hcont : ContinuousOn ellipticE (Set.Ioo (0 : ℝ) 1) := by
          intro u hu
          -- Continuity via M0/ellipticE? Actually ellipticE is continuous on [0, 1)!
          have hE_eq : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
              ellipticE v = ((2 - v) * ellipticK v - (v / 4) * M1_closed v) / 2 := by
            intro v hv
            unfold M1_closed
            rw [ite_eq_right (ne_of_gt hv.1)]
            field_simp [ne_of_gt hv.1]; ring
          have hc_rhs : ContinuousOn (fun v => ((2 - v) * ellipticK v - (v / 4) * M1_closed v) / 2)
              (Set.Ioo (0 : ℝ) 1) := by
            have hEM := continuousOn_elliptic_M
            have hsub' : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self
            exact (((continuousOn_const.sub continuousOn_id).mul (hEM.1.mono hsub')).sub
              ((continuousOn_id.div_const 4).mul (hEM.2.2.1.mono hsub'))).div_const 2
          exact (hc_rhs.congr hE_eq) u hu
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_of_nonneg (le_of_lt (ellipticE_pos (le_of_lt hu.1) hu.2))]
        unfold ellipticE
        have hle : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - u * Real.sin θ ^ 2)) ≤
            ∫ _θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by positivity)
          · exact (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · intro θ _
            exact Real.sqrt_le_one.mpr (by nlinarith [hu.1, sq_nonneg (Real.sin θ)])
        simpa [intervalIntegral.integral_const] using hle
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h1
  have hK_int : IntervalIntegrable ellipticK volume 0 1 := by
    -- We already proved ∫_0^1 ellipticK u = 2 via Tonelli, and ellipticK ≥ 0!
    -- Even easier: ellipticK u ≤ 2 / √(1 - u) on (0, 1) since 1 - u sin²θ ≥ 1 - u, and (1-u)^(-1/2) ∈ L¹(0,1)!
    have h1 : IntegrableOn ellipticK (Set.Ioo (0 : ℝ) 1) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (Real.pi / 2) * (1 - u) ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume := by
        have hbase_ii : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
        have hcomp_ii : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
          simpa using (hbase_ii.comp_sub_left 1).symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hcomp_ii).const_mul (Real.pi / 2)
      refine hdom.mono' ?_ ?_
      · exact (continuousOn_elliptic_M.1.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_of_nonneg (le_of_lt (ellipticK_pos (le_of_lt hu.1) hu.2))]
        unfold ellipticK
        have h1mu : 0 < 1 - u := by linarith [hu.2]
        have hle : (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - u * Real.sin θ ^ 2))⁻¹) ≤
            ∫ _θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - u))⁻¹ := by
          apply intervalIntegral.integral_mono_on (by positivity)
          · exact ((Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
              (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_of_lt hu.1) hu.2 θ)))).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · intro θ _
            apply inv_anti₀ (Real.sqrt_pos.mpr h1mu)
            exact Real.sqrt_le_sqrt (by nlinarith [hu.1, Real.sin_sq_le_one θ])
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
        have hrp : (1 - u) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - u))⁻¹ := by
          rw [Real.rpow_neg (le_of_lt h1mu), ← Real.sqrt_eq_rpow]
        rw [hrp]; exact hle
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h1
  have huK_int : IntervalIntegrable (fun u : ℝ => u * ellipticK u) volume 0 1 := by
    have h1 : IntegrableOn (fun u : ℝ => u * ellipticK u) (Set.Ioo (0 : ℝ) 1) volume := by
      refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hK_int).mono' ?_ ?_
      · exact (continuousOn_id.mul (continuousOn_elliptic_M.1.mono Set.Ioo_subset_Ico_self)).aestronglyMeasurable
          measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hKp : 0 ≤ ellipticK u := le_of_lt (ellipticK_pos (le_of_lt hu.1) hu.2)
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hu.1) hKp)]
        exact mul_le_of_le_one_left hKp (le_of_lt hu.2)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h1
  have hsplit : (∫ u in (0 : ℝ)..1, (2 * ellipticE u - (1 - u) * ellipticK u)) =
      2 * (∫ u in (0 : ℝ)..1, ellipticE u) -
        ((∫ u in (0 : ℝ)..1, ellipticK u) - ∫ u in (0 : ℝ)..1, u * ellipticK u) := by
    have hrew : ∀ u : ℝ, 2 * ellipticE u - (1 - u) * ellipticK u =
        2 * ellipticE u - (ellipticK u - u * ellipticK u) := fun u => by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_sub (hE_int.const_mul 2) (hK_int.sub huK_int),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hK_int huK_int]
  rw [hsplit, integral_ellipticE_Icc, integral_ellipticK_Icc, integral_mul_ellipticK_Icc]
  norm_num

/-- **Theorem 4a Step 3 — Unconditional Exact Sphere Gagliardo Ratio `U_Gag(D_a) / U_rough(D_a) = 1 / 2`
(ZERO `I_landen` hypothesis — proved directly via Landen's transformation and the three elliptic moments!):** -/
theorem theorem_4a_sphere_ratio_half_uncond {E_star a R : ℝ}
    (hE : 0 < E_star) (ha : 0 < a) (hR : 0 < R) :
    let U_gag_sphere := (E_star * a ^ 5 / (20 * R ^ 2)) *
      ∫ t in (0 : ℝ)..1, t * (1 + t) * ellipticE (4 * t / (1 + t) ^ 2)
    let U_rough_sphere := 4 * E_star * a ^ 5 / (45 * R ^ 2)
    U_gag_sphere = 2 * E_star * a ^ 5 / (45 * R ^ 2) ∧
      U_gag_sphere / U_rough_sphere = 1 / 2 := by
  intro U_gag_sphere U_rough_sphere
  have h1 : U_gag_sphere = 2 * E_star * a ^ 5 / (45 * R ^ 2) := by
    dsimp only [U_gag_sphere]
    rw [integral_sphere_landen]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  dsimp only [U_rough_sphere]
  field_simp [ne_of_gt hE, ne_of_gt ha, ne_of_gt hR]
  ring

end AdhesionContactLaw
