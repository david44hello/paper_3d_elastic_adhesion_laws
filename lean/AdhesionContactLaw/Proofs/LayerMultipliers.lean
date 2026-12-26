module

public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open MeasureTheory Real

namespace AdhesionContactLaw

/-! ### Exact Closed-Form Analysis of Finite-Thickness Layer Stiffness Multipliers (Theorem 6b) -/

/-- Auxiliary hyperbolic inequality: `x < sinh x` for all `x > 0`. -/
lemma lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have h0 : (0 : ℝ) < x := hx
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh t - 1) t := by
    intro t _
    exact (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) x, 0 < Real.cosh t - 1 := by
    intro t ht
    have h1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr (ne_of_gt ht.1)
    linarith
  have hcont : ContinuousOn (fun s => Real.sinh s - s) (Set.Icc 0 x) := by
    exact (Real.continuous_sinh.sub continuous_id).continuousOn
  have hstrict : StrictMonoOn (fun s => Real.sinh s - s) (Set.Icc 0 x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact hpos t ht)
  have hlt := hstrict (Set.left_mem_Icc.mpr (le_of_lt h0)) (Set.right_mem_Icc.mpr (le_of_lt h0)) h0
  simp only [Real.sinh_zero, sub_self] at hlt
  linarith

/-- For all `ξ > 0`, `sinh ξ > 0`. -/
lemma sinh_pos_of_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < Real.sinh ξ := by
  have := lt_sinh_of_pos hξ
  linarith

/-- For all `κ ≥ 1` and `ξ > 0`, the denominator `κ * sinh(2ξ) - 2ξ` of `Phi_bond` is strictly positive. -/
lemma bond_denom_pos {κ ξ : ℝ} (hκ : 1 ≤ κ) (hξ : 0 < ξ) :
    0 < κ * Real.sinh (2 * ξ) - 2 * ξ := by
  have h2ξ : 0 < 2 * ξ := by linarith
  have hs : 2 * ξ < Real.sinh (2 * ξ) := lt_sinh_of_pos h2ξ
  have hs_pos : 0 < Real.sinh (2 * ξ) := by linarith
  nlinarith

/-- Exact hyperbolic identity: `Phi_fric ξ > 1` for all `ξ > 0`. -/
theorem Phi_fric_gt_one {ξ : ℝ} (hξ : 0 < ξ) : 1 < Phi_fric ξ := by
  unfold Phi_fric
  have hs : 0 < Real.sinh ξ := sinh_pos_of_pos hξ
  have hd : 0 < 2 * Real.sinh ξ ^ 2 := by positivity
  rw [one_lt_div hd]
  have hdouble : Real.sinh (2 * ξ) = 2 * Real.sinh ξ * Real.cosh ξ := Real.sinh_two_mul ξ
  have hcs : Real.sinh ξ < Real.cosh ξ := Real.sinh_lt_cosh ξ
  rw [hdouble]
  nlinarith

/-- Exact closed-form derivative of the frictionless layer stiffness multiplier (Theorem 6b, eq. (6.2)):
`Phi_fric'(ξ) = -2 ξ cosh(ξ) / sinh(ξ)^3` for all `ξ > 0`. -/
theorem hasDerivAt_Phi_fric {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt Phi_fric (-(2 * ξ * Real.cosh ξ) / Real.sinh ξ ^ 3) ξ := by
  unfold Phi_fric
  have hs : Real.sinh ξ ≠ 0 := ne_of_gt (sinh_pos_of_pos hξ)
  have hnum : HasDerivAt (fun x => Real.sinh (2 * x) + 2 * x)
      (Real.cosh (2 * ξ) * 2 + 2) ξ := by
    have h1 : HasDerivAt (fun x => 2 * x) 2 ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (2 : ℝ)
    exact (h1.sinh).add h1
  have hden : HasDerivAt (fun x => 2 * Real.sinh x ^ 2)
      (2 * (2 * Real.sinh ξ * Real.cosh ξ)) ξ := by
    have h1 : HasDerivAt (fun x => Real.sinh x ^ 2) (2 * Real.sinh ξ ^ (2 - 1) * Real.cosh ξ) ξ :=
      (Real.hasDerivAt_sinh ξ).pow 2
    simpa [pow_one] using h1.const_mul (2 : ℝ)
  have hd_ne : 2 * Real.sinh ξ ^ 2 ≠ 0 := by positivity
  have hq := hnum.div hden hd_ne
  convert hq using 1
  have hsinh2 : Real.sinh (2 * ξ) = 2 * Real.sinh ξ * Real.cosh ξ := Real.sinh_two_mul ξ
  have hcosh2 : Real.cosh (2 * ξ) = Real.cosh ξ ^ 2 + Real.sinh ξ ^ 2 := by
    rw [two_mul, Real.cosh_add]
    ring
  have hsq : Real.cosh ξ ^ 2 - Real.sinh ξ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ξ
  field_simp [hs]
  rw [hsinh2, hcosh2]
  linear_combination Real.sinh ξ * hsq

/-- Strict negativity of `Phi_fric'(ξ)` for all `ξ > 0` (Theorem 6b). -/
theorem Phi_fric_deriv_neg {ξ : ℝ} (hξ : 0 < ξ) :
    deriv Phi_fric ξ < 0 := by
  rw [(hasDerivAt_Phi_fric hξ).deriv]
  have hs : 0 < Real.sinh ξ := sinh_pos_of_pos hξ
  have hc : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have hnum : 0 < 2 * ξ * Real.cosh ξ := by positivity
  have hden : 0 < Real.sinh ξ ^ 3 := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- Exact hyperbolic inequality: `Phi_bond κ ξ > 1` for all `κ ≥ 1` and `ξ > 0`. -/
theorem Phi_bond_gt_one {κ ξ : ℝ} (hκ : 1 ≤ κ) (hξ : 0 < ξ) :
    1 < Phi_bond κ ξ := by
  unfold Phi_bond
  have hd : 0 < κ * Real.sinh (2 * ξ) - 2 * ξ := bond_denom_pos hκ hξ
  rw [one_lt_div hd]
  have hcs : Real.sinh (2 * ξ) < Real.cosh (2 * ξ) := Real.sinh_lt_cosh (2 * ξ)
  nlinarith

/-- Exact closed-form derivative of the bonded layer stiffness multiplier (Theorem 6b, eq. (6.2)):
`Phi_bond'(κ, ξ) = -((κ cosh(2ξ) + 1) * (κ^2 - 1 + 4 ξ^2)) / (κ sinh(2ξ) - 2ξ)^2`
for all `κ ≥ 1` and `ξ > 0`. -/
theorem hasDerivAt_Phi_bond {κ ξ : ℝ} (hκ : 1 ≤ κ) (hξ : 0 < ξ) :
    HasDerivAt (Phi_bond κ)
      (-((κ * Real.cosh (2 * ξ) + 1) * (κ ^ 2 - 1 + 4 * ξ ^ 2)) /
        (κ * Real.sinh (2 * ξ) - 2 * ξ) ^ 2) ξ := by
  unfold Phi_bond
  have hd_ne : κ * Real.sinh (2 * ξ) - 2 * ξ ≠ 0 := ne_of_gt (bond_denom_pos hκ hξ)
  have h2x : HasDerivAt (fun x => 2 * x) 2 ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (2 : ℝ)
  have hnum : HasDerivAt (fun x => κ * Real.cosh (2 * x) + 2 * x ^ 2 + (κ ^ 2 + 1) / 2)
      (κ * (Real.sinh (2 * ξ) * 2) + 2 * (2 * ξ) + 0) ξ := by
    have hc : HasDerivAt (fun x => κ * Real.cosh (2 * x)) (κ * (Real.sinh (2 * ξ) * 2)) ξ :=
      (h2x.cosh).const_mul κ
    have hsq : HasDerivAt (fun x => 2 * x ^ 2) (2 * (2 * ξ)) ξ := by
      simpa [pow_one] using ((hasDerivAt_id ξ).pow 2).const_mul (2 : ℝ)
    exact (hc.add hsq).add (hasDerivAt_const ξ _)
  have hden : HasDerivAt (fun x => κ * Real.sinh (2 * x) - 2 * x)
      (κ * (Real.cosh (2 * ξ) * 2) - 2) ξ := by
    exact ((h2x.sinh).const_mul κ).sub h2x
  have hq := hnum.div hden hd_ne
  convert hq using 1
  have hcs2 : Real.cosh (2 * ξ) ^ 2 - Real.sinh (2 * ξ) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (2 * ξ)
  field_simp [hd_ne]
  nlinarith [hcs2]

/-- Strict negativity of `Phi_bond'(κ, ξ)` for all `κ ≥ 1` (covering `κ ∈ [1, 7)`) and `ξ > 0`. -/
theorem Phi_bond_deriv_neg {κ ξ : ℝ} (hκ : 1 ≤ κ) (hξ : 0 < ξ) :
    deriv (Phi_bond κ) ξ < 0 := by
  rw [(hasDerivAt_Phi_bond hκ hξ).deriv]
  have hc : 0 < Real.cosh (2 * ξ) := Real.cosh_pos (2 * ξ)
  have h1 : 0 < κ * Real.cosh (2 * ξ) + 1 := by nlinarith
  have h2 : 0 < κ ^ 2 - 1 + 4 * ξ ^ 2 := by nlinarith
  have hd : 0 < (κ * Real.sinh (2 * ξ) - 2 * ξ) ^ 2 := sq_pos_of_pos (bond_denom_pos hκ hξ)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos h1 h2)) hd

/-- Incompressible bonded elastomer limit (`ν = 1/2`, `κ = 1`):
`Phi_bond 1 ξ = (cosh(ξ)^2 + ξ^2) / (sinh(ξ) cosh(ξ) - ξ)`. -/
theorem Phi_bond_incompressible {ξ : ℝ} (hξ : 0 < ξ) :
    Phi_bond 1 ξ = (Real.cosh ξ ^ 2 + ξ ^ 2) / (Real.sinh ξ * Real.cosh ξ - ξ) := by
  unfold Phi_bond
  have hd1 : Real.sinh (2 * ξ) - 2 * ξ ≠ 0 := by
    have := bond_denom_pos (le_refl (1 : ℝ)) hξ
    linarith
  have hsinh2 : Real.sinh (2 * ξ) = 2 * Real.sinh ξ * Real.cosh ξ := Real.sinh_two_mul ξ
  have hcosh2 : Real.cosh (2 * ξ) = 2 * Real.cosh ξ ^ 2 - 1 := by
    have h1 : Real.cosh (2 * ξ) = Real.cosh ξ ^ 2 + Real.sinh ξ ^ 2 := by
      rw [two_mul, Real.cosh_add]; ring
    have h2 : Real.cosh ξ ^ 2 - Real.sinh ξ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ξ
    linarith
  have hd2 : Real.sinh ξ * Real.cosh ξ - ξ ≠ 0 := by
    intro h
    apply hd1
    rw [hsinh2]
    linarith
  rw [hsinh2, hcosh2]
  field_simp [hd2]
  ring

/-- Incompressible bonded elastomer limit derivative (`κ = 1`):
`deriv (Phi_bond 1) ξ = -2 ξ^2 cosh(ξ)^2 / (sinh(ξ) cosh(ξ) - ξ)^2 < 0`. -/
theorem Phi_bond_incompressible_deriv {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (Phi_bond 1) ξ = -(2 * ξ ^ 2 * Real.cosh ξ ^ 2) / (Real.sinh ξ * Real.cosh ξ - ξ) ^ 2 ∧
      deriv (Phi_bond 1) ξ < 0 := by
  have hneg := Phi_bond_deriv_neg (le_refl (1 : ℝ)) hξ
  refine ⟨?_, hneg⟩
  rw [(hasDerivAt_Phi_bond (le_refl (1 : ℝ)) hξ).deriv]
  have hd1 : 1 * Real.sinh (2 * ξ) - 2 * ξ ≠ 0 := ne_of_gt (bond_denom_pos (le_refl (1 : ℝ)) hξ)
  have hsinh2 : Real.sinh (2 * ξ) = 2 * Real.sinh ξ * Real.cosh ξ := Real.sinh_two_mul ξ
  have hcosh2 : Real.cosh (2 * ξ) = 2 * Real.cosh ξ ^ 2 - 1 := by
    have h1 : Real.cosh (2 * ξ) = Real.cosh ξ ^ 2 + Real.sinh ξ ^ 2 := by
      rw [two_mul, Real.cosh_add]; ring
    have h2 : Real.cosh ξ ^ 2 - Real.sinh ξ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ξ
    linarith
  have hd2 : Real.sinh ξ * Real.cosh ξ - ξ ≠ 0 := by
    intro h
    apply hd1
    rw [hsinh2]; linarith
  rw [hsinh2, hcosh2]
  field_simp [hd2]
  ring

/-- Auxiliary cubic lower bound: `x + x^3 / 6 ≤ sinh x` for all `x ≥ 0`. -/
lemma cubic_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x + x ^ 3 / 6 ≤ Real.sinh x := by
  -- First prove 1 + t^2 / 2 ≤ cosh t for all t ≥ 0
  have hcosh : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ Real.cosh t := by
    intro t ht
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun r => Real.cosh r - (1 + r ^ 2 / 2)) (Real.sinh s - s) s := by
      intro s _
      have h1 := Real.hasDerivAt_cosh s
      have h2 : HasDerivAt (fun r : ℝ => 1 + r ^ 2 / 2) s s := by
        have hp : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (2 * s ^ (2 - 1) / 2) s :=
          (hasDerivAt_pow 2 s).div_const 2
        convert (hasDerivAt_const s (1 : ℝ)).add hp using 1
        ring
      exact h1.sub h2
    have hmono : MonotoneOn (fun r => Real.cosh r - (1 + r ^ 2 / 2)) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact (Real.continuous_cosh.sub (continuous_const.add ((continuous_pow 2).div_const 2))).continuousOn
      · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv s (Set.Ioo_subset_Icc_self hs)).deriv]
        exact le_of_lt (sub_pos.mpr (lt_sinh_of_pos hs.1))
    have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, sub_self] at h0
    linarith
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun r => Real.sinh r - (r + r ^ 3 / 6)) (Real.cosh s - (1 + s ^ 2 / 2)) s := by
    intro s _
    have h1 := Real.hasDerivAt_sinh s
    have h2 : HasDerivAt (fun r : ℝ => r + r ^ 3 / 6) (1 + s ^ 2 / 2) s := by
      have hp : HasDerivAt (fun r : ℝ => r ^ 3 / 6) (3 * s ^ (3 - 1) / 6) s :=
        (hasDerivAt_pow 3 s).div_const 6
      have hadd : HasDerivAt (fun r : ℝ => r + r ^ 3 / 6) (1 + 3 * s ^ (3 - 1) / 6) s :=
        (hasDerivAt_id s).add hp
      convert hadd using 1
      norm_num
      ring
    exact h1.sub h2
  have hmono : MonotoneOn (fun r => Real.sinh r - (r + r ^ 3 / 6)) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact (Real.continuous_sinh.sub (continuous_id.add ((continuous_pow 3).div_const 6))).continuousOn
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s (Set.Ioo_subset_Icc_self hs)).deriv]
      exact sub_nonneg.mpr (hcosh s (le_of_lt hs.1))
  have h0 := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_self] at h0
  linarith

/-- `Phi_fric` is strictly antitone (hence antitone) on `(0, ∞)` (proved directly from `Phi_fric_deriv_neg`). -/
theorem antitoneOn_Phi_fric : AntitoneOn Phi_fric (Set.Ioi (0 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
  · exact fun ξ hξ => (hasDerivAt_Phi_fric hξ).continuousAt.continuousWithinAt
  · exact fun ξ hξ => (hasDerivAt_Phi_fric (interior_subset hξ)).differentiableAt.differentiableWithinAt
  · intro ξ hξ
    exact le_of_lt (Phi_fric_deriv_neg (interior_subset hξ))

/-- `Phi_bond κ` is antitone on `(0, ∞)` for every `κ ≥ 1` (proved directly from `Phi_bond_deriv_neg`). -/
theorem antitoneOn_Phi_bond {κ : ℝ} (hκ : 1 ≤ κ) : AntitoneOn (Phi_bond κ) (Set.Ioi (0 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
  · exact fun ξ hξ => (hasDerivAt_Phi_bond hκ hξ).continuousAt.continuousWithinAt
  · exact fun ξ hξ => (hasDerivAt_Phi_bond hκ (interior_subset hξ)).differentiableAt.differentiableWithinAt
  · intro ξ hξ
    exact le_of_lt (Phi_bond_deriv_neg hκ (interior_subset hξ))

/-- Uniform relative derivative bound for `Phi_fric` (Theorem 6b Step 4):
for every `ξ > 0`, `|ξ * deriv Phi_fric ξ| ≤ 2 * Phi_fric ξ`. -/
theorem Phi_fric_mul_deriv_bound {ξ : ℝ} (hξ : 0 < ξ) :
    |ξ * deriv Phi_fric ξ| ≤ 2 * Phi_fric ξ := by
  have hneg : deriv Phi_fric ξ < 0 := Phi_fric_deriv_neg hξ
  rw [abs_of_neg (mul_neg_of_pos_of_neg hξ hneg)]
  rw [(hasDerivAt_Phi_fric hξ).deriv]
  unfold Phi_fric
  have hs : 0 < Real.sinh ξ := sinh_pos_of_pos hξ
  have hc : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have hlt : ξ < Real.sinh ξ := lt_sinh_of_pos hξ
  have hsinh2 : Real.sinh (2 * ξ) = 2 * Real.sinh ξ * Real.cosh ξ := Real.sinh_two_mul ξ
  have hden : 0 < Real.sinh ξ ^ 3 := pow_pos hs 3
  have hrew1 : -(ξ * (-(2 * ξ * Real.cosh ξ) / Real.sinh ξ ^ 3)) =
      (2 * ξ ^ 2 * Real.cosh ξ) / Real.sinh ξ ^ 3 := by ring
  have hrew2 : 2 * ((Real.sinh (2 * ξ) + 2 * ξ) / (2 * Real.sinh ξ ^ 2)) =
      (2 * Real.sinh ξ ^ 2 * Real.cosh ξ + 2 * ξ * Real.sinh ξ) / Real.sinh ξ ^ 3 := by
    rw [hsinh2]
    field_simp [ne_of_gt hs]
  rw [hrew1, hrew2]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  have hsq : ξ ^ 2 < Real.sinh ξ ^ 2 := by nlinarith
  nlinarith

/-- Uniform relative derivative bound for `Phi_bond κ` (Theorem 6b Step 4):
for every `κ ≥ 1` and `ξ > 0`, `|ξ * deriv (Phi_bond κ) ξ| ≤ (κ + 3) * Phi_bond κ ξ`. -/
theorem Phi_bond_mul_deriv_bound {κ ξ : ℝ} (hκ : 1 ≤ κ) (hξ : 0 < ξ) :
    |ξ * deriv (Phi_bond κ) ξ| ≤ (κ + 3) * Phi_bond κ ξ := by
  have hneg : deriv (Phi_bond κ) ξ < 0 := Phi_bond_deriv_neg hκ hξ
  rw [abs_of_neg (mul_neg_of_pos_of_neg hξ hneg)]
  rw [(hasDerivAt_Phi_bond hκ hξ).deriv]
  unfold Phi_bond
  have hd : 0 < κ * Real.sinh (2 * ξ) - 2 * ξ := bond_denom_pos hκ hξ
  have h2ξ : 0 < 2 * ξ := by linarith
  have hcub : 2 * ξ + (2 * ξ) ^ 3 / 6 ≤ Real.sinh (2 * ξ) := cubic_le_sinh_of_nonneg (le_of_lt h2ξ)
  have hsinh_gt : 2 * ξ < Real.sinh (2 * ξ) := lt_sinh_of_pos h2ξ
  have hden_lb : 2 * (κ - 1) * ξ + (4 / 3) * ξ ^ 3 ≤ κ * Real.sinh (2 * ξ) - 2 * ξ := by
    have h1 : (κ - 1) * (2 * ξ) ≤ (κ - 1) * Real.sinh (2 * ξ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hsinh_gt) (by linarith)
    linarith
  have hc : 0 < Real.cosh (2 * ξ) := Real.cosh_pos (2 * ξ)
  have hA_pos : 0 < κ * Real.cosh (2 * ξ) + 1 := by nlinarith
  have hN_ge_A : κ * Real.cosh (2 * ξ) + 1 ≤ κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2 := by
    nlinarith
  have hrew1 : -(ξ * (-((κ * Real.cosh (2 * ξ) + 1) * (κ ^ 2 - 1 + 4 * ξ ^ 2)) /
      (κ * Real.sinh (2 * ξ) - 2 * ξ) ^ 2)) =
      (ξ * (κ * Real.cosh (2 * ξ) + 1) * (κ ^ 2 - 1 + 4 * ξ ^ 2)) /
      (κ * Real.sinh (2 * ξ) - 2 * ξ) ^ 2 := by ring
  have hrew2 : (κ + 3) * ((κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) /
      (κ * Real.sinh (2 * ξ) - 2 * ξ)) =
      ((κ + 3) * (κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) *
        (κ * Real.sinh (2 * ξ) - 2 * ξ)) /
      (κ * Real.sinh (2 * ξ) - 2 * ξ) ^ 2 := by
    field_simp [ne_of_gt hd]
  rw [hrew1, hrew2]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hlin : ξ * (κ ^ 2 - 1 + 4 * ξ ^ 2) ≤ (κ + 3) * (2 * (κ - 1) * ξ + (4 / 3) * ξ ^ 3) := by
    have hterm1 : ξ * (κ ^ 2 - 1) ≤ (κ + 3) * (2 * (κ - 1) * ξ) := by
      have hfac : (κ + 3) * (2 * (κ - 1) * ξ) - ξ * (κ ^ 2 - 1) =
          ξ * (κ - 1) * (κ + 5) := by ring
      have hnn : 0 ≤ ξ * (κ - 1) * (κ + 5) :=
        mul_nonneg (mul_nonneg (le_of_lt hξ) (by linarith)) (by linarith)
      linarith
    have hterm2 : 4 * ξ ^ 3 ≤ (κ + 3) * ((4 / 3) * ξ ^ 3) := by nlinarith [pow_pos hξ 3]
    linarith
  have hstep1 : ξ * (κ ^ 2 - 1 + 4 * ξ ^ 2) ≤ (κ + 3) * (κ * Real.sinh (2 * ξ) - 2 * ξ) :=
    le_trans hlin (mul_le_mul_of_nonneg_left hden_lb (by linarith))
  have hstep2 : ξ * (κ * Real.cosh (2 * ξ) + 1) * (κ ^ 2 - 1 + 4 * ξ ^ 2) ≤
      (κ + 3) * (κ * Real.cosh (2 * ξ) + 1) * (κ * Real.sinh (2 * ξ) - 2 * ξ) := by
    have := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hA_pos)
    linarith
  have hstep3 : (κ + 3) * (κ * Real.cosh (2 * ξ) + 1) * (κ * Real.sinh (2 * ξ) - 2 * ξ) ≤
      (κ + 3) * (κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) *
        (κ * Real.sinh (2 * ξ) - 2 * ξ) := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hd)
    exact mul_le_mul_of_nonneg_left hN_ge_A (by linarith)
  exact le_trans hstep2 hstep3

/-! ### Exact 2D Fourier Dilation Scaling (Theorems 6a and 6b) -/

/-- Exact 2D change-of-variables helper on `R2 = EuclideanSpace ℝ (Fin 2)`:
`∫ q, f (lam⁻¹ • q) = lam^2 * ∫ k, f k` for `lam > 0`. -/
lemma integral_comp_inv_smul_R2 {lam : ℝ} (hlam : 0 < lam) (f : R2 → ℝ) :
    ∫ q : R2, f (lam⁻¹ • q) = lam ^ 2 * ∫ k : R2, f k := by
  have hpos : 0 < lam⁻¹ := inv_pos.mpr hlam
  rw [Measure.integral_comp_smul (μ := (volume : Measure R2)) f lam⁻¹]
  simp only [finrank_euclideanSpace_fin]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hpos 2)), inv_pow, inv_inv, smul_eq_mul]

/-- Exact $\lambda^{-1}$ dilation homogeneity of the 21-constant anisotropic half-space strain energy
(Theorem 6a): if $\gamma$ is positively $0$-homogeneous ($\gamma(\lambda \mathbf{q}) = \gamma(\mathbf{q})$
for all $\lambda > 0$), then $U_{\mathrm{el}}^{\mathrm{aniso}}[u_\lambda] = \lambda^{-1} U_{\mathrm{el}}^{\mathrm{aniso}}[u]$. -/
theorem U_el_aniso_dilate {γ : R2 → ℝ} (hγ_hom : ∀ (lam : ℝ), 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    (u_hat : R2 → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    U_el_aniso γ (fourierDilate lam u_hat) = lam⁻¹ * U_el_aniso γ u_hat := by
  unfold U_el_aniso fourierDilate
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hintegrand : ∀ q : R2,
      (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖(((lam ^ 2 : ℝ) : ℂ)⁻¹) * u_hat (lam⁻¹ • q)‖ ^ 2 =
      lam⁻¹ * lam⁻¹ ^ 2 *
        ((1 / (2 * Real.pi) ^ 2) * (‖lam⁻¹ • q‖ / γ (lam⁻¹ • q)) * ‖u_hat (lam⁻¹ • q)‖ ^ 2) := by
    intro q
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg lam)]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam))]
    rw [hγ_hom lam⁻¹ (inv_pos.mpr hlam) q]
    field_simp [hlam_ne]
  simp_rw [hintegrand]
  rw [integral_const_mul]
  rw [integral_comp_inv_smul_R2 hlam (f := fun k : R2 =>
    (1 / (2 * Real.pi) ^ 2) * (‖k‖ / γ k) * ‖u_hat k‖ ^ 2)]
  field_simp [hlam_ne]

/-- Exact $\lambda^{-1}$ thickness-shifted dilation identity for finite-thickness isotropic elastic layers
(Theorem 6b, Step 1): $U_{\mathrm{el}}^{(H)}[u_\lambda] = \lambda^{-1} U_{\mathrm{el}}^{(\lambda H)}[u]$. -/
theorem U_el_layer_dilate (E_star : ℝ) (Φ : ℝ → ℝ) (H : ℝ) (u_hat : R2 → ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    U_el_layer E_star Φ H (fourierDilate lam u_hat) =
      lam⁻¹ * U_el_layer E_star Φ (lam * H) u_hat := by
  unfold U_el_layer fourierDilate
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hintegrand : ∀ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H) *
        ‖(((lam ^ 2 : ℝ) : ℂ)⁻¹) * u_hat (lam⁻¹ • q)‖ ^ 2 =
      lam⁻¹ * lam⁻¹ ^ 2 *
        ((1 / (2 * Real.pi) ^ 2) * ‖lam⁻¹ • q‖ * Φ (‖lam⁻¹ • q‖ * (lam * H)) *
          ‖u_hat (lam⁻¹ • q)‖ ^ 2) := by
    intro q
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg lam)]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam))]
    have harg : lam⁻¹ * ‖q‖ * (lam * H) = ‖q‖ * H := by field_simp [hlam_ne]
    rw [harg]
    field_simp [hlam_ne]
  simp_rw [hintegrand]
  rw [integral_const_mul]
  rw [integral_comp_inv_smul_R2 hlam (f := fun k : R2 =>
    (1 / (2 * Real.pi) ^ 2) * ‖k‖ * Φ (‖k‖ * (lam * H)) * ‖u_hat k‖ ^ 2)]
  have hfac : E_star / 4 * (lam⁻¹ * lam⁻¹ ^ 2 * (lam ^ 2 *
      ∫ k : R2, 1 / (2 * Real.pi) ^ 2 * ‖k‖ * Φ (‖k‖ * (lam * H)) * ‖u_hat k‖ ^ 2)) =
      lam⁻¹ * (E_star / 4 *
        ∫ k : R2, 1 / (2 * Real.pi) ^ 2 * ‖k‖ * Φ (‖k‖ * (lam * H)) * ‖u_hat k‖ ^ 2) := by
    have h1 : lam⁻¹ * lam⁻¹ ^ 2 * lam ^ 2 = lam⁻¹ := by
      field_simp [hlam_ne]
    calc
      E_star / 4 * (lam⁻¹ * lam⁻¹ ^ 2 * (lam ^ 2 *
          ∫ k : R2, 1 / (2 * Real.pi) ^ 2 * ‖k‖ * Φ (‖k‖ * (lam * H)) * ‖u_hat k‖ ^ 2))
          = (lam⁻¹ * lam⁻¹ ^ 2 * lam ^ 2) * (E_star / 4 *
              ∫ k : R2, 1 / (2 * Real.pi) ^ 2 * ‖k‖ * Φ (‖k‖ * (lam * H)) * ‖u_hat k‖ ^ 2) := by ring
      _ = lam⁻¹ * (E_star / 4 *
              ∫ k : R2, 1 / (2 * Real.pi) ^ 2 * ‖k‖ * Φ (‖k‖ * (lam * H)) * ‖u_hat k‖ ^ 2) := by rw [h1]
  exact hfac

/-- Exact anisotropic-to-isotropic lower bound (Theorem 6a(ii)):
if $0 < \gamma(\mathbf{q}) \le \gamma_{\max}$ for all $\mathbf{q}$, then with $E^*_{\min} = 2/\gamma_{\max}$,
$U_{\mathrm{el}}^{\mathrm{four}}(E^*_{\min}, \hat{u}) \le U_{\mathrm{el}}^{\mathrm{aniso}}(\gamma, \hat{u})$. -/
theorem U_el_aniso_ge_isotropic {γ : R2 → ℝ} {γ_max : ℝ}
    (hγ_pos : ∀ q : R2, 0 < γ q) (hγ_le : ∀ q : R2, γ q ≤ γ_max)
    (u_hat : R2 → ℂ)
    (hint_iso : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖u_hat q‖ ^ 2))
    (hint_aniso : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖u_hat q‖ ^ 2)) :
    U_el_fourier (2 / γ_max) u_hat ≤ U_el_aniso γ u_hat := by
  unfold U_el_fourier U_el_aniso
  have hγ_max_pos : 0 < γ_max := lt_of_lt_of_le (hγ_pos 0) (hγ_le 0)
  have hconst : (2 / γ_max) / 4 = (1 / 2) * γ_max⁻¹ := by ring
  rw [hconst, mul_assoc, ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono (hint_iso.const_mul γ_max⁻¹) hint_aniso
  intro q
  have h1 : γ_max⁻¹ ≤ (γ q)⁻¹ := inv_anti₀ (hγ_pos q) (hγ_le q)
  have hnn : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖u_hat q‖ ^ 2 := by positivity
  calc
    γ_max⁻¹ * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖u_hat q‖ ^ 2)
        ≤ (γ q)⁻¹ * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖u_hat q‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hnn
    _ = (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖u_hat q‖ ^ 2 := by ring

end AdhesionContactLaw
