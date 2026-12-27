-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.AiryModes
@[expose] public section
open Real
namespace AdhesionContactLaw

private lemma cramer_two {c₁ p₁ q₁ c₂ p₂ q₂ : ℝ}
    (hnum : 0 < c₁ * q₂ - c₂ * q₁) (hdet : 0 < p₂ * q₁ - p₁ * q₂) :
    ∃ a b : ℝ, 0 < a ∧ c₁ + p₁ * a + q₁ * b = 0 ∧ c₂ + p₂ * a + q₂ * b = 0 := by
  have hne : p₂ * q₁ - p₁ * q₂ ≠ 0 := hdet.ne'
  refine ⟨(c₁ * q₂ - c₂ * q₁) / (p₂ * q₁ - p₁ * q₂),
    (c₂ * p₁ - c₁ * p₂) / (p₂ * q₁ - p₁ * q₂), div_pos hnum hdet, ?_, ?_⟩
  · have ha := div_mul_cancel₀ (c₁*q₂-c₂*q₁) hne
    have hb := div_mul_cancel₀ (c₂*p₁-c₁*p₂) hne
    apply mul_right_cancel₀ hne
    linear_combination p₁*ha + q₁*hb
  · have ha := div_mul_cancel₀ (c₁*q₂-c₂*q₁) hne
    have hb := div_mul_cancel₀ (c₂*p₁-c₁*p₂) hne
    apply mul_right_cancel₀ hne
    linear_combination p₂*ha + q₂*hb

theorem frictionless_mode_exists {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ a b : ℝ, 0 < a ∧ airyD a b ξ = 0 ∧ airyDDD a b ξ = 0 := by
  have hS : 0 < sinh ξ := sinh_pos_of_pos hξ
  have hC : 0 < cosh ξ := Real.cosh_pos ξ
  have hcs := Real.cosh_sq_sub_sinh_sq ξ
  have hnum_eq :
      sinh ξ * (3 * sinh ξ + ξ * cosh ξ) - sinh ξ * (sinh ξ + ξ * cosh ξ) =
        2 * sinh ξ ^ 2 := by
    ring
  have hdet_eq :
      (2 * cosh ξ + ξ * sinh ξ) * (sinh ξ + ξ * cosh ξ) -
        (ξ * sinh ξ) * (3 * sinh ξ + ξ * cosh ξ) =
        2 * (sinh ξ * cosh ξ + ξ) := by
    linear_combination (2 * ξ) * hcs
  have hnum : 0 < sinh ξ * (3 * sinh ξ + ξ * cosh ξ) - sinh ξ * (sinh ξ + ξ * cosh ξ) := by
    rw [hnum_eq]
    exact mul_pos (by norm_num) (pow_pos hS 2)
  have hdet :
      0 < (2 * cosh ξ + ξ * sinh ξ) * (sinh ξ + ξ * cosh ξ) -
        (ξ * sinh ξ) * (3 * sinh ξ + ξ * cosh ξ) := by
    rw [hdet_eq]
    exact mul_pos (by norm_num) (add_pos (mul_pos hS hC) hξ)
  obtain ⟨a, b, ha, h1, h2⟩ := cramer_two hnum hdet
  refine ⟨a, b, ha, ?_, ?_⟩
  · have heq : airyD a b ξ = sinh ξ + (ξ * sinh ξ) * a + (sinh ξ + ξ * cosh ξ) * b := by
      unfold airyD
      ring
    rw [heq]
    exact h1
  · have heq :
        airyDDD a b ξ =
          sinh ξ + (2 * cosh ξ + ξ * sinh ξ) * a + (3 * sinh ξ + ξ * cosh ξ) * b := by
      unfold airyDDD
      ring
    rw [heq]
    exact h2

theorem bonded_mode_exists {ξ κ : ℝ} (hξ : 0 < ξ) (hκ : 1 ≤ κ) :
    ∃ a b : ℝ, 0 < a ∧
      (κ + 1) * airyDD a b ξ + (3 - κ) * airy a b ξ = 0 ∧
      (κ + 1) * airyDDD a b ξ - (κ + 5) * airyD a b ξ = 0 := by
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hcs := Real.cosh_sq_sub_sinh_sq ξ
  have hnum_eq :
      (4 * cosh ξ) * (2 * (κ - 1) * sinh ξ - 4 * ξ * cosh ξ) -
        (-4 * sinh ξ) * (2 * (κ + 1) * cosh ξ + 4 * ξ * sinh ξ) =
        8 * (κ * sinh (2 * ξ) - 2 * ξ) := by
    rw [Real.sinh_two_mul]
    linear_combination (-16 * ξ) * hcs
  have hdet_eq :
      (2 * (κ + 1) * cosh ξ - 4 * ξ * sinh ξ) * (2 * (κ + 1) * cosh ξ + 4 * ξ * sinh ξ) -
        (2 * (κ - 1) * sinh ξ + 4 * ξ * cosh ξ) * (2 * (κ - 1) * sinh ξ - 4 * ξ * cosh ξ) =
        8 * (κ * cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) := by
    rw [Real.cosh_two_mul]
    linear_combination (4 * κ ^ 2 + 4 + 16 * ξ ^ 2) * hcs
  have hnum :
      0 < (4 * cosh ξ) * (2 * (κ - 1) * sinh ξ - 4 * ξ * cosh ξ) -
        (-4 * sinh ξ) * (2 * (κ + 1) * cosh ξ + 4 * ξ * sinh ξ) := by
    rw [hnum_eq]
    exact mul_pos (by norm_num) (bond_denom_pos hκ hξ)
  have hdet :
      0 < (2 * (κ + 1) * cosh ξ - 4 * ξ * sinh ξ) * (2 * (κ + 1) * cosh ξ + 4 * ξ * sinh ξ) -
        (2 * (κ - 1) * sinh ξ + 4 * ξ * cosh ξ) * (2 * (κ - 1) * sinh ξ - 4 * ξ * cosh ξ) := by
    rw [hdet_eq]
    have h1 : 0 < κ * cosh (2 * ξ) := mul_pos hκ0 (Real.cosh_pos (2 * ξ))
    have h2 : 0 < 2 * ξ ^ 2 := mul_pos (by norm_num) (pow_pos hξ 2)
    have h3 : 0 < (κ ^ 2 + 1) / 2 :=
      div_pos (add_pos (pow_pos hκ0 2) zero_lt_one) (by norm_num)
    exact mul_pos (by norm_num) (add_pos (add_pos h1 h2) h3)
  obtain ⟨a, b, ha, eq1, eq2⟩ := cramer_two hnum hdet
  refine ⟨a, b, ha, ?_, ?_⟩
  · have heq :
        (κ + 1) * airyDD a b ξ + (3 - κ) * airy a b ξ =
          (4 * cosh ξ) + (2 * (κ - 1) * sinh ξ + 4 * ξ * cosh ξ) * a +
            (2 * (κ + 1) * cosh ξ + 4 * ξ * sinh ξ) * b := by
      unfold airyDD airy
      ring
    rw [heq]
    exact eq1
  · have heq :
        (κ + 1) * airyDDD a b ξ - (κ + 5) * airyD a b ξ =
          (-4 * sinh ξ) + (2 * (κ + 1) * cosh ξ - 4 * ξ * sinh ξ) * a +
            (2 * (κ - 1) * sinh ξ - 4 * ξ * cosh ξ) * b := by
      unfold airyDDD airyD
      ring
    rw [heq]
    exact eq2

end AdhesionContactLaw
