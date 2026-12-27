-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.LayerMultipliers
public import AdhesionContactLaw.Proofs.AnisoGreenAndSlab
@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw

/-! # Isotropic stiffness from the plane-strain Airy modes
Orient each horizontal Fourier mode along the first axis. The scaled depth
is z, and the top unit pressure and zero shear fix two of the four Airy
coefficients. The remaining coefficients are a and b. The stress profile
below has value one and derivative zero at the origin. The scaled normal
displacement at the origin is the third derivative there.
The input at the end of this module specifies the Fourier reduction,
independently of the formulas for the two stiffness multipliers. -/

noncomputable def airy (a b z : ℝ) :=
  cosh z + a * (z * cosh z - sinh z) + b * z * sinh z
noncomputable def airyD (a b z : ℝ) :=
  sinh z + a * z * sinh z + b * (sinh z + z * cosh z)
noncomputable def airyDD (a b z : ℝ) :=
  cosh z + a * (sinh z + z * cosh z) + b * (2 * cosh z + z * sinh z)
noncomputable def airyDDD (a b z : ℝ) :=
  sinh z + a * (2 * cosh z + z * sinh z) + b * (3 * sinh z + z * cosh z)

theorem airy_mode (a b z : ℝ) :
    airy a b 0 = 1 ∧ airyD a b 0 = 0 ∧ airyDDD a b 0 = 2 * a ∧
    HasDerivAt (airy a b) (airyD a b z) z ∧
    HasDerivAt (airyD a b) (airyDD a b z) z ∧
    HasDerivAt (airyDD a b) (airyDDD a b z) z ∧
    HasDerivAt (airyDDD a b) (2 * airyDD a b z - airy a b z) z := by
  have c := Real.hasDerivAt_cosh z
  have s := Real.hasDerivAt_sinh z
  have xc := (hasDerivAt_id' z).fun_mul c
  have xs := (hasDerivAt_id' z).fun_mul s
  refine ⟨by simp [airy], by simp [airyD], by simp [airyDDD]; ring, ?_, ?_, ?_, ?_⟩
  · unfold airy airyD
    convert (c.add ((xc.sub s).const_mul a)).add (xs.const_mul b) using 1
    · funext t; simp [Pi.add_apply, Pi.sub_apply]; ring
    · ring
  · unfold airyD airyDD
    convert (s.add (xs.const_mul a)).add ((s.add xc).const_mul b) using 1
    · funext t; simp [Pi.add_apply]; ring
    · ring
  · unfold airyDD airyDDD
    convert (c.add ((s.add xc).const_mul a)).add (((c.const_mul 2).add xs).const_mul b) using 1
    <;> first | ring | (funext t; simp [Pi.add_apply]; ring)
  · unfold airyDDD airyDD airy
    convert (s.add (((c.const_mul 2).add xs).const_mul a)).add (((s.const_mul 3).add xc).const_mul b) using 1
    <;> first | ring | (funext t; simp [Pi.add_apply]; ring)

/-- The frictionless base has zero shear and zero normal displacement. -/
theorem frictionless_from_airy {a b ξ : ℝ} (hξ : 0 < ξ)
    (hs : airyD a b ξ = 0) (hw : airyDDD a b ξ = 0) :
    2 / airyDDD a b 0 = Phi_fric ξ := by
  unfold airyD at hs
  unfold airyDDD at hw
  have hh := Real.cosh_sq_sub_sinh_sq ξ
  have ha : a * (sinh ξ * cosh ξ + ξ) = sinh ξ ^ 2 := by
    linear_combination -(sinh ξ) * hs + (ξ * cosh ξ + sinh ξ) / 2 * (hw - hs) - a * ξ * hh
  have hp := Real.sinh_pos_iff.mpr hξ
  have hn : a ≠ 0 := by intro h; rw [h, zero_mul] at ha; nlinarith
  rw [(airy_mode a b ξ).2.2.1]
  unfold Phi_fric
  rw [Real.sinh_two_mul]
  field_simp
  <;> linarith

/-- At a bonded base both displacement components vanish. Multiplication
by 4(1-ν) clears the denominators, with κ = 3 - 4ν. -/
theorem bonded_from_airy {a b ξ κ : ℝ} (hξ : 0 < ξ) (hκ : 1 ≤ κ)
    (hx : (κ + 1) * airyDD a b ξ + (3 - κ) * airy a b ξ = 0)
    (hz : (κ + 1) * airyDDD a b ξ - (κ + 5) * airyD a b ξ = 0) :
    2 / airyDDD a b 0 = Phi_bond κ ξ := by
  unfold airyDD airy at hx
  unfold airyDDD airyD at hz
  have hh := Real.cosh_sq_sub_sinh_sq ξ
  have hclear : a * (κ * cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) =
      κ * sinh (2 * ξ) - 2 * ξ := by
    rw [Real.cosh_two_mul, Real.sinh_two_mul]
    linear_combination
      -(-2 * ξ * cosh ξ + (κ - 1) * sinh ξ) / 4 * hx +
      (2 * ξ * sinh ξ + (κ + 1) * cosh ξ) / 4 * hz +
      (a * (-(κ ^ 2 + 1) / 2 - 2 * ξ ^ 2) - 2 * ξ) * hh
  have hp := bond_denom_pos hκ hξ
  have hn : a ≠ 0 := by intro h; rw [h, zero_mul] at hclear; linarith
  rw [(airy_mode a b ξ).2.2.1]
  unfold Phi_bond
  field_simp
  <;> linarith
/-- The Fourier reduction with an unspecified bottom condition. J is
the physical strain energy of the given trace. For each nonzero frequency
the normal stiffness is obtained from the top displacement under unit
pressure. Only the boundary equations distinguish the two backings.
This is a modal reduction input, not a construction of the elasticity PDE. -/
def AiryReduction (F : R2 → ℂ) (J E H : ℝ) (bottom : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ a b : ℝ → ℝ, (∀ ξ > 0, bottom (a ξ) (b ξ) ξ) ∧
    let c := fun ξ => 2 / airyDDD (a ξ) (b ξ) 0
    Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * c (‖q‖ * H) * ‖F q‖ ^ 2) volume ∧
    J = U_el_layer E c H F

theorem energy_from_mode {F : R2 → ℂ} {J E H : ℝ} {B : ℝ → ℝ → ℝ → Prop}
    {Φ : ℝ → ℝ} (hH : 0 < H) (R : AiryReduction F J E H B)
    (solve : ∀ a b ξ, 0 < ξ → B a b ξ → 2 / airyDDD a b 0 = Φ ξ) :
    J = U_el_layer E Φ H F := by
  obtain ⟨a,b,hb,_,he⟩ := R
  rw [he]
  unfold U_el_layer
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ q : R2 ∂volume, q ≠ 0 from ae_iff.mpr (by simp)] with q hq
  have hξ := mul_pos (norm_pos_iff.mpr hq) hH
  rw [solve _ _ _ hξ (hb _ hξ)]

theorem layer_fric_energy {F : R2 → ℂ} {J E H : ℝ} (hH : 0 < H)
    (R : AiryReduction F J E H (fun a b ξ => airyD a b ξ = 0 ∧ airyDDD a b ξ = 0)) :
    J = U_el_layer E Phi_fric H F :=
  energy_from_mode hH R fun _ _ _ hx h => frictionless_from_airy hx h.1 h.2

theorem layer_bond_energy {F : R2 → ℂ} {J E H κ : ℝ} (hH : 0 < H) (hκ : 1 ≤ κ)
    (R : AiryReduction F J E H (fun a b ξ =>
      (κ + 1) * airyDD a b ξ + (3 - κ) * airy a b ξ = 0 ∧
      (κ + 1) * airyDDD a b ξ - (κ + 5) * airyD a b ξ = 0)) :
    J = U_el_layer E (Phi_bond κ) H F :=
  energy_from_mode hH R fun _ _ _ hx h => bonded_from_airy hx hκ h.1 h.2
end AdhesionContactLaw
