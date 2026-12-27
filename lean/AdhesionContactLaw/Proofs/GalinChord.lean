-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinWork
public import AdhesionContactLaw.Defs.EllipseLoad

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

namespace Galin

theorem load_zero (a b c d : ℝ) : load a b 0 c d = galinPressure a b c d := by
  funext x
  by_cases h : (x 0/a)^2 + (x 1/b)^2 < 1
  · simp [load,disk,galinPressure,galinMuPlus,galinMuMinus,h]
    ring_nf
    simp
  · simp [load,disk,galinPressure,galinMuPlus,galinMuMinus,h]

private theorem segment {R : ℝ} (hR : 0 < R) (A B C : ℝ) :
    let f := (Ioo (-R) R).indicator (fun v =>
      A * (√(R^2-v^2))⁻¹ + B * (v / √(R^2-v^2)) + C * (v^2/√(R^2-v^2)))
    Integrable f volume ∧ (∫ v, f v) = Real.pi * (A + C*R^2/2) := by
  intro f
  have hi := integrableOn_inv_sqrt_semicircle hR
  have h1 : IntegrableOn (fun v : ℝ => v / √(R^2-v^2)) (Ioo (-R) R) := by
    refine (hi.const_mul R).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (abs_lt.mpr hv).le (by positivity)
  have h2 : IntegrableOn (fun v : ℝ => v^2 / √(R^2-v^2)) (Ioo (-R) R) := by
    refine (hi.const_mul (R^2)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (by positivity),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hv.1,hv.2]) (by positivity)
  have h₀ := hi.const_mul A
  have h₁ := h1.const_mul B
  have h₂ := h2.const_mul C
  have h01 : IntegrableOn (fun v => A * (√(R^2-v^2))⁻¹ + B * (v / √(R^2-v^2)))
      (Ioo (-R) R) := h₀.add h₁
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr (h01.add h₂),?_⟩
  obtain ⟨i,j,k⟩ := integral_semicircle_moments hR
  unfold f
  rw [integral_indicator measurableSet_Ioo,integral_add h01 h₂, integral_add h₀ h₁]
  simp_rw [integral_const_mul,i,j,k]
  ring

/-- Chord of signed distance h, normal (cos θ, sin θ), tangent
(-sin θ, cos θ). Translation along the chord does not change its integral. -/
theorem chord_centered {h : ℝ} (hh : h^2 < 1) (θ l c d : ℝ) :
    let f := fun v => disk l c d (h*cos θ-v*sin θ) (h*sin θ+v*cos θ)
    Integrable f volume ∧
      (∫ v, f v) = Real.pi * (l + (c+d*cos (2*θ))*(3*h^2-1)/2) := by
  intro f
  let R := √(1-h^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR2 : R^2 = 1-h^2 := Real.sq_sqrt (by linarith)
  let A := l+3*c*(h^2-2/3)+d*h^2*cos (2*θ)
  let B := -4*d*h*sin θ*cos θ
  let C := 3*c-d*cos (2*θ)
  have heq : f = (Ioo (-R) R).indicator (fun v =>
      A * (√(R^2-v^2))⁻¹ + B * (v / √(R^2-v^2)) + C * (v^2/√(R^2-v^2))) := by
    funext v
    have hsum : (h*cos θ-v*sin θ)^2 + (h*sin θ+v*cos θ)^2 = h^2+v^2 := by
      linear_combination (h^2+v^2) * Real.cos_sq_add_sin_sq θ
    have hdiff : (h*cos θ-v*sin θ)^2 - (h*sin θ+v*cos θ)^2 =
        (h^2-v^2)*cos (2*θ)-4*h*v*sin θ*cos θ := by
      rw [Real.cos_two_mul]
      linear_combination (v^2-h^2) * Real.cos_sq_add_sin_sq θ
    have hmem : h^2+v^2 < 1 ↔ v ∈ Ioo (-R) R := by
      rw [mem_Ioo, ← abs_lt]
      constructor <;> intro hv <;> nlinarith [abs_nonneg v,sq_abs v]
    unfold f disk
    rw [hsum,hdiff]
    by_cases hv : v ∈ Ioo (-R) R
    · rw [ite_eq_left (hmem.mpr hv),Set.indicator_of_mem hv,
        show 1-(h^2+v^2)=R^2-v^2 by linarith]
      dsimp only [A,B,C]
      ring
    · rw [ite_eq_right (mt hmem.mp hv),Set.indicator_of_notMem hv]
  rw [heq]
  obtain ⟨hi,he⟩ := segment hR A B C
  refine ⟨hi,he.trans ?_⟩
  unfold A C
  rw [hR2]
  ring

theorem chord {X Y : ℝ} (hxy : X^2+Y^2 < 1) (θ l c d : ℝ) :
    let h := X*cos θ+Y*sin θ
    let f := fun t => disk l c d (X-t*sin θ) (Y+t*cos θ)
    Integrable f volume ∧
      (∫ t, f t) = Real.pi * (l + (c+d*cos (2*θ))*(3*h^2-1)/2) := by
  intro h f
  let k := Y*cos θ-X*sin θ
  have hs : h^2+k^2=X^2+Y^2 := by
    unfold h k
    linear_combination (X^2+Y^2) * Real.cos_sq_add_sin_sq θ
  have hh : h^2 < 1 := by nlinarith [sq_nonneg k]
  let g := fun v => disk l c d (h*cos θ-v*sin θ) (h*sin θ+v*cos θ)
  have he : f = fun t => g (t+k) := by
    funext t
    unfold f g h k
    congr 1
    · linear_combination -X * Real.cos_sq_add_sin_sq θ
    · linear_combination -Y * Real.cos_sq_add_sin_sq θ
  have hc := chord_centered hh θ l c d
  rw [he,integral_add_right_eq_self g k]
  exact ⟨hc.1.comp_add_right k,hc.2⟩

end Galin
end AdhesionContactLaw
