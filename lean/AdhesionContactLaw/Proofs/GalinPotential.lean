-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinRays

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

namespace Galin

/-- Potential on the entire open ellipse for a constant mode and both
Galin modes. No optimality or polynomial-potential hypothesis is used. -/
theorem evaluate {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1)
    (l c d : ℝ) (x : R2) (hx : (x 0/a)^2+(x 1/(g*a))^2 < 1) :
    (∫ y : R2, load a (g*a) l c d y / ‖x-y‖) =
      Real.pi/(4*a) * tracePoly (1-g^2) l c d (x 0/a) (x 1/(g*a)) := by
  let b := g*a
  have hb : 0 < b := mul_pos hg ha
  let X := x 0/a
  let Y := x 1/b
  let T := fun z : R2 => (WithLp.toLp 2 ![a*z 0,b*z 1] : R2)
  let f := fun z : R2 => disk l c d (z 0) (z 1) / ‖x - T z‖
  have hrew (y : R2) : load a b l c d y / ‖x-y‖ = 1/(a*b) * f (coords a b y) := by
    have he : T (coords a b y) = y := by
      ext i
      fin_cases i <;> simp [T,coords,mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne']
    unfold f
    rw [he, ← mul_div_assoc]
    rfl
  have hscale : (∫ y : R2, load a b l c d y / ‖x-y‖) = ∫ z : R2, f z := by
    simp_rw [hrew]
    unfold coords
    rw [integral_const_mul,integral_comp_diag_div_R2 ha hb f,smul_eq_mul,← mul_assoc,
      one_div,inv_mul_cancel₀ (mul_pos ha hb).ne',one_mul]
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let z₀ := coords a b x
  let R := rot2Equiv (Real.pi/2)
  have hmp : MeasurePreserving R.toHomeomorph.toMeasurableEquiv volume volume := R.measurePreserving
  have hre (z : R2) : f (R z + z₀) = a⁻¹ * planeIntegrand X Y g l c d (e z) := by
    have h0 : (R z + z₀) 0 = X - z 1 := by
      simp [R,rot2Equiv_apply,z₀,coords,X,sub_eq_add_neg,add_comm]
    have h1 : (R z + z₀) 1 = Y + z 0 := by
      simp [R,rot2Equiv_apply,z₀,coords,Y,add_comm]
    have hnorm : ‖x - T (R z + z₀)‖ = a*√((z 1)^2+g^2*(z 0)^2) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, T, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs,sq_abs,h0,h1]
      unfold X Y
      rw [mul_sub, mul_add, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne']
      unfold b
      ring
    unfold f
    rw [hnorm,h0,h1]
    change disk l c d (X-z 1) (Y+z 0) / (a*√((z 1)^2+g^2*(z 0)^2)) =
      a⁻¹ * (disk l c d (X-z 1) (Y+z 0) / √((z 1)^2+g^2*(z 0)^2))
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hscale,← integral_add_right_eq_self f z₀,
    ← hmp.integral_comp' (g := fun z => f (z+z₀))]
  change (∫ z : R2, f (R z + z₀)) = _
  simp_rw [hre]
  rw [integral_const_mul,he.integral_comp' (g := planeIntegrand X Y g l c d),
    plane_integral (X := X) (Y := Y) hx hg hg1]
  dsimp only [X,Y,b]
  ring

end Galin
end AdhesionContactLaw
