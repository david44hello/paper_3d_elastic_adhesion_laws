-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinChord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

namespace Galin

/-- Quadratic trace predicted by the angular moments, before multiplication
by the factor 1/(4 E a) in the elastic potential. -/
noncomputable def tracePoly (m l c d X Y : ℝ) :=
  let A := M0_closed m*c+M1_closed m*d
  let B := M1_closed m*c+M2_closed m*d
  2*l*M0_closed m + ((3/2)*(X^2+Y^2)-1)*A + (3/2)*(X^2-Y^2)*B

noncomputable def chordWeight (m l c d X Y θ : ℝ) :=
  (l+(c+d*cos (2*θ))*(3*(X*cos θ+Y*sin θ)^2-1)/2) / √(1-m*cos θ^2)

theorem chord_integral {m : ℝ} (hm : 0 ≤ m) (hm1 : m < 1) (l c d X Y : ℝ) :
    2 * (∫ θ in Ioo (-Real.pi) Real.pi, chordWeight m l c d X Y θ) =
      tracePoly m l c d X Y := by
  let f := chordWeight m l c d X Y
  have hp (θ : ℝ) : √(1-m*cos θ^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm hm1 θ)).ne'
  have hf : Continuous f := by
    unfold f chordWeight
    exact Continuous.div (by fun_prop) (by fun_prop) hp
  let a := (3/2:ℝ)*(X^2+Y^2)-1
  let b := (3/2:ℝ)*(X^2-Y^2)
  let h := fun (j : ℕ) (θ : ℝ) => cos (2*θ)^j / √(1-m*cos θ^2)
  have hi (j : ℕ) : IntervalIntegrable (h j) volume (-Real.pi) Real.pi := by
    have hc : Continuous (h j) := by
      unfold h
      exact Continuous.div (by fun_prop) (by fun_prop) hp
    exact hc.intervalIntegrable _ _
  have he (j : ℕ) : (∫ θ in (-Real.pi)..Real.pi, h j θ) = M_int j m := by
    have hper : Function.Periodic (h j) (2*Real.pi) := by
      intro t
      unfold h
      rw [show 2*(t+2*Real.pi) = 2*t+2*Real.pi+2*Real.pi by ring]
      simp
    have hx := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi+2*Real.pi=Real.pi by ring,zero_add] at hx
    exact hx
  have hpt (θ : ℝ) : f θ + f (-θ) =
      (2*l+a*c)*h 0 θ + (a*d+b*c)*h 1 θ + (b*d)*h 2 θ := by
    unfold f chordWeight h a b
    simp only [Real.cos_neg, Real.sin_neg, mul_neg, Real.cos_two_mul,pow_zero,pow_one]
    have haux : (X*cos θ+Y*sin θ)^2 + (X*cos θ + Y * -sin θ)^2 =
        (X^2+Y^2)+(X^2-Y^2)*(2*cos θ^2-1) := by
      linear_combination 2*Y^2 * Real.cos_sq_add_sin_sq θ
    linear_combination (3/2)*(c+d*(2*cos θ^2-1))/√(1-m*cos θ^2) * haux
  have hsym : (∫ θ in (-Real.pi)..Real.pi, f (-θ)) = ∫ θ in (-Real.pi)..Real.pi, f θ := by
    simp [intervalIntegral.integral_comp_neg]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
    -Real.pi ≤ Real.pi)]
  change 2 * (∫ θ in (-Real.pi)..Real.pi, f θ) = _
  have hi' : IntervalIntegrable (fun θ => f (-θ)) volume (-Real.pi) Real.pi :=
    (hf.comp continuous_neg).intervalIntegrable _ _
  rw [two_mul, show (∫ θ in (-Real.pi)..Real.pi, f θ) + (∫ θ in (-Real.pi)..Real.pi, f θ) =
      (∫ θ in (-Real.pi)..Real.pi, f θ + f (-θ)) by
        rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) hi',hsym]]
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (((hi 0).const_mul _).add ((hi 1).const_mul _)) ((hi 2).const_mul _),
    intervalIntegral.integral_add ((hi 0).const_mul _) ((hi 1).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul,he]
  obtain ⟨h0,h1,h2⟩ := theorem_3b_M_closed_form hm hm1
  rw [h0,h1,h2]
  dsimp only [tracePoly,a,b]
  ring

end Galin
end AdhesionContactLaw
