-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Paper.ShapeBounds

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

namespace NonVacuity

/-! Noncircular examples for both elliptical branches. The pressure
coefficients in the first example are the explicit optimizer for principal
radii 64 and 1, aspect ratio 1/4, scale and modulus 1. -/

private theorem M2_le_M0 {m : ℝ} (hm : 0 ≤ m) (hm' : m < 1) :
    M2_closed m ≤ M0_closed m := by
  have he := theorem_3b_M_closed_form hm hm'
  rw [← he.2.2, ← he.1]
  have hi (n : ℕ) : IntervalIntegrable
      (fun θ : ℝ => cos (2*θ) ^ n / √(1-m*cos θ^2)) volume 0 (2*Real.pi) :=
    (Continuous.div (by fun_prop : Continuous (fun θ : ℝ => cos (2*θ)^n))
      (by fun_prop : Continuous (fun θ : ℝ => √(1-m*cos θ^2)))
      (fun θ => (Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos hm hm' θ)).ne')).intervalIntegrable _ _
  apply intervalIntegral.integral_mono_on (by positivity) (hi 2) (hi 0)
  intro θ _
  rw [pow_zero]
  exact div_le_div_of_nonneg_right (Real.cos_sq_le_one _) (Real.sqrt_nonneg _)

theorem equal_axes_example :
    ∃ (w d F : ℝ) (c : ℝ × ℝ), 0 < w ∧ 0 < F ∧
      F = (Real.pi / ellipticK (1-(1/4)^2)) * ((1/6)*(64⁻¹+(1/4)^2) - d) ∧
      galinValue 1 64 1 1 (1/4) c = sSup (galinValues 1 64 1 1 (1/4)) ∧
      edgeIntensity 1 (1/4) F c 0 = √(2*1*w) ∧
      edgeIntensity 1 (1/4) F c 1 = √(2*1*w) ∧
      deriv (ellipsePotential 1 w 64 1 1 (1/4) d) 1 < 0 ∧
      F < B2_ellipsoid w 64 1 (1/4) := by
  let m := 1 - (1/4 : ℝ)^2
  have hm : 0 < m := by norm_num [m]
  have hm' : m < 1 := by norm_num [m]
  let X := M0_closed m
  let Y := M1_closed m
  let Z := M2_closed m
  let D := X*Z-Y^2
  have hK := ellipticK_pos hm.le hm'
  have hX : 0 < X := mul_pos (by norm_num) hK
  have hY : 0 < Y := M1_closed_pos hm hm'
  have hD : 0 < D := M_det_pos hm.le hm'
  have hZ : Z ≤ X := M2_le_M0 hm.le hm'
  let x := -(5*Z+3*Y)/(96*D)
  let y := (5*Y+3*X)/(96*D)
  let c := (x,y)
  have hy : 0 < y := by unfold y; positivity
  have ht : 0 < x+3*y := by
    unfold x y
    rw [← mul_div_assoc, ← add_div]
    exact div_pos (by linarith) (by positivity)
  let F := 2*Real.pi*(x+3*y)
  let d := (1/6)*(64⁻¹+(1/4)^2) - F/(Real.pi/ellipticK m)
  let T := √(Real.pi/(1^2*((1/4)*1))) * (4*y)
  let w := T^2/2
  have hT : 0 < T := by unfold T; positivity
  have hw : 0 < w := by unfold w; positivity
  have hf : F = (Real.pi / ellipticK m) * ((1/6)*(64⁻¹+(1/4)^2) - d) := by
    unfold d
    rw [sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
  have hc : galinValue 1 64 1 1 (1/4) c = sSup (galinValues 1 64 1 1 (1/4)) := by
    have h1 : (0 : ℝ) < 1/4 := by norm_num
    have h2 : (1/4 : ℝ) ≤ 1 := by norm_num
    rw [(galin_maximum zero_lt_one zero_lt_one h1 h2 64 1).csSup_eq]
    unfold galinValue
    dsimp only [c]
    rw [galin_work zero_lt_one h1, theorem_3b_galin_fourier_energy zero_lt_one zero_lt_one h1 h2]
    unfold ellipQuadForm
    dsimp only
    change -(4*Real.pi*1^2/15) * (x*((1/2)*(64⁻¹+(1/4)^2*1⁻¹)) +
      y*((1/2)*(64⁻¹-(1/4)^2*1⁻¹))) -
      (Real.pi/(10*1*1))*(X*x^2 + 2*Y*x*y + Z*y^2) =
      (8*Real.pi*1*1^5/45)*((Z*((1/2)*(64⁻¹+(1/4)^2*1⁻¹))^2 -
      2*Y*((1/2)*(64⁻¹+(1/4)^2*1⁻¹))*((1/2)*(64⁻¹-(1/4)^2*1⁻¹)) +
      X*((1/2)*(64⁻¹-(1/4)^2*1⁻¹))^2)/D)
    dsimp only [x,y]
    field_simp [hD.ne']
    unfold D
    ring
  have hwT : √(2*1*w) = T := by
    rw [show 2*1*w = T^2 by unfold w; ring, Real.sqrt_sq hT.le]
  have hx : F/(2*Real.pi) = x+3*y := mul_div_cancel_left₀ _ (by positivity)
  have h0 : edgeIntensity 1 (1/4) F c 0 = √(2*1*w) := by
    rw [hwT]
    unfold edgeIntensity T
    rw [hx]
    dsimp only [c]
    simp only [mul_zero, sub_zero, Real.sqrt_one, div_one]
    ring
  have h1 : edgeIntensity 1 (1/4) F c 1 = √(2*1*w) := by
    rw [hwT]
    unfold edgeIntensity T
    rw [hx]
    dsimp only [c]
    have hs : √(1/4 : ℝ) = 1/2 := by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
    simp only [mul_one, sub_sub_cancel, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4), hs]
    ring
  have hmodel := ellipse_models zero_lt_one hw (by norm_num : (0:ℝ) < 64) zero_lt_one
    zero_lt_one (by norm_num : (0:ℝ) < 1/4) (by norm_num) d
  have hj := (hmodel.2 c hc).2
  have hf' : Real.pi*1*1 / ellipticK m *
      (1^2/6 * (64⁻¹+(1/4)^2*1⁻¹) - d) = F := by simpa using hf.symm
  rw [hf'] at hj
  exact ⟨w,d,F,c,hw,by unfold F; positivity,hf,hc,h0,h1,(hj h0 h1).2.2.2 (by norm_num)⟩

/-- Scale minimization is nonempty even for unequal principal radii and
a noncircular patch. For d = 0 the elastic part scales to the fifth power.
Choose w so that the derivative vanishes at scale one and factor the
difference to verify directly that the scale is minimizing. -/
theorem scale_minimum_example {E r1 r2 a g : ℝ}
    (hE : 0 < E) (hr1 : 0 < r1) (hr2 : 0 < r2) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) :
    let K := Real.pi * E * a / ellipticK (1-g^2)
    let d0 := (a^2/6) * (r1⁻¹ + g^2*r2⁻¹)
    ∃ w : ℝ, 0 < w ∧ 0 < K*d0 ∧ IsLocalMin (ellipsePotential E w r1 r2 a g 0) 1 ∧
      K*d0 ≤ B2_ellipsoid w r1 r2 g := by
  intro K d0
  have hK : 0 < K := div_pos (by positivity)
    (ellipticK_pos (by nlinarith) (by nlinarith))
  have hd : 0 < d0 := by unfold d0; positivity
  let U := sSup (galinValues E r1 r2 a g)
  have hu : 0 < U := (ellipse_stationary_bound (w := 1) hE hr1 hr2 ha hg hg1).2.2.1
  let A := Real.pi*g*a^2
  let C := U + K/2*d0^2
  let w := 5*C/(2*A)
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C; positivity
  have hw : 0 < w := by unfold w; positivity
  have hval (t : ℝ) (ht : 0 < t) :
      ellipsePotential E w r1 r2 a g 0 t = C*(t^5 - 5/2*t^2) := by
    have hU : sSup (galinValues E r1 r2 (t*a) g) = t^5*U := by
      unfold U
      rw [(galin_maximum hE (mul_pos ht ha) hg hg1 r1 r2).csSup_eq,
        (galin_maximum hE ha hg hg1 r1 r2).csSup_eq]
      ring
    change sSup (galinValues E r1 r2 (t*a) g) + t*K/2*(0-t^2*d0)^2 - w*(t^2*A) = _
    rw [hU]
    unfold w C
    field_simp [hA.ne']
    ring
  have hmin : IsLocalMin (ellipsePotential E w r1 r2 a g 0) 1 := by
    show ∀ᶠ t in 𝓝 (1:ℝ), ellipsePotential E w r1 r2 a g 0 1 ≤ ellipsePotential E w r1 r2 a g 0 t
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
    rw [hval 1 zero_lt_one,hval t ht]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hfactor : 0 ≤ (t-1)^2*(2*t^3 + 4*t^2 + 6*t + 3) := by positivity
    linarith
  refine ⟨w,hw,mul_pos hK hd,hmin,?_⟩
  simpa using ((ellipse_models hE hw hr1 hr2 ha hg hg1 0).1 hmin).2

end NonVacuity
end AdhesionContactLaw
