-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.RadialDerivative
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! Thin annuli in width-one coordinates. On the translated pair of radii
r = x+u and R = x+v the singular K term in the derivative changes sign
between weights x and x+1. The remaining E term has a uniform limit. -/

theorem E_bounds {m : ℝ} (_hm : 0 ≤ m) (hm1 : m < 1) :
    1 ≤ ellipticE m ∧ ellipticE m ≤ 1 + Real.pi/2*√(1-m) := by
  have hc : Continuous (fun θ : ℝ => √(1-m*sin θ^2)) := by fun_prop
  have hπ : (0:ℝ) ≤ Real.pi/2 := by positivity
  have hcos : (∫ θ in (0:ℝ)..Real.pi/2, cos θ) = 1 := by
    rw [integral_cos, Real.sin_pi_div_two,Real.sin_zero,sub_zero]
  constructor
  · rw [← hcos]
    apply intervalIntegral.integral_mono_on hπ (Real.continuous_cos.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro θ _
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (sin θ)]
  · have hsum : (∫ θ in (0:ℝ)..Real.pi/2, cos θ + √(1-m)) = 1 + Real.pi/2 * √(1-m) := by
      rw [intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _)
        intervalIntegrable_const, hcos, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hsum]
    apply intervalIntegral.integral_mono_on hπ (hc.intervalIntegrable _ _)
      ((Real.continuous_cos.add continuous_const).intervalIntegrable _ _)
    intro θ hθ
    have hθ' : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    change √(1-m*sin θ^2) ≤ cos θ + √(1-m)
    apply Real.sqrt_le_iff.mpr
    have ht := mul_nonneg (sub_nonneg.mpr hm1.le) (sub_nonneg.mpr (Real.sin_sq_le_one θ))
    have hc' := mul_nonneg hθ' (Real.sqrt_nonneg (1-m))
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt (sub_nonneg.mpr hm1.le), Real.sin_sq_add_cos_sq θ]⟩

noncomputable def scaled (c u v x : ℝ) :=
  (Real.pi^2*(x+c)) * G_axi (x+u) (x+v)

theorem translated_deriv {u v x : ℝ} (hu : 0 ≤ u) (huv : u < v) (hx : 0 < x) (c : ℝ) :
    let r := x+u
    let R := x+v
    let m := r^2/R^2
    HasDerivAt (scaled c u v)
      (Real.pi^2 * ((u-c)/r) * G_axi r R + 2*(x+c)*ellipticE m/(r*(R+r))) x := by
  intro r R m
  have hr : 0 < r := by unfold r; positivity
  have hl : r < R := add_lt_add_right huv x
  have hR := hr.trans hl
  have hπ := Real.pi_pos
  have hm : 0 < m := div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hR)
  have hm1 : m < 1 := (div_lt_one (sq_pos_of_pos hR)).mpr (by nlinarith)
  have hr' : HasDerivAt (fun t : ℝ => t+u) 1 x := (hasDerivAt_id' x).add_const u
  have hR' : HasDerivAt (fun t : ℝ => t+v) 1 x := (hasDerivAt_id' x).add_const v
  have hm' : HasDerivAt (fun t => (t+u)^2/(t+v)^2) (2*r*(R-r)/R^3) x := by
    convert (hr'.pow 2).div (hR'.pow 2) (pow_ne_zero 2 hR.ne') using 1
    dsimp [r,R]
    have hv := hu.trans_lt huv
    field_simp
  have hk := (hasDerivAt_ellipticK hm hm1).comp x hm'
  have hG : HasDerivAt (fun t => G_axi (t+u) (t+v))
      (-G_axi r R / r + 2*ellipticE m/(Real.pi^2*r*(R+r))) x := by
    have hc := (hasDerivAt_const x (2:ℝ)).div (hR'.const_mul (Real.pi^2))
      (mul_pos (sq_pos_of_pos hπ) hR).ne'
    convert hc.mul hk using 1
    · ext; simp [G_axi]
    · change -G_axi r R / r + 2*ellipticE m/(Real.pi^2*r*(R+r)) =
        (0*(Real.pi^2*R) - 2*(Real.pi^2*1))/(Real.pi^2*R)^2 * ellipticK m +
        2/(Real.pi^2*R)*((ellipticE m-(1-m)*ellipticK m)/(2*m*(1-m))*(2*r*(R-r)/R^3))
      have hrel : 1-m = (R-r)*(R+r)/R^2 := by unfold m; field_simp; ring
      have hd : 0 < R-r := by linarith
      unfold G_axi
      rw [hrel]
      dsimp only [m]
      field_simp
      ring
  convert (((hasDerivAt_id' x).add_const c).const_mul (Real.pi^2)).mul hG using 1
  · ext; simp [scaled]
  · have he : r = x+u := rfl
    change _ = Real.pi^2*1*G_axi r R + Real.pi^2*(x+c)*
      (-G_axi r R/r + 2*ellipticE m/(Real.pi^2*r*(R+r)))
    field_simp
    linear_combination -Real.pi^2 * G_axi r R * (R+r) * he

noncomputable def topFactor (x : ℝ) :=
  ((x+1)/x)^2 * (1 + Real.pi/2 * √(1-(x/(x+1))^2))

theorem translated_bounds {u v x : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hx : 0 < x) :
    x/(x+1) ≤ (x+1) * deriv (scaled 0 u v) x ∧
    (x+1) * deriv (scaled 1 u v) x ≤ topFactor x := by
  let r := x+u
  let R := x+v
  let m := r^2/R^2
  have hr : 0 < r := by unfold r; positivity
  have hl : r < R := add_lt_add_right huv x
  have hR := hr.trans hl
  have hrx : x ≤ r := le_add_of_nonneg_right hu
  have hRx : R ≤ x+1 := add_le_add_right hv x
  have hu1 := huv.le.trans hv
  have hm : 0 < m := div_pos (sq_pos_of_pos hr) (sq_pos_of_pos hR)
  have hm1 : m < 1 := (div_lt_one (sq_pos_of_pos hR)).mpr (by nlinarith)
  have hE := E_bounds hm.le hm1
  have hG := kernel_pos hr hl
  rw [(translated_deriv hu huv hx 0).deriv, (translated_deriv hu huv hx 1).deriv]
  constructor
  · have hpos : 0 ≤ Real.pi^2 * ((u-0)/r) * G_axi r R := by rw [sub_zero]; positivity
    calc
      _ = (x+1)*(2*(x+0)*1 / ((x+1)*(x+1+(x+1)))) := by field_simp; ring
      _ ≤ (x+1)*(2*(x+0)*ellipticE m / (r*(R+r))) := by
        have he := hE.1
        have hi := hl.le.trans hRx
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpos) (by positivity)
  · have hneg : Real.pi^2 * ((u-1)/r) * G_axi r R ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (div_nonpos_of_nonpos_of_nonneg
          (by linarith) hr.le)) hG.le
    have hratio : (x/(x+1))^2 ≤ m := by
      unfold m
      rw [← div_pow]
      gcongr
    have he : ellipticE m ≤ 1 + Real.pi/2 * √(1-(x/(x+1))^2) :=
      hE.2.trans (by gcongr)
    calc
      _ ≤ (x+1)*(2*(x+1)*ellipticE m / (r*(R+r))) :=
        mul_le_mul_of_nonneg_left (add_le_of_nonpos_left hneg) (by positivity)
      _ ≤ (x+1)*(2*(x+1)*(1 + Real.pi/2 * √(1-(x/(x+1))^2)) / (x*(x+x))) := by
        have he' := ellipticE_pos hm.le hm1
        have hi := hrx.trans hl.le
        gcongr
      _ = _ := by unfold topFactor; field_simp; ring

end AdhesionContactLaw.Radial
