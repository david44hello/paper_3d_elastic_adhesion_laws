-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.SphereGagliardo
public import AdhesionContactLaw.Proofs.AnnulusCapacity

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! Chord substitution for the Boussinesq kernel, off the diagonal.
It evaluates the angular integral with the normalization used in Theorem 2(c). -/

private theorem half_chord {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ θ in (0:ℝ)..Real.pi, (√(1+t^2-2*t*cos θ))⁻¹) = 2 * ellipticK (t^2) := by
  let g : ℝ → ℝ := fun φ => φ - Real.arcsin (t * Real.sin φ)
  let g' : ℝ → ℝ := fun φ => 1 - t * Real.cos φ / Real.sqrt (1 - t ^ 2 * Real.sin φ ^ 2)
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
    have hsum : HasDerivAt g (1 - (1 / Real.sqrt (1 - (t * Real.sin φ) ^ 2)) * (t * Real.cos φ)) φ :=
      (hasDerivAt_id φ).sub hcomp_arc
    convert hsum using 1
    dsimp only [g']
    rw [mul_pow]
    ring
  have hg'_cont : Continuous g' := by
    refine continuous_const.sub ((continuous_const.mul Real.continuous_cos).div ?_ ?_)
    · exact Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
    · intro φ; exact ne_of_gt (Real.sqrt_pos.mpr (hrad_pos φ))
  let f := fun θ => (√(1+t^2-2*t*cos θ))⁻¹
  have hf : Continuous f := by
    apply Continuous.inv₀ (by fun_prop : Continuous (fun θ => √(1+t^2-2*t*cos θ)))
    intro θ
    exact (Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one θ, sq_pos_of_pos (sub_pos.mpr ht1)])).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv (f := g) (f' := g') (g := f)
    (a := (0:ℝ)) (b := Real.pi) hg_deriv hg'_cont.continuousOn hf
  rw [show g 0 = 0 by simp [g], show g Real.pi = Real.pi by simp [g]] at hsub
  have heq (φ : ℝ) : f (g φ) * g' φ = (√(1-t^2*sin φ^2))⁻¹ := by
    let s := √(1-t^2*sin φ^2)
    have hs : 0 < s := Real.sqrt_pos.mpr (hrad_pos φ)
    have hsq : s^2 = 1-t^2*sin φ^2 := Real.sq_sqrt (hrad_pos φ).le
    have hc : cos (g φ) = cos φ*s + t*sin φ^2 := by
      unfold g s
      rw [Real.cos_sub, Real.cos_arcsin, Real.sin_arcsin
        (abs_lt.mp (htsin_lt1 φ)).1.le (abs_lt.mp (htsin_lt1 φ)).2.le, mul_pow]
      ring
    have hp : 0 < s-t*cos φ := by
      have hlt : (t*cos φ)^2 < s^2 := by
        rw [hsq]
        nlinarith [congrArg (fun z : ℝ => t^2*z) (Real.cos_sq_add_sin_sq φ)]
      nlinarith
    have he : 1+t^2-2*t*cos (g φ) = (s-t*cos φ)^2 := by
      rw [hc]
      linear_combination -hsq - t^2 * Real.cos_sq_add_sin_sq φ
    change (√(1+t^2-2*t*cos (g φ)))⁻¹ * (1-t*cos φ/s) = s⁻¹
    rw [he, Real.sqrt_sq hp.le]
    field_simp
  change (∫ θ in (0:ℝ)..Real.pi, f θ) = _
  rw [← hsub]
  trans ∫ φ in (0:ℝ)..Real.pi, (√(1-t^2*sin φ^2))⁻¹
  · apply intervalIntegral.integral_congr
    intro φ _
    simpa only [Function.comp_apply, mul_comm] using heq φ
  let k := fun y : ℝ => (√(1-t^2*min y 1))⁻¹
  have hk : Continuous k := by
    unfold k
    apply Continuous.inv₀ (by fun_prop : Continuous (fun y : ℝ => √(1-t^2*min y 1)))
    intro y
    exact (Real.sqrt_pos.mpr (by nlinarith [mul_le_mul_of_nonneg_left (min_le_right y 1) (sq_nonneg t)])).ne'
  have hsym := integral_zero_pi_sin_sq k hk
  simpa only [k, min_eq_left (Real.sin_sq_le_one _), ellipticK] using hsym

theorem boussinesq_average {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    (1/(2*Real.pi^2)) * (∫ θ in (0:ℝ)..(2*Real.pi),
      (√(r^2+R^2-2*r*R*cos θ))⁻¹) = G_axi r R := by
  have hR0 := hr.trans hR
  let f := fun θ => (√(r^2+R^2-2*r*R*cos θ))⁻¹
  have hf : Continuous f := by
    unfold f
    apply Continuous.inv₀ (by fun_prop : Continuous (fun θ => √(r^2+R^2-2*r*R*cos θ)))
    intro θ
    have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (mul_pos hr hR0).le
    exact (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos (sub_pos.mpr hR)])).ne'
  have hsym : (∫ θ in Real.pi..2*Real.pi, f θ) = ∫ θ in (0:ℝ)..Real.pi, f θ := by
    have hs := intervalIntegral.integral_comp_sub_left f (2*Real.pi)
      (a := (0:ℝ)) (b := Real.pi)
    rw [sub_zero,show 2*Real.pi-Real.pi = Real.pi by ring] at hs
    rw [← hs]
    apply intervalIntegral.integral_congr
    intro θ _
    simp [f,Real.cos_sub]
  have heq (θ : ℝ) : f θ = R⁻¹ * (√(1+(r/R)^2-2*(r/R)*cos θ))⁻¹ := by
    unfold f
    rw [show r^2+R^2-2*r*R*cos θ = R^2*(1+(r/R)^2-2*(r/R)*cos θ) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR0.le, mul_inv]
  change (1/(2*Real.pi^2)) * (∫ θ in (0:ℝ)..(2*Real.pi), f θ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 Real.pi) (hf.intervalIntegrable Real.pi (2*Real.pi)), hsym]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,half_chord (div_pos hr hR0).le ((div_lt_one hR0).mpr hR)]
  unfold G_axi
  rw [div_pow]
  ring

end AdhesionContactLaw.Radial
