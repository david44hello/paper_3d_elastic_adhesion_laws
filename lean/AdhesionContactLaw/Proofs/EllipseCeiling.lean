-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Ellipse
public import AdhesionContactLaw.Proofs.GalinWork

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

theorem galin_maximum {E_star a g : ℝ} (hE : 0 < E_star) (ha : 0 < a)
    (hg : 0 < g) (hg1 : g ≤ 1) (r1 r2 : ℝ) :
    let m := 1 - g ^ 2
    let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
    let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
    IsGreatest (galinValues E_star r1 r2 a g)
      ((8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2) := by
  intro m k1 k2
  have hm0 : 0 ≤ m := by unfold m; nlinarith
  have hm1 : m < 1 := by unfold m; nlinarith
  have hM : 0 < M0_closed m := mul_pos (by norm_num) (ellipticK_pos hm0 hm1)
  have hop := theorem_3b_complementary_energy_max (k1 := k1) (k2 := k2)
    hE ha hM (M_det_pos hm0 hm1)
  constructor
  · obtain ⟨⟨c,d⟩, heq⟩ := hop.2
    refine ⟨(c,d), ?_⟩
    dsimp only [galinValue]
    rw [galin_work ha hg, theorem_3b_galin_fourier_energy hE ha hg hg1]
    exact heq
  · rintro _ ⟨⟨c,d⟩, rfl⟩
    dsimp only [galinValue]
    rw [galin_work ha hg, theorem_3b_galin_fourier_energy hE ha hg hg1]
    exact hop.1 (c,d)

private theorem ellipse_scale_derivative {E_star r1 r2 a g : ℝ} (hE : 0 < E_star)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) :
    HasDerivAt (fun lam => sSup (galinValues E_star r1 r2 (lam * a) g))
      (5 * sSup (galinValues E_star r1 r2 a g)) 1 := by
  let U := sSup (galinValues E_star r1 r2 a g)
  have hp : HasDerivAt (fun lam : ℝ => lam ^ 5 * U) (5 * U) 1 := by
    simpa using (hasDerivAt_pow 5 (1 : ℝ)).mul_const U
  apply hp.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with lam hlam
  unfold U
  rw [(galin_maximum hE (mul_pos hlam ha) hg hg1 r1 r2).csSup_eq,
    (galin_maximum hE ha hg hg1 r1 r2).csSup_eq]
  ring

/-- Differentiate the reduced potential at fixed displacement. The deficit
in the square completion is minus the derivative, so the subcritical case
needs no assumed virial or pressure-pairing identity. -/
theorem ellipse_stationary_bound {E_star w r1 r2 a g : ℝ}
    (hE : 0 < E_star) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) :
    let m := 1 - g ^ 2
    let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
    let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
    let K := Real.pi * E_star * a / ellipticK m
    let A := Real.pi * g * a ^ 2
    let d0 := (a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹)
    let U := sSup (galinValues E_star r1 r2 a g)
    IsGreatest (galinValues E_star r1 r2 a g) U ∧
    U = (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2 ∧
    0 < U ∧ B_alpha w 2 K A d0 U = B2_ellipsoid w r1 r2 g ∧
    ∀ d : ℝ, let F := K * (d0 - d)
             let P := ellipsePotential E_star w r1 r2 a g d
             HasDerivAt P (5 * U + 2 * F * d0 + F ^ 2 / (2 * K) - 2 * w * A) 1 ∧
             (deriv P 1 ≤ 0 → F ≤ B2_ellipsoid w r1 r2 g ∧
               (F = B2_ellipsoid w r1 r2 g ↔ F = S_alpha 2 K U ∧ deriv P 1 = 0)) := by
  intro m k1 k2 K A d0 U
  have hm0 : 0 ≤ m := by unfold m; nlinarith
  have hm1 : m < 1 := by unfold m; nlinarith
  have hK : 0 < K := div_pos (by positivity) (ellipticK_pos hm0 hm1)
  have hd0 : 0 < d0 := by unfold d0; positivity
  have hm := galin_maximum hE ha hg hg1 r1 r2
  have hU : U = (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2 := hm.csSup_eq
  have hu : 0 < U := by
    rw [hU]
    apply mul_pos (by positivity)
    have hdet := M_det_pos hm0 hm1
    have hM : 0 < M0_closed m := mul_pos (by norm_num) (ellipticK_pos hm0 hm1)
    have hk1 : 0 < k1 := by unfold k1; positivity
    unfold ellipQuadForm
    dsimp only
    rw [schur_complement_2x2 hM.ne' hdet.ne']
    exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos hk1) hM)
      (div_nonneg (sq_nonneg _) (mul_pos hM hdet).le)
  have hB : B_alpha w 2 K A d0 U = B2_ellipsoid w r1 r2 g := by
    rw [hU]
    exact theorem_3b_a_and_E_independent hE ha
  refine ⟨hU.symm ▸ hm, hU, hu, hB, ?_⟩
  intro d F P
  have hq : HasDerivAt (fun lam : ℝ => d - lam ^ 2 * d0) (-2 * d0) 1 := by
    convert ((hasDerivAt_pow 2 (1 : ℝ)).mul_const d0).const_sub d using 1
    norm_num
  have hder : HasDerivAt P (5 * U + 2 * F * d0 + F ^ 2 / (2 * K) - 2 * w * A) 1 := by
    have h1 := ellipse_scale_derivative (r1 := r1) (r2 := r2) hE ha hg hg1
    have h2 := (((hasDerivAt_id' (1 : ℝ)).mul_const K).div_const 2).mul (hq.pow 2)
    have h3 := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const A).const_mul w
    convert (h1.add h2).sub h3 using 1
    · ext lam
      simp [P, ellipsePotential, K, m, d0, A]
    unfold F
    norm_num
    field_simp [hK.ne']
    ring
  refine ⟨hder, fun hsub => ?_⟩
  have hden : 0 < 2 * K * d0 + S_alpha 2 K U :=
    add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hquad : (1 + 2 * 2) * U + 2 * F * d0 + F ^ 2 / (2 * K) + -deriv P 1 = 2 * w * A := by
    rw [hder.deriv]
    ring
  have hb := thm3a_bound_and_equality (by norm_num) hK hu hden (neg_nonneg.mpr hsub) hquad
  simpa only [hB, neg_eq_zero] using hb

end AdhesionContactLaw
