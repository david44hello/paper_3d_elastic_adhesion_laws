-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.ThinRates
public import AdhesionContactLaw.Proofs.EllipseCeiling
public import AdhesionContactLaw.Proofs.CapacityProjection
public import AdhesionContactLaw.Defs.CitedInputs
public import AdhesionContactLaw.Proofs.EllipticIntegrals
public import AdhesionContactLaw.Proofs.SonineWeber
public import AdhesionContactLaw.Proofs.AnnulusCapacity
public import AdhesionContactLaw.Proofs.Theorem1
public import AdhesionContactLaw.Proofs.Theorem2
public import AdhesionContactLaw.Proofs.Theorem3Algebra
public import AdhesionContactLaw.Proofs.Theorem3
public import AdhesionContactLaw.Proofs.Theorem4
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Conditional deductions for the larger library

The input records contain extra hypotheses. The two independent comparison
targets are in Paper/ShapeBounds.lean and do not import this file.
-/

/-- Diagonal virial formula given the two partial derivative inputs, profile
pairing and joint continuity in the record. -/
theorem door1_thm_1c_jkr_full {E_star d : ℝ} {Ω : Set R2} {h : R2 → ℝ}
    {B : Type*} [MeasurableSpace B]
    (D : HadamardIrwinGriffithData E_star d Ω h B) :
    E_jkr E_star d Ω h 1 - D.p_dot_xgradh =
      ∫ s : B, D.G_loc s * inner ℝ (D.pos s) (D.normal s) ∂D.μB ∧
    (∀ w : ℝ, (∀ s : B, D.G_loc s = w) →
      E_jkr E_star d Ω h 1 - D.p_dot_xgradh = 2 * w * D.A) := by
  -- Step 1: Along the diagonal λ₁ = λ₂ = λ, E_dir λ λ = λ * E_jkr 1 (using our E_jkr_scaling!).
  have hdiag_deriv : HasDerivAt (fun lam : ℝ => D.E_dir lam lam) (E_jkr E_star d Ω h 1) 1 := by
    have hlin : HasDerivAt (fun lam : ℝ => lam * E_jkr E_star d Ω h 1) (E_jkr E_star d Ω h 1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (E_jkr E_star d Ω h 1)
    apply hlin.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
    rw [D.E_dir_diag lam hlam, E_jkr_scaling E_star d Ω h hlam]
  -- Step 2: Obtain an open ball around (1, 1) where ∂_{λ₂} E_dir exists.
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp D.hasDerivAt_lam2
  -- For lam ∈ (1, 1 + δ), split (E(lam, lam) - E(1, 1))/(lam - 1) via 1D MVT in the 2nd variable!
  have h_split_tendsto :
      Tendsto (fun lam : ℝ => (D.E_dir lam lam - D.E_dir 1 1) / (lam - 1))
        (nhdsWithin 1 (Set.Ioi 1))
        (nhds (D.p_dot_xgradh + ∫ s : B, D.G_loc s * inner ℝ (D.pos s) (D.normal s) ∂D.μB)) := by
    -- First, the λ₁-difference quotient converges to ∫ G_loc (x·n) by Hadamard!
    have h1 : Tendsto (fun lam : ℝ => (D.E_dir lam 1 - D.E_dir 1 1) / (lam - 1))
        (nhdsWithin 1 (Set.Ioi 1))
        (nhds (∫ s : B, D.G_loc s * inner ℝ (D.pos s) (D.normal s) ∂D.μB)) := by
      have hslope := D.hadamard_boundary_deriv.tendsto_slope_zero_right
      have hcomp : Tendsto (fun lam : ℝ => lam - 1) (nhdsWithin (1 : ℝ) (Set.Ioi 1))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun lam : ℝ => lam - 1) 1 := continuousAt_id.sub continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with lam hlam
          exact sub_pos.mpr hlam
      have hres := hslope.comp hcomp
      refine hres.congr (fun lam => ?_)
      simp [Function.comp, smul_eq_mul, inv_mul_eq_div]
    -- Second, the λ₂-difference quotient (E(lam, lam) - E(lam, 1))/(lam - 1) converges to D.p_dot_xgradh!
    have h2 : Tendsto (fun lam : ℝ => (D.E_dir lam lam - D.E_dir lam 1) / (lam - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds D.p_dot_xgradh) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hcont := Metric.continuousAt_iff.mp D.continuousAt_dE_dlam2 ε hε
      obtain ⟨η, hη_pos, hη⟩ := hcont
      refine ⟨min δ η, lt_min hδ_pos hη_pos, ?_⟩
      intro lam hlam_gt hlam_dist
      have hlam_gt1 : 1 < lam := hlam_gt
      have hdist_lt_δ : |lam - 1| < δ := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hlam_dist (min_le_left _ _)
      have hdist_lt_η : |lam - 1| < η := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hlam_dist (min_le_right _ _)
      have hhas : ∀ z ∈ Set.Icc (1 : ℝ) lam,
          HasDerivAt (fun lam2 : ℝ => D.E_dir lam lam2) (D.dE_dlam2 lam z) z := by
        intro z hz
        apply hδ (y := (lam, z))
        rw [Prod.dist_eq]
        apply max_lt
        · simpa [Real.dist_eq] using hdist_lt_δ
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
          exact lt_of_le_of_lt (sub_le_sub_right hz.2 1) (by rwa [abs_of_pos (sub_pos.mpr hlam_gt1)] at hdist_lt_δ)
      have hcont_on : ContinuousOn (fun lam2 : ℝ => D.E_dir lam lam2) (Set.Icc 1 lam) :=
        fun z hz => (hhas z hz).continuousAt.continuousWithinAt
      have hderiv_on : ∀ z ∈ Set.Ioo (1 : ℝ) lam,
          HasDerivAt (fun lam2 : ℝ => D.E_dir lam lam2) (D.dE_dlam2 lam z) z :=
        fun z hz => hhas z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun lam2 : ℝ => D.E_dir lam lam2)
        (fun z => D.dE_dlam2 lam z) hlam_gt1 hcont_on hderiv_on
      rw [← hξ_eq, ← D.dE_dlam2_at_one]
      apply hη (x := (lam, ξ))
      rw [Prod.dist_eq]
      apply max_lt
      · simpa [Real.dist_eq] using hdist_lt_η
      · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_mem.1)]
        exact lt_of_lt_of_le (sub_lt_sub_right hξ_mem.2 1)
          (le_of_lt (by rwa [abs_of_pos (sub_pos.mpr hlam_gt1)] at hdist_lt_η))
    have hsum := h2.add h1
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam _
    ring
  -- Meanwhile, the diagonal derivative gives the limit E_jkr 1!
  have h_diag_tendsto :
      Tendsto (fun lam : ℝ => (D.E_dir lam lam - D.E_dir 1 1) / (lam - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (E_jkr E_star d Ω h 1)) := by
    have hslope := hdiag_deriv.tendsto_slope_zero_right
    have hcomp : Tendsto (fun lam : ℝ => lam - 1) (nhdsWithin (1 : ℝ) (Set.Ioi 1))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun lam : ℝ => lam - 1) 1 := continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with lam hlam
        exact sub_pos.mpr hlam
    have hres := hslope.comp hcomp
    refine hres.congr (fun lam => ?_)
    simp [Function.comp, smul_eq_mul, inv_mul_eq_div]
  have huniq : E_jkr E_star d Ω h 1 =
      D.p_dot_xgradh + ∫ s : B, D.G_loc s * inner ℝ (D.pos s) (D.normal s) ∂D.μB :=
    tendsto_nhds_unique h_diag_tendsto h_split_tendsto
  have hmain : E_jkr E_star d Ω h 1 - D.p_dot_xgradh =
      ∫ s : B, D.G_loc s * inner ℝ (D.pos s) (D.normal s) ∂D.μB := by linarith
  refine ⟨hmain, ?_⟩
  intro w hGw
  rw [hmain]
  simp_rw [hGw]
  rw [integral_const_mul]
  have hdiv0 := D.div_thm 0
  simp only [sub_zero] at hdiv0
  rw [hdiv0]
  ring

/-- Deduce the flat-punch bounds from the shifted flux law. Disk rigidity
uses the disk alternative in the symmetry record. Strictness requires a
strictly positive integrated deficit. -/
theorem door1_thm_2b_flat_punch_full {E_star d w K F_pull : ℝ} {Ω : Set R2} {h : R2 → ℝ}
    {B : Type*} [MeasurableSpace B]
    (hw : 0 < w) (hK : 0 < K) (hF : 0 ≤ F_pull)
    (D : HadamardIrwinGriffithData E_star d Ω h B)
    (S : FractionalSerrinSymmetryData Ω B D.G_loc w)
    (h_hk : ∀ x0 : R2, F_pull ^ 2 / (2 * K) =
      ∫ s : B, D.G_loc s * inner ℝ (D.pos s - x0) (D.normal s) ∂D.μB) :
    -- (1) Free-boundary equality AND circular-disk Serrin rigidity (ruling out annuli!)
    ((∀ s : B, D.G_loc s = w) → F_pull = F_EB w K D.A ∧ (∃ (x0 : R2) (a : ℝ), 0 < a ∧ Ω = Metric.ball x0 a)) ∧
    -- (2) Universal pinned ceiling over all x0
    ((∀ s : B, D.G_loc s ≤ w) →
      (∀ x0 : R2, F_pull ≤ Real.sqrt (4 * w * K * A_plus D.μB D.pos D.normal x0)) ∧
      F_pull ≤ sInf (Set.range (fun x0 : R2 =>
        Real.sqrt (4 * w * K * A_plus D.μB D.pos D.normal x0)))) ∧
    -- (3) Star-shaped specialization & strict inequality
    ((∀ s : B, D.G_loc s ≤ w) →
      ∀ x0 : R2, (∀ s : B, 0 ≤ inner ℝ (D.pos s - x0) (D.normal s)) →
        A_plus D.μB D.pos D.normal x0 = D.A ∧
        F_pull ≤ F_EB w K D.A ∧
        (0 < ∫ s : B, (w - D.G_loc s) * inner ℝ (D.pos s - x0) (D.normal s) ∂D.μB →
          F_pull < F_EB w K D.A)) := by
  have h2b := theorem_2b_flat_punch (A := D.A) hw hK hF D.G_loc_nonneg h_hk
    D.integrable_G_flux D.integrable_pos_flux
  refine ⟨?_, h2b.2.2.1, ?_⟩
  · intro hGw
    refine ⟨h2b.1 hGw ⟨0, D.div_thm 0⟩, ?_⟩
    rcases S.radial_symmetry_of_uniform_G hGw with hdisk | ⟨E', ρ, hE', hρ0, hρ1, hD0⟩
    · exact hdisk
    · -- Exclude the stationary branch of the assumed alternative.
      exfalso
      have hpos : (0 : ℝ) < 0 := theorem_2c_K_tilde_deriv_pos hE' hρ0 hρ1 hD0
      exact lt_irrefl 0 hpos
  · intro hGle x0 hstar
    exact h2b.2.2.2 hGle x0 hstar (D.div_thm x0)

/-- Conditional identification with supplied shape derivatives. The two
thin-ring limits are derived in ThinRates from the radial energy. -/
theorem door1_thm_2c_annulus_full {E_star : ℝ} (hE : 0 < E_star)
    (D : AnnulusHadamardData E_star hE) :
    -- (1) Separation given the two partial derivatives for 0 < b < a
    (∀ b a : ℝ, 0 < b → b < a →
      let ρ := b / a
      let κ := fun r : ℝ => K_ring E_star r 1
      D.G_out1 b a = (κ ρ - ρ * deriv κ ρ) / (4 * Real.pi * a) ∧
      D.G_in1 b a = -deriv κ ρ / (4 * Real.pi * a * ρ) ∧
      D.G_in1 b a < D.G_out1 b a) ∧
    -- (2) Pinned onset force strictly exceeds F_EB for EVERY 0 < b < a and w > 0
    (∀ b a w F_pull G_out G_in : ℝ, 0 < b → b < a → 0 < w → 0 ≤ F_pull →
      0 ≤ G_in →
      G_out * D.G_in1 b a = G_in * D.G_out1 b a →
      (F_pull ^ 2 / (2 * K_ring E_star b a) =
        2 * Real.pi * a ^ 2 * G_out - 2 * Real.pi * b ^ 2 * G_in) →
      max G_out G_in = w →
      F_EB w (K_ring E_star b a) (Real.pi * (a ^ 2 - b ^ 2)) < F_pull ∧
      F_pull = Real.sqrt (4 * w * K_ring E_star b a *
        (Real.pi * a ^ 2 - Real.pi * b ^ 2 * (G_in / G_out)))) ∧
    -- (3) Exact Step 5 thin-ring asymptotic: ratio / sqrt((1/2) log (32 a / t)) → 1 while F_pull → 0
    (∀ a w : ℝ, 0 < a → 0 < w →
      let F_pin := fun t : ℝ => K_ring E_star (a - t) a * Real.sqrt (w / D.G_out1 (a - t) a)
      let F_eb := fun t : ℝ => F_EB w (K_ring E_star (a - t) a) (Real.pi * (a ^ 2 - (a - t) ^ 2))
      Tendsto (fun t : ℝ => (F_pin t / F_eb t) / Real.sqrt ((1 / 2 : ℝ) * Real.log (32 * a / t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto F_pin (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  have hK_pos : ∀ b a : ℝ, 0 < b → b < a → 0 < K_ring E_star b a := by
    intro b a hb hba
    unfold K_ring
    have hlt := K_ringInvENN_lt_top hb hba
    have hlo : 0 < K_ringInvENN b a :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity [lt_trans hb hba]))
        (K_ringInvENN_lower_bound hb hba)
    exact div_pos hE (ENNReal.toReal_pos (ne_of_gt hlo) (ne_of_lt hlt))
  have hrates : ∀ b a : ℝ, 0 < b → b < a →
      let ρ := b / a
      let κ := fun r : ℝ => K_ring E_star r 1
      D.G_out1 b a = (κ ρ - ρ * deriv κ ρ) / (4 * Real.pi * a) ∧
      D.G_in1 b a = -deriv κ ρ / (4 * Real.pi * b) ∧
      0 ≤ D.G_in1 b a ∧ D.G_in1 b a < D.G_out1 b a := by
    intro b a hb hba ρ κ
    have ha := hb.trans hba
    have hd : DifferentiableAt ℝ κ ρ :=
      (D.hadamard_db ρ 1 (div_pos hb ha) ((div_lt_one ha).mpr hba)).differentiableAt
    obtain ⟨hout, hin, hnn, hlt, _⟩ := annulus_rim_response hE hb hba hd
    have ho : D.G_out1 b a = (κ ρ - ρ * deriv κ ρ) / (4 * Real.pi * a) :=
      mul_left_cancel₀ (by positivity : 4 * Real.pi * a ≠ 0)
        ((D.hadamard_da b a hb hba).unique hout)
    have hi : D.G_in1 b a = -deriv κ ρ / (4 * Real.pi * b) :=
      mul_left_cancel₀ (by positivity : 4 * Real.pi * b ≠ 0)
        (neg_injective ((D.hadamard_db b a hb hba).unique hin))
    exact ⟨ho, hi, by rw [hi]; exact hnn, by rw [ho, hi]; exact hlt⟩
  have hGout_pos : ∀ b a : ℝ, 0 < b → b < a → 0 < D.G_out1 b a := by
    intro b a hb hba
    obtain ⟨_, _, hnn, hlt⟩ := hrates b a hb hba
    exact hnn.trans_lt hlt
  have hpart1 : ∀ b a : ℝ, 0 < b → b < a →
      let ρ := b / a
      let κ := fun r : ℝ => K_ring E_star r 1
      D.G_out1 b a = (κ ρ - ρ * deriv κ ρ) / (4 * Real.pi * a) ∧
      D.G_in1 b a = -deriv κ ρ / (4 * Real.pi * a * ρ) ∧
      D.G_in1 b a < D.G_out1 b a := by
    intro b a hb hba ρ κ
    have ha : 0 < a := lt_trans hb hba
    obtain ⟨ho, hi, _, hlt⟩ := hrates b a hb hba
    refine ⟨ho, ?_, hlt⟩
    rw [mul_assoc (4 * Real.pi) a ρ, show a * ρ = b from mul_div_cancel₀ _ ha.ne']
    exact hi
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part (2): Pinned onset force strictly exceeds F_EB
    intro b a w F_pull G_out G_in hb hba hw hF hGin_nn hprop hbal honset
    have hlt1 := (hpart1 b a hb hba).2.2
    have hG_lt : G_in < G_out := by
      by_contra hle
      have hle' : G_out ≤ G_in := not_lt.mp hle
      have hGin_eq : G_in = w := by rwa [max_eq_right hle'] at honset
      have hGout_le : G_out ≤ w := by linarith
      have : G_out * D.G_in1 b a < G_in * D.G_out1 b a := by
        calc G_out * D.G_in1 b a ≤ w * D.G_in1 b a :=
              mul_le_mul_of_nonneg_right hGout_le ((hrates b a hb hba).2.2.1)
          _ < w * D.G_out1 b a := mul_lt_mul_of_pos_left hlt1 hw
          _ = G_in * D.G_out1 b a := by rw [hGin_eq]
      linarith
    have heq := theorem_2c_annulus_equiv hb hba hw (hK_pos b a hb hba) hF hGin_nn hbal honset
    exact ⟨heq.1.mpr hG_lt, heq.2 hG_lt⟩
  · exact Radial.thin_forces hE D.G_out1 D.hadamard_da hGout_pos

/-- Patch bound under the stated positivity, Euler, decomposition and pairing hypotheses. -/
theorem door1_thm_3a_jkr_patch_full {E_star d w α K d0 U_rough F_pull p_dot_h : ℝ}
    {Ω : Set R2} {h : R2 → ℝ} {B : Type*} [MeasurableSpace B]
    (hα : 0 < α) (hK : 0 < K) (hU : 0 < U_rough)
    (hden : 0 < α * K * d0 + S_alpha α K U_rough)
    (D : HadamardIrwinGriffithData E_star d Ω h B)
    (h_euler : D.p_dot_xgradh = α * p_dot_h)
    (h_pyth : E_jkr E_star d Ω h 1 = U_rough + F_pull ^ 2 / (2 * K))
    (h_pair : -p_dot_h = 2 * U_rough + F_pull * d0) :
    let D_dil_val := D_dil D.μB D.pos D.normal D.G_loc w D.A
    -- (1) Exact JKR virial quadratic (eq. 2.22)
    (1 + 2 * α) * U_rough + α * F_pull * d0 + F_pull ^ 2 / (2 * K) + D_dil_val = 2 * w * D.A ∧
    -- (2) Exact two-term nonnegative-square deficit identity (eq. 2.23)
    B_alpha w α K D.A d0 U_rough - F_pull =
      ((F_pull - S_alpha α K U_rough) ^ 2 + 2 * K * D_dil_val) /
        (2 * (α * K * d0 + S_alpha α K U_rough)) ∧
    -- (3) Patch-wise ceiling & equality iff F_pull = S_α ∧ D_dil = 0 (eq. 2.24)
    (0 ≤ D_dil_val →
      F_pull ≤ B_alpha w α K D.A d0 U_rough ∧
      (F_pull = B_alpha w α K D.A d0 U_rough ↔
        F_pull = S_alpha α K U_rough ∧ D_dil_val = 0)) := by
  intro D_dil_val
  have h1c := (door1_thm_1c_jkr_full D).1
  have h_virial : E_jkr E_star d Ω h 1 - α * p_dot_h + D_dil_val = 2 * w * D.A := by
    dsimp only [D_dil_val, D_dil]
    rw [← h_euler]
    linarith
  have hquad := thm3a_virial_quadratic h_virial h_pyth h_pair
  refine ⟨hquad, thm3a_nonneg_square_deficit hα hK hU hden hquad, fun hD =>
    thm3a_bound_and_equality hα hK hU hden hD hquad⟩

/-- Reduced Galin calculation and conditional conical bound using the
stiffness, mean and conical constants in the input record. -/
theorem door1_thm_3b_and_cor1_full {E_star w : ℝ} (hE : 0 < E_star) (hw : 0 < w)
    (D : EllipticalGalinJohnsonData E_star hE) :
    -- (1) Exact closed-form d_0 and U_rough for every ellipsoid and elliptical patch (eqs. 2.25-2.26)
    (∀ r1 r2 a g : ℝ, 0 < r1 → 0 < r2 → 0 < a → 0 < g → g ≤ 1 →
      let m := 1 - g ^ 2
      let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
      let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
      D.d0_ellip r1 r2 a g = (a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹) ∧
      sSup (galinValues E_star r1 r2 a g) = (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2 ∧
      B_alpha w 2 (D.K_ellip a g) (Real.pi * g * a ^ 2) (D.d0_ellip r1 r2 a g)
        (sSup (galinValues E_star r1 r2 a g)) = B2_ellipsoid w r1 r2 g) ∧
    -- (2) Uniform strict global ceiling < (3/2) π w √(R1 R2) for every anisotropic ellipsoid R2 < R1
    (∀ r1 r2 : ℝ, 0 < r2 → r2 < r1 →
      ∃ M : ℝ, M < (3 / 2) * Real.pi * w * Real.sqrt (r1 * r2) ∧
        ∀ a g : ℝ, 0 < a → 0 < g → g ≤ 1 →
          B_alpha w 2 (D.K_ellip a g) (Real.pi * g * a ^ 2) (D.d0_ellip r1 r2 a g)
            (sSup (galinValues E_star r1 r2 a g)) ≤ M) ∧
    -- (3) Corollary 1 assuming the conical constants
    (∀ t : ℝ, 0 < t →
      ∀ a F_pull : ℝ, 0 < a →
        (1 + 2 * 1) * D.U_rough_cone a t + 1 * F_pull * D.d0_cone a t +
            F_pull ^ 2 / (2 * D.K_cone a) = 2 * w * (Real.pi * a ^ 2) →
          F_pull ≤ 54 * w ^ 2 / (Real.pi * E_star * t ^ 3)) := by
  have hpart1 : ∀ r1 r2 a g : ℝ, 0 < r1 → 0 < r2 → 0 < a → 0 < g → g ≤ 1 →
      let m := 1 - g ^ 2
      let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
      let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
      D.d0_ellip r1 r2 a g = (a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹) ∧
      sSup (galinValues E_star r1 r2 a g) = (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2 ∧
      B_alpha w 2 (D.K_ellip a g) (Real.pi * g * a ^ 2) (D.d0_ellip r1 r2 a g)
        (sSup (galinValues E_star r1 r2 a g)) = B2_ellipsoid w r1 r2 g := by
    intro r1 r2 a g hr1 hr2 ha hg0 hg1 m k1 k2
    have hd0 : D.d0_ellip r1 r2 a g = (a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹) := by
      rw [D.d0_ellip_eq r1 r2 a g hr1 hr2 ha hg0 hg1]
      ring
    have hU : sSup (galinValues E_star r1 r2 a g) =
        (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2 :=
      (galin_maximum hE ha hg0 hg1 r1 r2).csSup_eq
    have hB : B_alpha w 2 (D.K_ellip a g) (Real.pi * g * a ^ 2) (D.d0_ellip r1 r2 a g)
        (sSup (galinValues E_star r1 r2 a g)) = B2_ellipsoid w r1 r2 g := by
      rw [D.K_ellip_eq a g ha hg0 hg1, hd0, hU]
      unfold B2_ellipsoid
      have hinv := thm3a_alpha2_scale_and_modulus_invariant
        (w := w) (K := Real.pi / ellipticK m) (A := Real.pi * g)
        (d0 := (1 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹))
        (U_rough := (8 * Real.pi / 45) * ellipQuadForm m k1 k2) ha hE
      convert hinv using 1
      congr 1 <;> ring
    exact ⟨hd0, hU, hB⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro r1 r2 hr2 hr12
    obtain ⟨M, hM_lt, hM_le⟩ := theorem_3b_strict_anisotropy_sup hw hr2 hr12
    refine ⟨M, hM_lt, ?_⟩
    intro a g ha hg0 hg1
    have hr1 : 0 < r1 := lt_trans hr2 hr12
    rw [(hpart1 r1 r2 a g hr1 hr2 ha hg0 hg1).2.2]
    exact hM_le g ⟨hg0, hg1⟩
  · intro t ht a F_pull ha hq
    rw [D.K_cone_eq a ha, D.d0_cone_eq a t ha ht, D.U_rough_cone_eq a t ha ht] at hq
    have hc := cor1_conical_jkr hE hw ht
    exact hc.2.1 a F_pull ha ((hc.1 a F_pull ha).mp hq)

/-- Rearrangement and disk hypotheses give the isoperimetric bound.
Strict subadditivity uses Hilbert projection and the overlap argument
of CapacityProjection. The disk formula supplies finiteness on balls. -/
theorem door1_thm_4c_and_2d_full {E_star : ℝ} (hE : 0 < E_star)
    (D : FractionalRearrangementRieszData E_star hE) :
    -- (1) Left-hand Pólya–Szegő disk lower bound
    (∀ Ω : Set R2, 0 < volume Ω → volume Ω < ⊤ →
      ENNReal.ofReal (2 * E_star * Real.sqrt ((volume Ω).toReal / Real.pi)) ≤ K_varENN E_star Ω) ∧
    -- (2) Frank–Seiringer equality rigidity for nonnegative L⁴ minimizers
    (∀ (Ω : Set R2) (v : R2 → ℝ), 0 < volume Ω → volume Ω < ⊤ →
      Measurable v → MemLp v 4 volume → (∀ x, 0 ≤ v x) →
      (∀ᵐ x ∂(volume.restrict Ω), 1 ≤ v x) →
      2 * U_elENN E_star v = ENNReal.ofReal (2 * E_star * Real.sqrt ((volume Ω).toReal / Real.pi)) →
      ∃ x0 : R2, v =ᵐ[volume] (fun x => D.rearrange v (x - x0))) ∧
    -- (3) Right-hand STRICT N-island subadditivity (N ≥ 2)
    (∀ (N : ℕ) (E : Fin N → Set R2) (i0 i1 : Fin N), i0 ≠ i1 →
      0 < K_varENN E_star (E i0) → 0 < K_varENN E_star (E i1) →
      (∀ i : Fin N, K_varENN E_star (E i) ≠ ⊤) →
      K_varENN E_star (⋃ i : Fin N, E i) < ∑ i : Fin N, K_varENN E_star (E i)) ∧
    -- (4) Theorem 2(d) congruent circular fibril N^{1/4} energy-balance ceiling
    (∀ (N : ℕ), 2 ≤ N → ∀ (w a0 : ℝ) (c : Fin N → R2), 0 < w → 0 < a0 →
      let a1 := a0 * (N : ℝ) ^ (-(1 / 2 : ℝ))
      let E : Fin N → Set R2 := fun i => Metric.ball (c i) a1
      F_EB w (K_varENN E_star (⋃ i : Fin N, E i)).toReal (Real.pi * a0 ^ 2) <
        (N : ℝ) ^ ((1 / 4 : ℝ)) * F_Kendall E_star w a0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Helper: volume of open disk B(0, a) in R2 is π a^2!
  have hvol_ball : ∀ (x0 : R2) (a : ℝ), 0 ≤ a →
      volume (Metric.ball x0 a) = ENNReal.ofReal (Real.pi * a ^ 2) := by
    intro x0 a ha
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
    rw [hgam, div_one, Real.sq_sqrt (le_of_lt hpi)]
    rw [ENNReal.ofReal_mul (le_of_lt hpi), mul_comm (ENNReal.ofReal Real.pi), ENNReal.ofReal_pow ha]
  -- Helper: positive part max(v, 0) lowers U_elENN (1-Lipschitz contraction!)
  have hpos_part_le : ∀ v : R2 → ℝ, U_elENN E_star (fun x => max (v x) 0) ≤ U_elENN E_star v := by
    intro v
    unfold U_elENN U_gagENN gagliardoEnergyENN
    refine mul_le_mul' le_rfl ?_
    refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have habs : |max (v x) 0 - max (v y) 0| ≤ |v x - v y| := by
      rcases le_total (v x) 0 with hx | hx <;> rcases le_total (v y) 0 with hy | hy
      · simp [max_eq_right hx, max_eq_right hy]
      · simp only [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp only [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
        rw [abs_of_nonneg (by linarith)]; linarith
      · simp [max_eq_left hx, max_eq_left hy]
    dsimp only
    nlinarith [sq_abs (max (v x) 0 - max (v y) 0), sq_abs (v x - v y),
      abs_nonneg (max (v x) 0 - max (v y) 0), abs_nonneg (v x - v y)]
  -- Part (1): Left-hand Pólya–Szegő bound
  have hpart1 : ∀ Ω : Set R2, 0 < volume Ω → volume Ω < ⊤ →
      ENNReal.ofReal (2 * E_star * Real.sqrt ((volume Ω).toReal / Real.pi)) ≤ K_varENN E_star Ω := by
    intro Ω hΩ_pos hΩ_fin
    set A := (volume Ω).toReal
    have hA_pos : 0 < A := ENNReal.toReal_pos (ne_of_gt hΩ_pos) (ne_of_lt hΩ_fin)
    set a := Real.sqrt (A / Real.pi)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hA_pos hpi)
    have hvol_eq : volume (Metric.ball (0 : R2) a) = volume Ω := by
      rw [hvol_ball 0 a (le_of_lt ha_pos)]
      have hsq : Real.pi * a ^ 2 = A := by
        dsimp only [a]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hpi]
      rw [hsq, ENNReal.ofReal_toReal (ne_of_lt hΩ_fin)]
    rw [← D.disk_stiffness 0 a ha_pos]
    unfold K_varENN
    refine mul_le_mul' le_rfl ?_
    refine le_iInf fun v => le_iInf fun hv_m => le_iInf fun hv_lp => le_iInf fun hv_ge => ?_
    set vp : R2 → ℝ := fun x => max (v x) 0
    have hvp_m : Measurable vp := hv_m.max measurable_const
    have hvp_nn : ∀ x, 0 ≤ vp x := fun x => le_max_right _ _
    have hvp_lp : MemLp vp 4 volume := by
      refine hv_lp.mono hvp_m.aestronglyMeasurable ?_
      filter_upwards with x
      simp only [Real.norm_eq_abs, vp]
      rcases le_total (v x) 0 with hx | hx
      · simp [max_eq_right hx]
      · simp [max_eq_left hx, abs_of_nonneg hx]
    have hvp_ge : ∀ᵐ x ∂(volume.restrict Ω), 1 ≤ vp x := by
      filter_upwards [hv_ge] with x hx
      exact le_trans hx (le_max_left _ _)
    have hvs_m : Measurable (D.rearrange vp) := D.rearrange_measurable vp hvp_m
    have hvs_lp : MemLp (D.rearrange vp) 4 volume := D.rearrange_memLp vp hvp_lp
    have hvs_ge : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : R2) a)), 1 ≤ D.rearrange vp x :=
      D.rearrange_ge_one_on_disk vp Ω a hvp_m hvp_nn hvp_ge ha_pos (le_of_eq hvol_eq)
    calc (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
            (_ : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : R2) a)), 1 ≤ w x), U_elENN E_star w)
        ≤ U_elENN E_star (D.rearrange vp) :=
          iInf_le_of_le (D.rearrange vp) (iInf_le_of_le hvs_m (iInf_le_of_le hvs_lp (iInf_le _ hvs_ge)))
      _ ≤ U_elENN E_star vp := D.almgren_lieb_le vp hvp_m hvp_nn
      _ ≤ U_elENN E_star v := hpos_part_le v
  -- Part (3): Strict N-island subadditivity
  have hpart3 : ∀ (N : ℕ) (E : Fin N → Set R2) (i0 i1 : Fin N), i0 ≠ i1 →
      0 < K_varENN E_star (E i0) → 0 < K_varENN E_star (E i1) →
      (∀ i : Fin N, K_varENN E_star (E i) ≠ ⊤) →
      K_varENN E_star (⋃ i : Fin N, E i) < ∑ i : Fin N, K_varENN E_star (E i) := by
    intro N E i0 i1 h01 hK0_pos hK1_pos hfin_all
    exact HdotHalf.strict_capacity_union D.toFractionalSobolevData E i0 i1 h01
      hK0_pos hK1_pos hfin_all
  refine ⟨hpart1, ?_, hpart3, ?_⟩
  · -- Part (2): Frank–Seiringer equality rigidity
    intro Ω v hΩ_pos hΩ_fin hv_m hv_lp hv_nn hv_ge heq
    set A := (volume Ω).toReal
    have hA_pos : 0 < A := ENNReal.toReal_pos (ne_of_gt hΩ_pos) (ne_of_lt hΩ_fin)
    set a := Real.sqrt (A / Real.pi)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hA_pos hpi)
    have hvol_eq : volume (Metric.ball (0 : R2) a) = volume Ω := by
      rw [hvol_ball 0 a (le_of_lt ha_pos)]
      have hsq : Real.pi * a ^ 2 = A := by
        dsimp only [a]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hpi]
      rw [hsq, ENNReal.ofReal_toReal (ne_of_lt hΩ_fin)]
    have hvs_m := D.rearrange_measurable v hv_m
    have hvs_lp := D.rearrange_memLp v hv_lp
    have hvs_ge := D.rearrange_ge_one_on_disk v Ω a hv_m hv_nn hv_ge ha_pos (le_of_eq hvol_eq)
    have h2vs_ge : ENNReal.ofReal (2 * E_star * a) ≤ 2 * U_elENN E_star (D.rearrange v) := by
      rw [← D.disk_stiffness 0 a ha_pos]
      unfold K_varENN
      gcongr
      exact iInf_le_of_le (D.rearrange v) (iInf_le_of_le hvs_m (iInf_le_of_le hvs_lp (iInf_le _ hvs_ge)))
    have h2v_le : 2 * U_elENN E_star (D.rearrange v) ≤ 2 * U_elENN E_star v := by
      gcongr; exact D.almgren_lieb_le v hv_m hv_nn
    have h2eq : 2 * U_elENN E_star (D.rearrange v) = 2 * U_elENN E_star v :=
      le_antisymm h2v_le (heq ▸ h2vs_ge)
    have hUeq : U_elENN E_star (D.rearrange v) = U_elENN E_star v := by
      have h2ne0 : (2 : ENNReal) ≠ 0 := by norm_num
      have h2netop : (2 : ENNReal) ≠ ⊤ := by norm_num
      exact (ENNReal.mul_right_inj h2ne0 h2netop).mp h2eq
    have hUfin : U_elENN E_star v < ⊤ := by
      by_contra htop
      have htop' : U_elENN E_star v = ⊤ := top_le_iff.mp (not_lt.mp htop)
      rw [htop', ENNReal.mul_top (by norm_num)] at heq
      exact ENNReal.top_ne_ofReal heq
    have hv_nz : ¬ (v =ᵐ[volume] 0) := by
      intro h0
      have h0_res : v =ᵐ[volume.restrict Ω] 0 := ae_restrict_of_ae h0
      have hcontra : ∀ᵐ x ∂(volume.restrict Ω), False := by
        filter_upwards [hv_ge, h0_res] with x hx1 hx0
        have h0x : v x = 0 := hx0
        linarith
      have hzero : volume Ω = 0 := by
        have := ae_iff.mp hcontra
        simpa [Measure.restrict_apply_univ] using this
      exact (ne_of_gt hΩ_pos) hzero
    exact D.frank_seiringer_rigidity v hv_m hv_lp hv_nn hv_nz hUfin hUeq
  · -- Part (4): Theorem 2(d) congruent circular fibril N^{1/4} ceiling!
    intro N hN w a0 c hw ha0 a1 E
    have hN_pos : 0 < N := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have ha1_pos : 0 < a1 := mul_pos ha0 (Real.rpow_pos_of_pos hNR_pos _)
    have hKi : ∀ i : Fin N, K_varENN E_star (E i) = ENNReal.ofReal (2 * E_star * a1) :=
      fun i => D.disk_stiffness (c i) a1 ha1_pos
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hK_pos_i : ∀ i : Fin N, 0 < K_varENN E_star (E i) := fun i => by
      rw [hKi i]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hK_fin_i : ∀ i : Fin N, K_varENN E_star (E i) ≠ ⊤ := fun i => by
      rw [hKi i]; exact ENNReal.ofReal_ne_top
    have hlt := hpart3 N E i0 i1 h01 (hK_pos_i i0) (hK_pos_i i1) hK_fin_i
    have hsum_eq : ∑ i : Fin N, K_varENN E_star (E i) =
        ENNReal.ofReal (2 * E_star * a0 * (N : ℝ) ^ ((1 / 2 : ℝ))) := by
      simp_rw [hKi]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (le_of_lt hNR_pos)]
      congr 1
      dsimp only [a1]
      have hpow : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ ((1 / 2 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNR_pos]; norm_num
      calc (N : ℝ) * (2 * E_star * (a0 * (N : ℝ) ^ (-(1 / 2 : ℝ))))
          = 2 * E_star * a0 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = 2 * E_star * a0 * (N : ℝ) ^ ((1 / 2 : ℝ)) := by rw [hpow]
    rw [hsum_eq] at hlt
    have hK_real_lt : (K_varENN E_star (⋃ i : Fin N, E i)).toReal <
        2 * E_star * a0 * (N : ℝ) ^ ((1 / 2 : ℝ)) := by
      have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    unfold F_EB F_Kendall
    have hN14_pos : 0 < (N : ℝ) ^ ((1 / 4 : ℝ)) := Real.rpow_pos_of_pos hNR_pos _
    have hrhs_sq : ((N : ℝ) ^ ((1 / 4 : ℝ)) * Real.sqrt (8 * Real.pi * E_star * w * a0 ^ 3)) ^ 2 =
        4 * w * (2 * E_star * a0 * (N : ℝ) ^ ((1 / 2 : ℝ))) * (Real.pi * a0 ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((N : ℝ) ^ ((1 / 4 : ℝ))) 2,
          ← Real.rpow_mul (le_of_lt hNR_pos)]
      norm_num; ring
    rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hN14_pos) (Real.sqrt_nonneg _)), hrhs_sq]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hfac : 0 < 4 * w * (Real.pi * a0 ^ 2) := by positivity
    nlinarith

/-! ## 6. Theorem 6(a) 2D Polar Convexity Equivalence ($|\mathbf{q}|f(\theta)$ convex $\iff f'' + f \ge 0$) -/

/-- **Theorem 6(a)(iii) Step 3 (Exact 2D Polar Convexity Equivalence, PDF p. 18):**
For any smooth $2\pi$-periodic positive angular stiffness $f : \mathbb{R} \to \mathbb{R}$,
along any line $\mathbf{q}(t) = r_0 (\cos\theta_0, \sin\theta_0) + t (-\sin\theta_0, \cos\theta_0)$
orthogonal to $\hat{\mathbf{q}}_0 = (\cos\theta_0, \sin\theta_0)$ ($r_0 > 0$), the 1-homogeneous
symbol $F(r\cos\theta, r\sin\theta) = r f(\theta)$ has exact second directional derivative at $t = 0$:
$$\left.\frac{d^2}{dt^2}\Big(\sqrt{r_0^2 + t^2}\,f(\theta_0 + \arctan(t/r_0))\Big)\right|_{t=0}
  = \frac{f''(\theta_0) + f(\theta_0)}{r_0}.$$
Consequently, this transverse second derivative is nonnegative at every $(r_0, \theta_0)$
if and only if $f''(\theta) + f(\theta) \ge 0$ for all $\theta$! -/
theorem door1_thm_6a_polar_convexity_deriv2 {f : ℝ → ℝ} {r0 θ0 f' f'' : ℝ}
    (hr0 : 0 < r0)
    (hf1 : ∀ᶠ θ in 𝓝 θ0, HasDerivAt f (deriv f θ) θ)
    (hf'_val : deriv f θ0 = f')
    (hf2 : HasDerivAt (deriv f) f'' θ0) :
    let g : ℝ → ℝ := fun t => Real.sqrt (r0 ^ 2 + t ^ 2) * f (θ0 + Real.arctan (t / r0))
    HasDerivAt g f' 0 ∧
    HasDerivAt (deriv g) ((f'' + f θ0) / r0) 0 ∧
    (0 ≤ (f'' + f θ0) / r0 ↔ 0 ≤ f'' + f θ0) := by
  intro g
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  -- First compute deriv g t for t near 0 explicitly!
  have hθ_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => θ0 + Real.arctan (s / r0)) (r0 / (r0 ^ 2 + t ^ 2)) t := by
    intro t
    have hdiv : HasDerivAt (fun s : ℝ => s / r0) (1 / r0) t := (hasDerivAt_id t).div_const r0
    have hatan : HasDerivAt (fun s : ℝ => Real.arctan (s / r0))
        ((1 / (1 + (t / r0) ^ 2)) * (1 / r0)) t :=
      HasDerivAt.comp (h := fun s : ℝ => s / r0) (h₂ := Real.arctan) t (Real.hasDerivAt_arctan (t / r0)) hdiv
    have hsimp : (1 / (1 + (t / r0) ^ 2)) * (1 / r0) = r0 / (r0 ^ 2 + t ^ 2) := by
      have hpos : 0 < r0 ^ 2 + t ^ 2 := by positivity
      field_simp [hr0_ne, ne_of_gt hpos]
    rw [hsimp] at hatan
    exact hatan.const_add θ0
  have hsqrt_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => Real.sqrt (r0 ^ 2 + s ^ 2)) (t / Real.sqrt (r0 ^ 2 + t ^ 2)) t := by
    intro t
    have hsq0 : HasDerivAt (fun s : ℝ => r0 ^ 2 + s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t :=
      (hasDerivAt_pow 2 t).const_add (r0 ^ 2)
    have hsq : HasDerivAt (fun s : ℝ => r0 ^ 2 + s ^ 2) (2 * t) t := by
      convert hsq0 using 1; norm_num
    have hpos : 0 < r0 ^ 2 + t ^ 2 := by positivity
    have hrt : HasDerivAt (fun s : ℝ => (r0 ^ 2 + s ^ 2) ^ ((1 / 2 : ℝ)))
        ((2 * t) * (1 / 2 : ℝ) * (r0 ^ 2 + t ^ 2) ^ ((1 / 2 : ℝ) - 1)) t :=
      hsq.rpow_const (Or.inl (ne_of_gt hpos))
    have hrt' : HasDerivAt (fun s : ℝ => Real.sqrt (r0 ^ 2 + s ^ 2))
        ((2 * t) * (1 / 2 : ℝ) * (r0 ^ 2 + t ^ 2) ^ ((1 / 2 : ℝ) - 1)) t := by
      simpa only [Real.sqrt_eq_rpow] using hrt
    convert hrt' using 1
    rw [Real.sqrt_eq_rpow, show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt hpos)]
    ring
  have hθ_cont : ContinuousAt (fun t : ℝ => θ0 + Real.arctan (t / r0)) 0 :=
    (hθ_deriv 0).continuousAt
  have hθ0 : θ0 + Real.arctan (0 / r0) = θ0 := by simp
  have hg_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt g
        ((t / Real.sqrt (r0 ^ 2 + t ^ 2)) * f (θ0 + Real.arctan (t / r0)) +
         (r0 / Real.sqrt (r0 ^ 2 + t ^ 2)) * deriv f (θ0 + Real.arctan (t / r0))) t := by
    have hev := hθ_cont.eventually (by rwa [hθ0] : ∀ᶠ θ in 𝓝 (θ0 + Real.arctan (0 / r0)), HasDerivAt f (deriv f θ) θ)
    filter_upwards [hev] with t ht
    have hcomp : HasDerivAt (fun s : ℝ => f (θ0 + Real.arctan (s / r0)))
        (deriv f (θ0 + Real.arctan (t / r0)) * (r0 / (r0 ^ 2 + t ^ 2))) t :=
      HasDerivAt.comp (h := fun s : ℝ => θ0 + Real.arctan (s / r0)) (h₂ := f) t ht (hθ_deriv t)
    have hprod := (hsqrt_deriv t).mul hcomp
    convert hprod using 1
    have hpos : 0 < r0 ^ 2 + t ^ 2 := by positivity
    have hs_pos : 0 < Real.sqrt (r0 ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (r0 ^ 2 + t ^ 2) * Real.sqrt (r0 ^ 2 + t ^ 2) = r0 ^ 2 + t ^ 2 :=
      Real.mul_self_sqrt (le_of_lt hpos)
    have hterm : Real.sqrt (r0 ^ 2 + t ^ 2) * (deriv f (θ0 + Real.arctan (t / r0)) * (r0 / (r0 ^ 2 + t ^ 2))) =
        (r0 / Real.sqrt (r0 ^ 2 + t ^ 2)) * deriv f (θ0 + Real.arctan (t / r0)) := by
      have hs_ne : Real.sqrt (r0 ^ 2 + t ^ 2) ≠ 0 := ne_of_gt hs_pos
      have hpos_ne : r0 ^ 2 + t ^ 2 ≠ 0 := ne_of_gt hpos
      field_simp [hs_ne, hpos_ne]
      rw [Real.sq_sqrt (le_of_lt hpos)]
    rw [hterm]
  have hg_deriv0 : HasDerivAt g f' 0 := by
    have h0 := hg_deriv_ev.self_of_nhds
    have hval : (0 / Real.sqrt (r0 ^ 2 + 0 ^ 2)) * f (θ0 + Real.arctan (0 / r0)) +
        (r0 / Real.sqrt (r0 ^ 2 + 0 ^ 2)) * deriv f (θ0 + Real.arctan (0 / r0)) = f' := by
      simp [Real.sqrt_sq (le_of_lt hr0), div_self hr0_ne, hf'_val]
    rwa [hval] at h0
  -- Differentiate the explicit expression for deriv g at t = 0!
  have hterm1 : HasDerivAt (fun t : ℝ => (t / Real.sqrt (r0 ^ 2 + t ^ 2)) * f (θ0 + Real.arctan (t / r0)))
      (f θ0 / r0) 0 := by
    have hq : HasDerivAt (fun t : ℝ => t / Real.sqrt (r0 ^ 2 + t ^ 2)) (1 / r0) 0 := by
      have hdiv := (hasDerivAt_id (0 : ℝ)).div (hsqrt_deriv 0)
        (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
      have hval : (1 * Real.sqrt (r0 ^ 2 + (0 : ℝ) ^ 2) - (0 : ℝ) * (0 / Real.sqrt (r0 ^ 2 + (0 : ℝ) ^ 2))) /
          Real.sqrt (r0 ^ 2 + (0 : ℝ) ^ 2) ^ 2 = 1 / r0 := by
        have hsq0 : Real.sqrt (r0 ^ 2 + (0 : ℝ) ^ 2) = r0 := by simp [Real.sqrt_sq (le_of_lt hr0)]
        rw [hsq0]; field_simp [hr0_ne]; ring
      exact hval ▸ hdiv
    have hθ_deriv0 : HasDerivAt (fun s : ℝ => θ0 + Real.arctan (s / r0)) (1 / r0) 0 := by
      have h0 := hθ_deriv 0
      have hval : r0 / (r0 ^ 2 + (0 : ℝ) ^ 2) = 1 / r0 := by field_simp [hr0_ne]; ring
      rwa [hval] at h0
    have hf0 : HasDerivAt (fun t : ℝ => f (θ0 + Real.arctan (t / r0))) (f' * (1 / r0)) 0 := by
      have h1 : HasDerivAt f f' (θ0 + Real.arctan (0 / r0)) := by
        rw [hθ0, ← hf'_val]; exact hf1.self_of_nhds
      exact HasDerivAt.comp (h := fun s : ℝ => θ0 + Real.arctan (s / r0)) (h₂ := f) 0 h1 hθ_deriv0
    convert hq.mul hf0 using 1
    simp; ring
  have hterm2 : HasDerivAt (fun t : ℝ => (r0 / Real.sqrt (r0 ^ 2 + t ^ 2)) * deriv f (θ0 + Real.arctan (t / r0)))
      (f'' / r0) 0 := by
    have hq : HasDerivAt (fun t : ℝ => r0 / Real.sqrt (r0 ^ 2 + t ^ 2)) 0 0 := by
      have hdiv := (hasDerivAt_const (0 : ℝ) r0).div (hsqrt_deriv 0)
        (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
      convert hdiv using 1
      simp
    have hθ_deriv0 : HasDerivAt (fun s : ℝ => θ0 + Real.arctan (s / r0)) (1 / r0) 0 := by
      have h0 := hθ_deriv 0
      have hval : r0 / (r0 ^ 2 + (0 : ℝ) ^ 2) = 1 / r0 := by field_simp [hr0_ne]; ring
      rwa [hval] at h0
    have hdf0 : HasDerivAt (fun t : ℝ => deriv f (θ0 + Real.arctan (t / r0))) (f'' * (1 / r0)) 0 := by
      have h2 : HasDerivAt (deriv f) f'' (θ0 + Real.arctan (0 / r0)) := by
        rw [hθ0]; exact hf2
      exact HasDerivAt.comp (h := fun s : ℝ => θ0 + Real.arctan (s / r0)) (h₂ := deriv f) 0 h2 hθ_deriv0
    convert hq.mul hdf0 using 1
    have hsq0 : Real.sqrt (r0 ^ 2 + (0 : ℝ) ^ 2) = r0 := by simp [Real.sqrt_sq (le_of_lt hr0)]
    rw [hsq0, div_self hr0_ne]; ring
  have hsum : HasDerivAt (fun t : ℝ =>
      (t / Real.sqrt (r0 ^ 2 + t ^ 2)) * f (θ0 + Real.arctan (t / r0)) +
      (r0 / Real.sqrt (r0 ^ 2 + t ^ 2)) * deriv f (θ0 + Real.arctan (t / r0)))
      ((f'' + f θ0) / r0) 0 := by
    convert hterm1.add hterm2 using 1
    ring
  have hg_deriv2 : HasDerivAt (deriv g) ((f'' + f θ0) / r0) 0 := by
    apply hsum.congr_of_eventuallyEq
    filter_upwards [hg_deriv_ev] with t ht
    exact ht.deriv
  refine ⟨hg_deriv0, hg_deriv2, ?_⟩
  exact ⟨fun h => by nlinarith [div_mul_cancel₀ (f'' + f θ0) hr0_ne, mul_nonneg h (le_of_lt hr0)],
         fun h => div_nonneg h (le_of_lt hr0)⟩

end AdhesionContactLaw
