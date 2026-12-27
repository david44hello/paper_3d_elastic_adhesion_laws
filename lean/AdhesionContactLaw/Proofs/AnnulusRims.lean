-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.AnnulusCapacity
public import AdhesionContactLaw.Proofs.Theorem2
public import Mathlib.Analysis.Calculus.Monotone

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- At fixed outer radius one, shrinking the available support raises the
infimal energy and lowers the stiffness. -/
theorem annulus_antitone {E_star : ℝ} (hE : 0 < E_star) :
    AntitoneOn (fun r => K_ring E_star r 1) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hle : K_ringInvENN x 1 ≤ K_ringInvENN y 1 := by
    unfold K_ringInvENN
    refine le_iInf fun μ => le_iInf fun hμ => le_iInf fun hyμ => ?_
    have hxμ : μ (Set.Icc x 1)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (Set.Icc_subset_Icc_left hxy)) hyμ
    exact iInf_le_of_le μ (iInf_le_of_le hμ (iInf_le _ hxμ))
  exact div_le_div_of_nonneg_left hE.le (K_ringInvENN_toReal_pos hx.1 hx.2)
    (ENNReal.toReal_mono (K_ringInvENN_lt_top hy.1 hy.2).ne hle)

theorem annulus_ae_diff {E_star : ℝ} (hE : 0 < E_star) :
    ∀ᵐ ρ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      DifferentiableAt ℝ (fun r => K_ring E_star r 1) ρ := by
  have h := (annulus_antitone hE).neg.ae_differentiableWithinAt measurableSet_Ioo
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with ρ hρ hr
  simpa using (hρ.differentiableAt (Ioo_mem_nhds hr.1 hr.2)).neg

/-- At every differentiability point of the unit-outer-radius stiffness, recover
both partial derivatives and construct the positive displacement at onset.
The rate symbols are the normalized partial derivatives, with no thin-ring data. -/
theorem annulus_rim_response {E_star a b : ℝ} (hE : 0 < E_star)
    (hb : 0 < b) (hba : b < a)
    (hd : DifferentiableAt ℝ (fun r => K_ring E_star r 1) (b / a)) :
    let ρ := b / a
    let κ := fun r : ℝ => K_ring E_star r 1
    let Gout := (κ ρ - ρ * deriv κ ρ) / (4 * Real.pi * a)
    let Gin := -deriv κ ρ / (4 * Real.pi * b)
    HasDerivAt (fun t => K_ring E_star b t) (4 * Real.pi * a * Gout) a ∧
    HasDerivAt (fun t => K_ring E_star t a) (-(4 * Real.pi * b * Gin)) b ∧
    0 ≤ Gin ∧ Gin < Gout ∧
    ∀ w : ℝ, 0 < w →
      let d := Real.sqrt (w / Gout)
      let F := K_ring E_star b a * d
      max (d ^ 2 * Gout) (d ^ 2 * Gin) = w ∧
      F_EB w (K_ring E_star b a) (Real.pi * (a ^ 2 - b ^ 2)) < F ∧
      F = Real.sqrt (4 * w * K_ring E_star b a *
        (Real.pi * a ^ 2 - Real.pi * b ^ 2 * (Gin / Gout))) := by
  intro ρ κ Gout Gin
  have ha := hb.trans hba
  have hρ0 : 0 < ρ := div_pos hb ha
  have hρ1 : ρ < 1 := (div_lt_one ha).mpr hba
  have hκ_diff : HasDerivAt κ (deriv κ ρ) ρ := hd.hasDerivAt
  -- For b' near b, K_ring E* b' a = a * κ (b' / a)
  have hdb_scale : HasDerivAt (fun b' : ℝ => K_ring E_star b' a) (deriv κ ρ) b := by
    have hdiv : HasDerivAt (fun b' : ℝ => b' / a) (1 / a) b := (hasDerivAt_id b).div_const a
    have hcomp0 : HasDerivAt (fun b' : ℝ => κ (b' / a)) (deriv κ ρ * (1 / a)) b :=
      HasDerivAt.comp (h := fun b' : ℝ => b' / a) (h₂ := κ) b hκ_diff hdiv
    have hcomp : HasDerivAt (fun b' : ℝ => a * κ (b' / a)) (a * (deriv κ ρ * (1 / a))) b :=
      hcomp0.const_mul a
    have hsimp : a * (deriv κ ρ * (1 / a)) = deriv κ ρ := by field_simp [ne_of_gt ha]
    rw [hsimp] at hcomp
    apply hcomp.congr_of_eventuallyEq
    have hmem : Set.Ioo (0 : ℝ) a ∈ 𝓝 b := Ioo_mem_nhds hb hba
    filter_upwards [hmem] with b' hb'
    have hsc := K_ring_scale E_star ha (div_pos hb'.1 ha) ((div_lt_one ha).mpr hb'.2)
    rw [mul_div_cancel₀ _ (ne_of_gt ha), mul_one] at hsc
    exact hsc
  -- For a' near a, K_ring E* b a' = a' * κ (b / a')
  have hda_scale : HasDerivAt (fun a' : ℝ => K_ring E_star b a') (κ ρ - ρ * deriv κ ρ) a := by
    have hdiv : HasDerivAt (fun a' : ℝ => b / a') (-b / a ^ 2) a := by
      have hi := (hasDerivAt_inv (ne_of_gt ha)).const_mul b
      convert hi using 1
      · ext a'; rw [div_eq_mul_inv]
      · ring
    have hcomp0 : HasDerivAt (fun a' : ℝ => κ (b / a')) (deriv κ ρ * (-b / a ^ 2)) a :=
      HasDerivAt.comp (h := fun a' : ℝ => b / a') (h₂ := κ) a hκ_diff hdiv
    have hcomp : HasDerivAt (fun a' : ℝ => a' * κ (b / a'))
        (1 * κ ρ + a * (deriv κ ρ * (-b / a ^ 2))) a :=
      (hasDerivAt_id a).mul hcomp0
    have hsimp : 1 * κ ρ + a * (deriv κ ρ * (-b / a ^ 2)) = κ ρ - ρ * deriv κ ρ := by
      dsimp only [ρ]; field_simp [ne_of_gt ha]; ring
    rw [hsimp] at hcomp
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hba] with a' ha'
    have ha'0 : 0 < a' := lt_trans hb ha'
    have hsc := K_ring_scale E_star ha'0 (div_pos hb ha'0) ((div_lt_one ha'0).mpr ha')
    rw [mul_div_cancel₀ _ (ne_of_gt ha'0), mul_one] at hsc
    exact hsc
  have hπ := Real.pi_pos
  have hκ' : deriv κ ρ ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds hρ0 hρ1)]
    exact (annulus_antitone hE).derivWithin_nonpos
  have hGin : 0 ≤ Gin := div_nonneg (neg_nonneg.mpr hκ') (by positivity)
  have hGin_eq : Gin = -deriv κ ρ / (4 * Real.pi * a * ρ) := by
    have heq : a * ρ = b := mul_div_cancel₀ _ ha.ne'
    rw [mul_assoc (4 * Real.pi) a ρ, heq]
  have hkt := theorem_2c_Ktilde_deriv ha hρ0 hρ1 hκ_diff (G_out := Gout) rfl hGin_eq
  have hkt' := hkt.1.congr_of_eventuallyEq (f₁ := K_tilde_ring E_star) (by
    filter_upwards [Ioo_mem_nhds hρ0 hρ1] with r hr
    exact K_tilde_ring_eq_kappa E_star hr.1 hr.2)
  have hlt : Gin < Gout := hkt.2.mpr (by
    rw [hkt.1.deriv]
    exact theorem_2c_K_tilde_deriv_pos hE hρ0 hρ1 hkt')
  have hGout := hGin.trans_lt hlt
  refine ⟨?_, ?_, hGin, hlt, ?_⟩
  · rw [show 4 * Real.pi * a * Gout = κ ρ - ρ * deriv κ ρ from
      mul_div_cancel₀ _ (by positivity)]
    exact hda_scale
  · rw [show 4 * Real.pi * b * Gin = -deriv κ ρ from
      mul_div_cancel₀ _ (by positivity), neg_neg]
    exact hdb_scale
  intro w hw d F
  have hK : 0 < K_ring E_star b a := div_pos hE (K_ringInvENN_toReal_pos hb hba)
  have hdpos : 0 < d := Real.sqrt_pos.mpr (div_pos hw hGout)
  have hdon : d ^ 2 * Gout = w := by
    unfold d
    rw [Real.sq_sqrt (div_pos hw hGout).le, div_mul_cancel₀ _ hGout.ne']
  have hgap := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hdpos)
  have hon : max (d ^ 2 * Gout) (d ^ 2 * Gin) = w := by
    rw [max_eq_left hgap.le, hdon]
  have hsc : K_ring E_star b a = a * κ ρ := by
    have hs := K_ring_scale E_star ha hρ0 hρ1
    rw [show a * ρ = b from mul_div_cancel₀ _ ha.ne', mul_one] at hs
    exact hs
  have hbal : F ^ 2 / (2 * K_ring E_star b a) =
      2 * Real.pi * a ^ 2 * (d ^ 2 * Gout) - 2 * Real.pi * b ^ 2 * (d ^ 2 * Gin) := by
    have h1 : F ^ 2 / (2 * K_ring E_star b a) = d ^ 2 * K_ring E_star b a / 2 := by
      unfold F
      field_simp [hK.ne']
    rw [h1, hsc, hGin_eq, ← show a * ρ = b from mul_div_cancel₀ _ ha.ne']
    unfold Gout
    field_simp [hπ.ne', ha.ne', hρ0.ne']
    ring
  have he := theorem_2c_annulus_equiv hb hba hw hK (mul_pos hK hdpos).le
    (mul_nonneg (sq_nonneg d) hGin) hbal hon
  refine ⟨hon, he.1.mpr hgap, ?_⟩
  simpa only [mul_div_mul_left _ _ (sq_pos_of_pos hdpos).ne'] using he.2 hgap

end AdhesionContactLaw
