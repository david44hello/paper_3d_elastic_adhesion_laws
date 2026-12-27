-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.IsotropicLayers
public import AdhesionContactLaw.Paper.FiniteRange
@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw.Paper
open Cohesive

private theorem aniso_tabor_chain (FS : FourierScaling2D) {γ : R2 → ℝ}
    (hγ : ∀ t : ℝ, 0 < t → ∀ q, γ (t • q) = γ q) {d α ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_hom : ∀ (lam : ℝ), 0 < lam → ∀ y : R2, h (lam⁻¹ • y) = lam ^ (-α) * h y)
    (hφ_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      DifferentiableAt ℝ φ (u y + lam ^ (-α) * h y - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(α * h y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + lam ^ (-α) * h y - d) * ((-α * lam ^ (-α - 1)) * h y)‖ ≤ bound y)
    (h_stat : IsLocalMin (fun lam : ℝ => U_el_aniso γ (FS.F (dilate lam u)) + Phi_cohesive φ (dilate lam u) h d) 1 ∨
      HasDerivAt (fun lam : ℝ => U_el_aniso γ (FS.F (dilate lam u)) + Phi_cohesive φ (dilate lam u) h d) 0 1) :
    U_el_aniso γ (FS.F u) - α * ∫ x : R2, p x * h x = 2 * U_adh φ u h d := by
  have hdiff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + lam ^ (-α) * h y - d) * ((-α * lam ^ (-α - 1)) * h y)) lam := by
    filter_upwards [hφ_diff] with y hy lam hlam
    have hlam_pos : 0 < lam := by
      rw [Metric.mem_ball, Real.dist_eq] at hlam
      linarith [(abs_lt.mp hlam).1]
    have hev : (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d)) =ᶠ[𝓝 lam]
        (fun s : ℝ => φ (u y + s ^ (-α) * h y - d)) := by
      filter_upwards [eventually_gt_nhds hlam_pos] with s hs
      rw [h_hom s hs y]
    have hpow : HasDerivAt (fun s : ℝ => s ^ (-α)) (-α * lam ^ (-α - 1)) lam :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlam_pos))
    have hin : HasDerivAt (fun s : ℝ => u y + s ^ (-α) * h y - d) ((-α * lam ^ (-α - 1)) * h y) lam := by
      simpa using ((hpow.mul_const (h y)).const_add (u y)).sub_const d
    have hcomp : HasDerivAt (fun s : ℝ => φ (u y + s ^ (-α) * h y - d))
        (deriv φ (u y + lam ^ (-α) * h y - d) * ((-α * lam ^ (-α - 1)) * h y)) lam :=
      HasDerivAt.comp (h₂ := φ) lam (hy lam hlam).hasDerivAt hin
    exact hcomp.congr_of_eventuallyEq hev
  have h_phi_deriv : HasDerivAt (fun lam : ℝ => ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y))) 1 := by
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball (1 : ℝ) ε) (Metric.ball_mem_nhds 1 hε)
      h_meas (by simpa using h_int_phi)
      (by
        convert h_meas' using 2 with y
        simp only [Real.one_rpow, one_mul, mul_one, neg_mul])
      h_dom h_bound_int hdiff
    convert hres.2 using 1
    congr 1; ext y; simp only [Real.one_rpow, one_mul]; ring
  have hU_deriv : HasDerivAt (fun lam : ℝ => U_el_aniso γ (FS.F (dilate lam u))) (-(U_el_aniso γ (FS.F u))) 1 := by
    have hev : (fun lam : ℝ => U_el_aniso γ (FS.F (dilate lam u))) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el_aniso γ (FS.F u)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [FS.dilate_eq _ _ hlam, U_el_aniso_dilate hγ _ hlam]
    exact (by simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (U_el_aniso γ (FS.F u)) :
      HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el_aniso γ (FS.F u)) (-(U_el_aniso γ (FS.F u))) 1).congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1; norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPi_deriv := hU_deriv.add hPhi_deriv
  have hzero : -(U_el_aniso γ (FS.F u)) + ((-2) * Phi_cohesive φ u h d +
      ∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y))) = 0 := by
    rcases h_stat with hloc | hst
    · exact hloc.hasDerivAt_eq_zero hPi_deriv
    · exact hPi_deriv.unique hst
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y)) =
      α * ∫ x : R2, p x * h x := by
    rw [← integral_const_mul]
    congr 1; ext x; rw [hp x]; ring
  rw [hp_int] at hzero
  unfold U_adh
  linarith


/-- All-Tabor virial balance for positive homogeneous degree. Even a
profile with a cusp at the origin is allowed. The power weight in
differentiation is bounded uniformly on the actual interval. -/
theorem thm_6a_homogeneous_continuous (FS : FourierScaling2D) {γ : R2 → ℝ}
    (hγ : ∀ t : ℝ, 0 < t → ∀ q, γ (t • q) = γ q) {E d α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (he : ε < 1/2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hu : FiniteField u) (hh : Continuous h)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α*h x)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, u y + t^(-α)*h y - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      ‖deriv φ (u y + t^(-α)*h y - d) * h y‖ ≤ B y)
    (hs : AnisoEnergyMinimum FS γ E d A φ u h ∨ HasDerivAt (fun t => U_el_aniso γ (FS.F (dilate t u)) + Phi_cohesive φ (dilate t u) h d) 0 1) :
    let p := fun x => -deriv φ (u x + h x - d)
    Integrable (fun x => p x * h x) volume ∧
    U_el_aniso γ (FS.F u) - α * ∫ x, p x * h x = 2 * U_adh φ u h d := by
  intro p
  have hhom (t : ℝ) (ht : 0 < t) (x : R2) : h (t⁻¹ • x) = t^(-α)*h x := by
    rw [hom _ (inv_pos.mpr ht), Real.inv_rpow ht.le,Real.rpow_neg ht.le]
  let F := fun t : ℝ => fun y : R2 => φ (u y + h (t⁻¹ • y) - d)
  let G := fun t : ℝ => fun y : R2 =>
    deriv φ (u y + t^(-α)*h y - d) * ((-α*t^(-α-1))*h y)
  let C := α*(1/2:ℝ)^(-α-1)
  have hF (t : ℝ) : Measurable (F t) := hm.comp
    ((hu.1.add (hh.measurable.comp (by fun_prop))).sub measurable_const)
  have hgap := (hu.1.add hh.measurable).sub (measurable_const (a := d))
  have hph_int : Integrable (fun x => p x * h x) volume := by
    refine hb.mono' ((((measurable_deriv φ).comp hgap).neg.mul hh.measurable).aestronglyMeasurable) ?_
    filter_upwards [hdom] with y hy
    have h1 := hy 1 (Metric.mem_ball_self hε)
    simp only [Real.one_rpow, one_mul] at h1
    simpa [p, neg_mul, norm_neg] using h1
  refine ⟨hph_int, ?_⟩
  have hG : AEStronglyMeasurable (fun y => deriv φ (u y + h y - d) * (-(α*h y))) volume :=
    (((measurable_deriv φ).comp hgap).mul (measurable_const.mul hh.measurable).neg).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, ‖G t y‖ ≤ C*B y := by
    filter_upwards [hdom] with y hy t ht
    have ht' := pos_near_one he ht
    have hpos := (by norm_num : (0:ℝ)<1/2).trans ht'
    have hle : α*t^(-α-1) ≤ C := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) ht'.le (by linarith)) hα.le
    unfold G
    rw [mul_left_comm,neg_mul,norm_mul,norm_neg,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul hle (hy t ht) (norm_nonneg _) (by unfold C; positivity)
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      DifferentiableAt ℝ φ (u y + t^(-α)*h y - d) :=
    hwall.mono fun _ hy t ht => hp _ (hy t ht)
  apply aniso_tabor_chain FS hγ hε (by linarith) (fun _ => rfl) hhom hdiff
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hi hG (hb.const_mul C) hbound
  rcases hs with hmin | hst
  · left
    obtain ⟨η,hη,hl⟩ := hmin
    have hall : ∀ t ∈ Metric.ball (1 : ℝ) ε, Integrable (F t) volume := by
      apply near_integrable hε (by simpa [F] using hi : Integrable (F 1) volume)
        (hb.const_mul C) hF _ hbound
      filter_upwards [hdiff] with y hy t ht
      have ht' := (by norm_num : (0:ℝ)<1/2).trans (pos_near_one he ht)
      have hpow := Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht'.ne')
      have hx := ((hpow.mul_const (h y)).const_add (u y)).sub_const d
      apply ((hy t ht).hasDerivAt.comp t hx).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds ht'] with z hz
      simp only [F,Function.comp_def,hhom z hz y]
    filter_upwards [Metric.ball_mem_nhds (1:ℝ) hε,
      (strong_energy_dilate hu E).eventually (gt_mem_nhds hη)] with t ht hnear
    have hpt : 0 < t := (by norm_num : (0:ℝ) < 1/2).trans (pos_near_one he ht)
    have hone : dilate 1 u = u := by ext x; simp [dilate]
    rw [hone]
    refine hl _ ((dilation_motion hpt).finite hu) ?_ ?_ hnear
    · filter_upwards [(Measure.quasiMeasurePreserving_smul volume hpt.ne').ae hwall] with x hw
      have h0 := hw t ht
      rw [← hhom t hpt] at h0
      simpa [dilate,inv_smul_smul₀ hpt.ne'] using h0
    · simpa [F,dilate,inv_smul_smul₀ hpt.ne'] using (hall t ht).comp_smul hpt.ne'
  · exact Or.inr hst

end AdhesionContactLaw.Paper
