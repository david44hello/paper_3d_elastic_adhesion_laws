-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Paper.Cohesive
public import AdhesionContactLaw.Proofs.PatchField
public import AdhesionContactLaw.Proofs.WeakTest

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

open Cohesive HdotHalf

/-- Strength and energy bounds for a weak cohesive equilibrium.
The pressure is integrable over the face. Only smooth compact tests
are required in the distributional equilibrium equation. -/
theorem thm_5a_strength {E w σ : ℝ} (hE : 0 < E) (hw : 0 < w) (hσ : 0 < σ)
    (C : CoulombDualEstimate) {Ω : Set R2} (P : PatchInput Ω)
    (hm : MeasurableSet Ω) (hf : volume Ω ≠ ⊤)
    {p u : R2 → ℝ} (hu : FiniteField u) (hp : IntegrableOn p Ω volume)
    (hσp : ∀ x ∈ Ω, -p x ≤ σ)
    (hd : WeakTest.SmoothDensity) (hsmooth : WeakTest.SmoothBalance Ω p (B_el E u)) :
    let A := volume.real Ω
    let K := (K_varENN E Ω).toReal
    let F := -(∫ x in Ω, p x)
    F ≤ σ*A ∧
    (∀ Φ : R2 → ℝ, IntegrableOn Φ Ω volume → (∀ᵐ x ∂volume.restrict Ω, -w ≤ Φ x) →
      U_el E u + (∫ x in Ω, Φ x) ≤ 0 → F ≤ min (σ*A) (√(2*w*K*A))) ∧
    (∀ a : ℝ, 0 < a →
      (σ*(Real.pi*a^2) = √(2*w*(2*E*a)*(Real.pi*a^2)) ↔ a = 4*E*w/(Real.pi*σ^2))) ∧
    (∀ a : ℝ, 0 < a → (σ*(Real.pi*a^2) = F_Kendall E w a ↔ a = 8*E*w/(Real.pi*σ^2))) := by
  intro A K F
  obtain ⟨μ,_,_,_,hv,ht,hK,_,he,_⟩ := equilibrium_reaction hE C P
  let v := normalizedPotential μ
  obtain ⟨U,hU⟩ := exists_HdotHalf_of_func hu.1 hu.2.1 hu.2.2
  obtain ⟨V,hV⟩ := exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
  have hb := theorem_5a_envelope_real hE hw hσ hm hf hp hσp hu.1 hv.1
    (gagliardo_integrable_of_ae_toLp4 hu.1 hU.symm)
    (gagliardo_integrable_of_ae_toLp4 hv.1 hV.symm)
  refine ⟨hb.1,?_,hb.2.2⟩
  intro Φ hΦ hl hbound
  unfold K
  rw [he,ENNReal.toReal_ofReal hK.le]
  apply hb.2.1
  · have hc : IntegrableOn (fun _ : R2 => -w) Ω volume := integrableOn_const hf
    have hle := integral_mono_ae hc hΦ hl
    rw [setIntegral_const,smul_eq_mul,measureReal_def] at hle
    linarith
  · have htest : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Ω, |v x| ≤ M := by
      refine ⟨1,?_⟩
      filter_upwards [ht] with x hx
      simp [v,hx]
    rw [WeakTest.isotropic hE hd hp hu hsmooth v hv htest]
    congr 1
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    simp [v,hx]

/-- All-Tabor virial balance for positive homogeneous degree. Even a
profile with a cusp at the origin is allowed. The power weight in
differentiation is bounded uniformly on the actual interval. -/
theorem thm_5b_homogeneous {E d α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (he : ε < 1/2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hu : FiniteField u) (hh : Continuous h)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α*h x)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, u y + t^(-α)*h y - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      ‖deriv φ (u y + t^(-α)*h y - d) * h y‖ ≤ B y)
    (hs : EnergyMinimum E d A φ u h ∨ HasDerivAt (fun t => Pi_total E φ (dilate t u) h d) 0 1) :
    let p := fun x => -deriv φ (u x + h x - d)
    Integrable (fun x => p x * h x) volume ∧
    U_el E u - α * ∫ x, p x * h x = 2 * U_adh φ u h d := by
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
  apply theorem_5b_all_tabor_virial_hom hε (by linarith) (fun _ => rfl) hhom hdiff
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hi hG (hb.const_mul C) hbound
  rcases hs with hmin | hst
  · left
    refine radial_minimum hu hmin hε he ?_ ?_
    · filter_upwards [hwall] with y hy t ht
      rw [hhom t ((by norm_num : (0:ℝ)<1/2).trans (pos_near_one he ht))]
      exact hy t ht
    · apply near_integrable hε (by simpa [F] using hi : Integrable (F 1) volume)
        (hb.const_mul C) hF _ hbound
      filter_upwards [hdiff] with y hy t ht
      have ht' := (by norm_num : (0:ℝ)<1/2).trans (pos_near_one he ht)
      have hpow := Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht'.ne')
      have hx := ((hpow.mul_const (h y)).const_add (u y)).sub_const d
      apply ((hy t ht).hasDerivAt.comp t hx).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds ht'] with z hz
      simp only [F,Function.comp_def,hhom z hz y]
  · exact Or.inr hst

end AdhesionContactLaw.Paper
