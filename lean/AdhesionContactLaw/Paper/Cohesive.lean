-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.CohesiveMotion

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

open Cohesive

/-- Theorem 1(a), dilation. The potential is given a measurable extension
outside its admissible interval. All differentiation occurs at admissible
gaps on a single full-measure set. The local minimum is in the ambient
energy topology, with a separate alternative of dilation stationarity. -/
theorem thm_1a_dilation {E d ε : ℝ} (hε : 0 < ε) (he : ε < 1/2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hu : FiniteField u) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, u y + h (t⁻¹ • y) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      ‖deriv φ (u y + h (t⁻¹ • y) - d) * fderiv ℝ h (t⁻¹ • y) y‖ ≤ B y)
    (hs : EnergyMinimum E d A φ u h ∨ HasDerivAt (fun t => Pi_total E φ (dilate t u) h d) 0 1) :
    let p := fun x => -deriv φ (u x + h x - d)
    Integrable (fun x => p x * fderiv ℝ h x x) volume ∧
    U_el E u - ∫ x, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by
  intro p
  let F := fun t : ℝ => fun y : R2 => φ (u y + h (t⁻¹ • y) - d)
  let G := fun t : ℝ => fun y : R2 =>
    deriv φ (u y + h (t⁻¹ • y) - d) * (-(t⁻¹^2*fderiv ℝ h (t⁻¹ • y) y))
  have hcd := hh.continuous_fderiv one_ne_zero
  have hgap : Measurable (fun x => u x+h x-d) := (hu.1.add hh.continuous.measurable).sub measurable_const
  have hF (t : ℝ) : Measurable (F t) := hm.comp
    ((hu.1.add (hh.continuous.measurable.comp (by fun_prop))).sub measurable_const)
  have hG : AEStronglyMeasurable (fun x => deriv φ (u x+h x-d) * (-(fderiv ℝ h x x))) volume :=
    (((measurable_deriv φ).comp hgap).mul
      (hcd.clm_apply continuous_id).measurable.neg).aestronglyMeasurable
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      HasDerivAt (fun s => F s y) (G t y) t := by
    filter_upwards [hwall] with y hy t ht
    exact radial_chain ((by norm_num : (0:ℝ) < 1/2).trans (pos_near_one he ht)) hh y (hp _ (hy t ht))
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, ‖G t y‖ ≤ 4*B y := by
    filter_upwards [hdom] with y hy t ht
    have ht' := pos_near_one he ht
    have hpos : 0 < t := by linarith
    have ht2 : t⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hpos]; linarith
    have ht4 : t⁻¹^2 ≤ 4 := by nlinarith [inv_pos.mpr hpos]
    unfold G
    rw [norm_mul,norm_neg,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_left_comm,
      ← norm_mul]
    exact mul_le_mul ht4 (hy t ht) (norm_nonneg _) (by norm_num)
  have hmb := hb.const_mul 4
  have hx : ∀ᶠ t in 𝓝 1, AEStronglyMeasurable (F t) volume := Eventually.of_forall fun t => (hF t).aestronglyMeasurable
  constructor
  · have htmp : Integrable (G 1) volume :=
      hmb.mono' (by simpa [G] using hG) (hbound.mono fun _ h => h 1 (Metric.mem_ball_self hε))
    simpa [p,G,neg_mul] using htmp
  · rcases hs with hl | hst
    · have hall := near_integrable hε (by simpa [F] using hi : Integrable (F 1) volume)
        hmb hF hdiff hbound
      exact theorem_1a_cohesive_virial_localMin hε (fun _ => rfl) hx hi hG hmb hbound hdiff
        (radial_minimum hu hl hε he hwall hall)
    · exact theorem_1a_cohesive_virial (fun _ => rfl)
        (hasDerivAt_Phi_dilate_integral hε hx hi hG hmb hbound hdiff) hst

/-- The translation hypothesis is directional. For each direction it
suffices to have domination and admissible gaps on a small interval. -/
theorem thm_1a_translation {E d ε : ℝ} (hε : 0 < ε) (v : R2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hu : FiniteField u) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε, u y + h (y-t • v) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε,
      ‖deriv φ (u y + h (y-t • v) - d) * fderiv ℝ h (y-t • v) v‖ ≤ B y)
    (hs : EnergyMinimum E d A φ u h ∨
      HasDerivAt (fun t : ℝ => Pi_total E φ (translate (t • v) u) h d) 0 0) :
    let p := fun x => -deriv φ (u x + h x - d)
    Integrable (fun x => p x * fderiv ℝ h x v) volume ∧
    (∫ x, p x * fderiv ℝ h x v) = 0 ∧
    (Integrable (fun x => p x * fderiv ℝ h x x) volume →
      U_el E u - (∫ x, p x * fderiv ℝ h x x) = 2 * U_adh φ u h d →
      U_el E u - (∫ x, p x * fderiv ℝ h x (x-v)) = 2 * U_adh φ u h d) := by
  intro p
  let F := fun t : ℝ => fun y : R2 => φ (u y + h (y-t • v) - d)
  let G := fun t : ℝ => fun y : R2 =>
    deriv φ (u y + h (y-t • v) - d) * (-(fderiv ℝ h (y-t • v) v))
  have hcd := hh.continuous_fderiv one_ne_zero
  have hgap : Measurable (fun x => u x+h x-d) := (hu.1.add hh.continuous.measurable).sub measurable_const
  have hF (t : ℝ) : Measurable (F t) := hm.comp
    ((hu.1.add (hh.continuous.measurable.comp (by fun_prop))).sub measurable_const)
  have hG : AEStronglyMeasurable (fun x => deriv φ (u x+h x-d) * (-(fderiv ℝ h x v))) volume :=
    (((measurable_deriv φ).comp hgap).mul
      (hcd.clm_apply continuous_const).measurable.neg).aestronglyMeasurable
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε,
      HasDerivAt (fun s => F s y) (G t y) t := by
    filter_upwards [hwall] with y hy t ht
    exact translation_chain hh v y (hp _ (hy t ht))
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε, ‖G t y‖ ≤ B y := by
    simpa only [G,mul_neg,norm_neg] using hdom
  have hx : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t => (hF t).aestronglyMeasurable
  have htmp : Integrable (G 0) volume :=
    hb.mono' (by simpa [G] using hG) (hbound.mono fun _ h => h 0 (Metric.mem_ball_self hε))
  have hint : Integrable (fun x => p x * fderiv ℝ h x v) volume := by
    simpa [p,G,neg_mul] using htmp
  have hbal : (∫ x, p x * fderiv ℝ h x v) = 0 := by
    rcases hs with hl | hst
    · have hall := near_integrable hε (by simpa [F] using hi : Integrable (F 0) volume)
        hb hF hdiff hbound
      exact theorem_1a_horizontal_balance_localMin hε v (fun _ => rfl) hx hi hG hb hbound hdiff
        (translation_minimum hu hl hε v hwall hall)
    · exact theorem_1a_horizontal_balance v (fun _ => rfl)
        (hasDerivAt_Phi_translate_integral v hε hx hi hG hb hbound hdiff) hst
  exact ⟨hint,hbal,fun h₁ h₂ => theorem_1a_origin_invariance v h₂ hbal h₁ hint⟩

end AdhesionContactLaw.Paper
