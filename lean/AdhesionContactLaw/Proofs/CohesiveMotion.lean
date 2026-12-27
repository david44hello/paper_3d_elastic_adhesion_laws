-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.StrongMotion

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Cohesive

/-- Local minimum over finite fields within an elastic energy ball.
A is the admissible interval of gaps, possibly all of ℝ. -/
def EnergyMinimum (E d : ℝ) (A : Set ℝ) (φ : ℝ → ℝ) (u h : R2 → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ v : R2 → ℝ, FiniteField v →
    (∀ᵐ x ∂volume, v x + h x - d ∈ A) →
    Integrable (fun x => φ (v x + h x - d)) volume →
    U_el E (fun x => v x - u x) < η →
    Pi_total E φ u h d ≤ Pi_total E φ v h d

theorem near_integrable {F G : ℝ → R2 → ℝ} {B : R2 → ℝ} {b ε : ℝ}
    (hε : 0 < ε) (hi : Integrable (F b) volume) (hb : Integrable B volume)
    (hm : ∀ t, Measurable (F t))
    (hd : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball b ε,
      HasDerivAt (fun s => F s y) (G t y) t)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball b ε, ‖G t y‖ ≤ B y)
    (t : ℝ) (ht : t ∈ Metric.ball b ε) : Integrable (F t) volume := by
  refine (hi.norm.add (hb.mul_const ‖t-b‖)).mono' (hm t).aestronglyMeasurable ?_
  filter_upwards [hd,hdom] with x hx hbound
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hx r hr).hasDerivWithinAt) hbound (convex_ball b ε)
    (Metric.mem_ball_self hε) ht
  change ‖F t x‖ ≤ ‖F b x‖ + B x * ‖t-b‖
  linarith [norm_le_norm_sub_add (F t x) (F b x)]

theorem pos_near_one {ε t : ℝ} (he : ε < 1/2) (ht : t ∈ Metric.ball (1:ℝ) ε) :
    1/2 < t := by
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
  linarith

theorem radial_chain {φ : ℝ → ℝ} {u h : R2 → ℝ} {d t : ℝ} (ht : 0 < t)
    (hh : ContDiff ℝ 1 h) (y : R2)
    (hp : DifferentiableAt ℝ φ (u y + h (t⁻¹ • y) - d)) :
    HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
      (deriv φ (u y + h (t⁻¹ • y) - d) * (-(t⁻¹ ^ 2 * fderiv ℝ h (t⁻¹ • y) y))) t := by
  have ha := (hasDerivAt_inv ht.ne').smul_const y
  have hb := ((hh.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t ha
  have hc := hp.hasDerivAt.comp t ((hb.const_add (u y)).sub_const d)
  simpa only [Function.comp_def,map_smul,smul_eq_mul,inv_pow,neg_mul] using hc

theorem translation_chain {φ : ℝ → ℝ} {u h : R2 → ℝ} {d t : ℝ}
    (hh : ContDiff ℝ 1 h) (v y : R2)
    (hp : DifferentiableAt ℝ φ (u y + h (y-t • v) - d)) :
    HasDerivAt (fun s : ℝ => φ (u y + h (y-s • v) - d))
      (deriv φ (u y + h (y-t • v) - d) * (-(fderiv ℝ h (y-t • v) v))) t := by
  have ha := ((hasDerivAt_id' t).smul_const v).const_sub y
  have hb := ((hh.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t ha
  have hc := hp.hasDerivAt.comp t ((hb.const_add (u y)).sub_const d)
  simpa only [Function.comp_def,map_neg,one_smul] using hc

theorem radial_minimum {E d ε : ℝ} {A : Set ℝ} {φ : ℝ → ℝ} {u h : R2 → ℝ}
    (hu : FiniteField u) (hmin : EnergyMinimum E d A φ u h) (hε : 0 < ε) (he : ε < 1/2)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, u y + h (t⁻¹ • y) - d ∈ A)
    (hi : ∀ t ∈ Metric.ball (1:ℝ) ε, Integrable (fun y => φ (u y + h (t⁻¹ • y) - d)) volume) :
    IsLocalMin (fun t => Pi_total E φ (dilate t u) h d) 1 := by
  obtain ⟨η,hη,hm⟩ := hmin
  filter_upwards [Metric.ball_mem_nhds (1:ℝ) hε,
    (strong_energy_dilate hu E).eventually (gt_mem_nhds hη)] with t ht hnear
  have hp : 0 < t := (by norm_num : (0:ℝ) < 1/2).trans (pos_near_one he ht)
  have hone : dilate 1 u = u := by ext x; simp [dilate]
  rw [hone]
  refine hm _ ((dilation_motion hp).finite hu) ?_ ?_ hnear
  · filter_upwards [(Measure.quasiMeasurePreserving_smul volume hp.ne').ae hwall] with x hx
    simpa [dilate,inv_smul_smul₀ hp.ne'] using hx t ht
  · simpa [dilate,inv_smul_smul₀ hp.ne'] using (hi t ht).comp_smul hp.ne'

theorem translation_minimum {E d ε : ℝ} {A : Set ℝ} {φ : ℝ → ℝ} {u h : R2 → ℝ}
    (hu : FiniteField u) (hmin : EnergyMinimum E d A φ u h) (hε : 0 < ε) (v : R2)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε, u y + h (y-t • v) - d ∈ A)
    (hi : ∀ t ∈ Metric.ball (0:ℝ) ε, Integrable (fun y => φ (u y + h (y-t • v) - d)) volume) :
    IsLocalMin (fun t : ℝ => Pi_total E φ (translate (t • v) u) h d) 0 := by
  obtain ⟨η,hη,hm⟩ := hmin
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε,
    (strong_energy_translate hu E v).eventually (gt_mem_nhds hη)] with t ht hnear
  have hzero : translate ((0:ℝ) • v) u = u := by ext x; simp [translate]
  rw [hzero]
  refine hm _ ((translation_motion (t • v)).finite hu) ?_ ?_ hnear
  · filter_upwards [(measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae hwall]
      with x hx
    simpa [translate] using hx t ht
  · simpa [translate,Function.comp_def] using
      (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable (hi t ht)

end AdhesionContactLaw.Cohesive
