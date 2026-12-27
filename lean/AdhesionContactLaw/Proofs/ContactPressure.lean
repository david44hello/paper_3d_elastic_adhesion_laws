-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.QuasiMotion

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- A Signorini field and its positive compactly supported contact
pressure in the weak sense. The displacement is represented by a
quasi-continuous function. The weak equation tests all such fields. -/
structure ContactPressure (E d : ℝ) (h u : R2 → ℝ) (p : Measure R2) : Prop where
  field : FiniteField u
  quasi : HalfQuasiContinuous u
  obstacle : outerHalfCap {x | u x < d-h x} = 0
  support : ∃ S : Set R2, IsCompact S ∧ ∀ᵐ x ∂p, x ∈ S
  contact : ∀ᵐ x ∂p, u x = d-h x
  weak : ∀ v : R2 → ℝ, FiniteField v → HalfQuasiContinuous v →
    Integrable v p ∧ B_el E u v = ∫ x, v x ∂p

theorem polar_open {S : Set R2} (hp : outerHalfCap S = 0)
    {ε : ENNReal} (he : 0 < ε) : ∃ O : Set R2, IsOpen O ∧ S ⊆ O ∧ outerHalfCap O < ε := by
  have h : outerHalfCap S < ε := hp.trans_lt he
  unfold outerHalfCap at h
  simp only [iInf_lt_iff] at h
  obtain ⟨O,ho,hs,v,hv,ht,hlt⟩ := h
  refine ⟨O,ho,hs,?_⟩
  unfold outerHalfCap
  simp only [iInf_lt_iff]
  exact ⟨O,ho,Subset.rfl,v,hv,ht,hlt⟩

namespace ContactPressure

variable {E d : ℝ} {h u : R2 → ℝ} {p : Measure R2} [IsFiniteMeasure p]

theorem ignores_polar (P : ContactPressure E d h u p) {S : Set R2}
    (hm : MeasurableSet S) (hs : outerHalfCap S = 0) : p S = 0 := by
  let v := S.indicator (fun _ => (1:ℝ))
  have ha : ∀ᵐ x ∂volume, v x = 0 := by
    have hex : ∀ᵐ x ∂volume, x ∉ S := ae_iff.mpr (by simpa using volume_zero_of_polar hs)
    filter_upwards [hex] with x hx
    exact Set.indicator_of_notMem hx _
  have hq : HalfQuasiContinuous v := by
    intro ε hε
    obtain ⟨O,ho,hsub,hlt⟩ := polar_open hs hε
    refine ⟨O,ho,hlt,(continuousOn_const (c := (0:ℝ))).congr ?_⟩
    intro x hx
    exact Set.indicator_of_notMem (fun h => hx (hsub h)) _
  have hv : FiniteField v := by
    have hm' : Measurable v := measurable_const.indicator hm
    refine ⟨hm',?_,?_⟩
    · rw [memLp_iff,inhmgELpNorm_eq_eLpNorm (by norm_num : (1:ENNReal) ≤ 4),eLpNorm_congr_ae (show v =ᵐ[volume] (0:R2 → ℝ) from ha)]
      simp
    suffices gagliardoEnergyENN univ v = 0 by rw [this]; exact ENNReal.zero_lt_top
    unfold gagliardoEnergyENN
    rw [Measure.restrict_univ]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ha] with x hx
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ha] with y hy
    simp [hx,hy]
  have hz : B_el E u v = 0 := by
    unfold B_el
    apply mul_eq_zero_of_right
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with x hx
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with y hy
    simp [hx,hy]
  have he := (P.weak v hv hq).2
  unfold v at he
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_one,hz] at he
  exact (measureReal_eq_zero_iff).mp he.symm

theorem compact_integral (P : ContactPressure E d h u p) {f : R2 → ℝ} (hf : Continuous f) :
    Integrable f p := by
  obtain ⟨S,hS,hp⟩ := P.support
  have hi : IntegrableOn f S p := hf.continuousOn.integrableOn_compact hS
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hp] at hi

omit [IsFiniteMeasure p] in
theorem work (P : ContactPressure E d h u p) (hE : 0 < E) :
    (∫ x, d-h x ∂p) = 2*U_el E u := by
  rw [← integral_congr_ae P.contact,← (P.weak u P.field P.quasi).2,Galin.B_self hE P.field]

/-- A single pressure tests every moved obstacle. This supporting
inequality suffices for the first variation in either direction. -/
theorem test_motion (P : ContactPressure E d h u p) {hE : 0 < E}
    (D : FractionalSobolevData E hE) (hh : Continuous h)
    {T : R2 → R2} {r : ℝ} (M : Motion T r) :
    (∫ x, d-h (T x) ∂p) ≤ U_el E u + U_el E (u ∘ T) := by
  let v := u ∘ T
  have hv : FiniteField v := M.finite P.field
  obtain ⟨hi,hpair⟩ := P.weak v hv (M.quasi D P.quasi)
  have hm : MeasurableSet {x | u x < d-h x} :=
    measurableSet_lt P.field.1 (measurable_const.sub hh.measurable)
  have hz : p (T ⁻¹' {x | u x < d-h x}) = 0 :=
    P.ignores_polar (M.cont.measurable hm) (M.polar D P.obstacle)
  have hle : (fun x => d-h (T x)) ≤ᵐ[p] v := by
    filter_upwards [show ∀ᵐ x ∂p, x ∉ T ⁻¹' {x | u x < d-h x}
      from ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hz)] with x hx
    exact le_of_not_gt hx
  refine (integral_mono_ae (P.compact_integral (continuous_const.sub (hh.comp M.cont))) hi hle).trans ?_
  have hn : 0 ≤ U_el E (fun x => u x + (-1)*v x) := ENNReal.toReal_nonneg
  rw [P.field.expand hE hv,hpair] at hn
  change _ ≤ U_el E u + U_el E v
  linarith

end ContactPressure
end AdhesionContactLaw
