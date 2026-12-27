-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Paper.Destruction
public import AdhesionContactLaw.Paper.Sphere
public import AdhesionContactLaw.Paper.PatchDecomposition
public import AdhesionContactLaw.Proofs.ContactPressure

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- Additional analytic assumption, stated separately from the
consequences for any patch. -/
def QuasiRepresentativeInput : Prop :=
  ∀ v : R2 → ℝ, FiniteField v → ∃ f : R2 → ℝ, f =ᵐ[volume] v ∧ HalfQuasiContinuous f

/-- On an open patch a quasi-continuous field agreeing almost everywhere
with continuous prescribed data agrees outside a polar set. -/
theorem polar_mismatch {f g : R2 → ℝ} (hf : HalfQuasiContinuous f)
    {Ω : Set R2} (ho : IsOpen Ω) (hg : ContinuousOn g (closure Ω))
    (he : f =ᵐ[volume.restrict Ω] g) :
    outerHalfCap {x ∈ Ω | f x ≠ g x} = 0 := by
  apply le_bot_iff.mp
  by_contra h
  have hp : 0 < outerHalfCap {x ∈ Ω | f x ≠ g x} := lt_of_not_ge h
  obtain ⟨G,hG,hlt,hcont⟩ := hf _ hp
  let K := Gᶜ ∩ closure Ω
  have hK : IsClosed K := hG.isClosed_compl.inter isClosed_closure
  let S := {x | x ∈ K ∧ f x = g x}
  have hS : IsClosed S := hK.isClosed_eq
    (hcont.mono inter_subset_left) (hg.mono inter_subset_right)
  have hsub : {x ∈ Ω | f x ≠ g x} ⊆ Ω ∩ Sᶜ :=
    fun _ hx => ⟨hx.1,fun hs => hx.2 hs.2⟩
  refine (not_le_of_gt hlt) ?_
  have hh : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x :=
    (ae_restrict_iff' ho.measurableSet).mp he
  conv_rhs => unfold outerHalfCap
  refine le_iInf fun O => le_iInf fun hO => le_iInf fun hGO => le_iInf fun v =>
    le_iInf fun hv => le_iInf fun ht => ?_
  have hnew : ∀ᵐ x ∂volume.restrict (Ω ∩ Sᶜ), 1 ≤ v x := by
    apply (ae_restrict_iff' (ho.inter hS.isOpen_compl).measurableSet).mpr
    filter_upwards [hh,(ae_restrict_iff' hO.measurableSet).mp ht] with x hx hx' hmem
    apply hx'
    apply hGO
    by_contra hnot
    exact hmem.2 ⟨⟨hnot,subset_closure hmem.1⟩,hx hmem.1⟩
  unfold outerHalfCap
  exact iInf_le_of_le (Ω ∩ Sᶜ) (iInf_le_of_le (ho.inter hS.isOpen_compl)
    (iInf_le_of_le hsub (iInf_le_of_le v (iInf_le_of_le hv (iInf_le _ hnew)))))

theorem open_trace_energy (Q : QuasiRepresentativeInput) (E : ℝ)
    {Ω : Set R2} (ho : IsOpen Ω) {h : R2 → ℝ} (hh : ContinuousOn h (closure Ω)) :
    quasiRough E Ω h = unrestrictedEnergy E Ω h := by
  refine le_antisymm ?_ (rough_chain E ho.measurableSet h).2
  unfold quasiRough unrestrictedEnergy
  refine le_iInf fun d => le_iInf fun v => le_iInf fun hv => le_iInf fun ht => ?_
  obtain ⟨f,hf,hq⟩ := Q v hv
  have he : f =ᵐ[volume.restrict Ω] (fun x => d-h x) :=
    EventuallyEq.trans (ae_restrict_of_ae hf) ht
  have hqt : QuasiTrace Ω v (fun x => d-h x) := by
    refine ⟨f,hf,hq,_,polar_mismatch hq ho (continuousOn_const.sub hh) he,?_⟩
    intro x hx
    exact of_not_not fun hn => hx.2 ⟨hx.1,hn⟩
  exact iInf_le_of_le d (iInf_le_of_le v (iInf_le_of_le hv (iInf_le _ hqt)))

/-- The separate whole-space normalization needed in the finite
seminorm case. This does not assume the contact energy equality. -/
def ModuloConstantsInput : Prop :=
  ∀ f : R2 → ℝ, Measurable f → gagliardoEnergyENN univ f < ⊤ →
    ∃ d : ℝ, MemLp (fun x => d-f x) 4 volume

theorem cap_empty : outerHalfCap ∅ = 0 := by
  have hz : FiniteField (0:R2 → ℝ) := by
    refine ⟨measurable_const,?_,?_⟩
    · rw [memLp_iff,inhmgELpNorm_eq_eLpNorm (by norm_num : (1:ENNReal) ≤ 4)]
      simp
    · simp [gagliardoEnergyENN]
  have ht : ∀ᵐ x ∂volume.restrict (∅ : Set R2), 1 ≤ (0:R2 → ℝ) x := by simp
  unfold outerHalfCap
  apply le_bot_iff.mp
  refine iInf_le_of_le ∅ (iInf_le_of_le isOpen_empty (iInf_le_of_le Subset.rfl
    (iInf_le_of_le (0:R2 → ℝ) (iInf_le_of_le hz (iInf_le_of_le ht ?_)))))
  simp [gagliardoEnergyENN]

namespace Paper

theorem thm_4a_full (M : ModuloConstantsInput) {E : ℝ} (hE : 0 < E)
    {h : R2 → ℝ} (hm : Measurable h) (hq : HalfQuasiContinuous h) :
    quasiRough E univ h = U_gagENN E univ h := by
  refine le_antisymm ?_ (quasi_floor MeasurableSet.univ E h).1
  by_cases hinf : gagliardoEnergyENN univ h = ⊤
  · rw [U_gagENN,hinf,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  obtain ⟨d,hd⟩ := M h hm (lt_top_iff_ne_top.mpr hinf)
  let v := fun x => d-h x
  have he : gagliardoEnergyENN univ v = gagliardoEnergyENN univ h := by
    unfold gagliardoEnergyENN
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    rw [show (v x-v y)^2=(h x-h y)^2 by unfold v; ring]
  have hv : FiniteField v := ⟨measurable_const.sub hm,hd,he.trans_lt (lt_top_iff_ne_top.mpr hinf)⟩
  have hvq : HalfQuasiContinuous v := by
    intro ε hε
    obtain ⟨O,ho,hc,hf⟩ := hq ε hε
    exact ⟨O,ho,hc, continuousOn_const.sub hf⟩
  have ht : QuasiTrace univ v (fun x => d-h x) :=
    ⟨v,EventuallyEq.rfl,hvq,∅,cap_empty,fun _ _ => rfl⟩
  unfold quasiRough
  refine iInf_le_of_le d (iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le ht ?_)))
  rw [U_elENN,U_gagENN,he]
  exact le_rfl

theorem thm_4a_sphere_ratio (Q : QuasiRepresentativeInput) (D : RieszHalfSpace)
    {a E R : ℝ} (ha : 0 < a) (hE : 0 < E) (hR : 0 < R) :
    let Ω := Metric.ball (0:R2) a
    let h := ellipsoidProfile R R
    U_gagENN E Ω h / quasiRough E Ω h = 1/2 := by
  intro Ω h
  have hc : Continuous h := by unfold h ellipsoidProfile; fun_prop
  rw [open_trace_energy Q E Metric.isOpen_ball hc.continuousOn]
  exact (thm_4a_disk ha hE hR).2 D

/-- Every continuous topography is half-order quasi-continuous (with empty
exceptional set). -/
theorem continuous_halfQuasiContinuous {h : R2 → ℝ} (hh : Continuous h) :
    HalfQuasiContinuous h := fun _ hε =>
  ⟨∅, isOpen_empty, cap_empty.symm ▸ hε, hh.continuousOn⟩

/-- Theorem 4(a) full-contact exact equality for every continuous topography. -/
theorem thm_4a_full_continuous (M : ModuloConstantsInput) {E : ℝ} (hE : 0 < E)
    {h : R2 → ℝ} (hh : Continuous h) :
    quasiRough E univ h = U_gagENN E univ h :=
  thm_4a_full M hE hh.measurable (continuous_halfQuasiContinuous hh)

/-- Theorem 4(a) agreement with Theorem 2(a)'s fixed-`d₀` roughness energy:
on any bounded open regular patch with continuous profile `h` on `closure Ω`,
the quasi-everywhere infimum `quasiRough E Ω h` equals the unique zero-load
minimizer energy `U_elENN E u₀` at the capacitary mean `d₀ = ∫ h dμ`. -/
theorem thm_4a_coincides_2a {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate)
    (Q : QuasiRepresentativeInput)
    {Ω : Set R2} (ho : IsOpen Ω) (hp : 0 < volume Ω)
    (P : PatchInput Ω) (X : ExtensionInput Ω)
    {h : R2 → ℝ} (hc : ContinuousOn h (closure Ω))
    (h₂ : MemLp h 2 (volume.restrict Ω)) (hg : gagliardoEnergyENN Ω h < ⊤) :
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ ≪ volume.restrict Ω ∧
      planarEnergy μ = planarInf (closure Ω) ∧
      ∃ u₀ : R2 → ℝ, FiniteField u₀ ∧
        (∀ᵐ x ∂volume.restrict Ω, u₀ x = (∫ y, h y ∂μ) - h x) ∧
        quasiRough E Ω h = U_elENN E u₀ ∧
        U_gagENN E Ω h ≤ quasiRough E Ω h := by
  obtain ⟨μ, hμ, hac, he, _, _, _, _, _, _, _, u₀, hu₀, ht₀, hmin, _, _⟩ :=
    thm_2a_patch_decomposition D C hp P X h₂ hg
  refine ⟨μ, hμ, hac, he, u₀, hu₀, ht₀, ?_, (quasi_floor ho.measurableSet E h).1⟩
  rw [open_trace_energy Q E ho hc, hmin]

end Paper
end AdhesionContactLaw
