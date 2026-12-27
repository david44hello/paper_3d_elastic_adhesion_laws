-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.Anisotropic
@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw.Paper

/-- Positive-functional form of the Riesz representation input on the
compact closure. It concerns all positive normalized linear functionals
on finite fields, independently of the kernel and the minimization problem.
The fields with continuous traces include the restrictions of smooth bumps. -/
def CompactTraceRepresentation (Ω : Set R2) : Prop :=
  ∀ L : (R2 → ℝ) → ℝ,
    (∀ a b, FiniteField a → FiniteField b → ∀ t : ℝ,
      L (fun x => a x + t * b x) = L a + t * L b) →
    (∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x) → 0 ≤ L f) →
    (∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, f x = 1) → L f = 1) →
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ (closure Ω)ᶜ = 0 ∧
      ∀ f, FiniteField f → ContinuousOn f (closure Ω) →
        Integrable f μ ∧ L f = ∫ x, f x ∂μ

/-- Zero half-order capacity of the boundary, in the form of continuous
majorants with arbitrarily small isotropic Dirichlet integral. -/
def PolarPatchBoundary (Ω : Set R2) : Prop :=
  ∀ E > 0, ∀ ε > 0, ∃ f, FiniteField f ∧ Continuous f ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x ∈ frontier Ω, 1 ≤ f x) ∧ U_el E f < ε

/-- The equilibrium functional only sees the trace on the contact set. -/
theorem aniso_unit_test (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    {Ω : Set R2} {v w : R2 → ℝ} (hv : FiniteField v) (hw : FiniteField w)
    (ht : ∀ᵐ x ∂volume.restrict Ω, v x = 1) (htw : ∀ᵐ x ∂volume.restrict Ω, w x = 1)
    (hr : PositivePatchReaction FS γ Ω v) :
    B_el_aniso γ (FS.F v) (FS.F w) = 2 * U_el_aniso γ (FS.F v) := by
  have h1 := hr _ (hw.shift hv (-1)) (by
    filter_upwards [htw, ht] with x hx hy; rw [hx,hy]; norm_num)
  have h2 := hr _ (hv.shift hw (-1)) (by
    filter_upwards [htw, ht] with x hx hy; rw [hx,hy]; norm_num)
  rw [B_el_aniso_symm, aniso_B_shift FS hγ_min hγ_meas hγ_ge hw hv hv,
      B_el_aniso_self, B_el_aniso_symm] at h1
  rw [B_el_aniso_symm, aniso_B_shift FS hγ_min hγ_meas hγ_ge hv hw hv,
      B_el_aniso_self, B_el_aniso_symm] at h2
  linarith

/-- A positive capacitary reaction gives a probability charge. The
energy bound excludes boundary mass, so integration over the open
islands suffices. No equilibrium measure is supplied to this theorem. -/
theorem aniso_charge (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min γ_max K : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    {Ω : Set R2} (ho : IsOpen Ω) (rep : CompactTraceRepresentation Ω)
    (pol : PolarPatchBoundary Ω) {v : R2 → ℝ} (hv : FiniteField v)
    (ht : ∀ᵐ x ∂volume.restrict Ω, v x = 1) (hr : PositivePatchReaction FS γ Ω v)
    (hk : 0 < K) (he : 2 * U_el_aniso γ (FS.F v) = K) :
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Ω) ∧
      ∀ f, FiniteField f → ContinuousOn f (closure Ω) →
        Integrable f μ ∧ B_el_aniso γ (FS.F v) (FS.F f) = K * ∫ x, f x ∂μ := by
  let L := fun f => B_el_aniso γ (FS.F v) (FS.F f) / K
  have hl : ∀ a b, FiniteField a → FiniteField b → ∀ t : ℝ,
      L (fun x => a x + t * b x) = L a + t * L b := by
    intro a b ha hb t
    unfold L
    rw [B_el_aniso_symm, aniso_B_shift FS hγ_min hγ_meas hγ_ge ha hb hv,
      B_el_aniso_symm γ (FS.F a), B_el_aniso_symm γ (FS.F b)]
    ring
  have hn : ∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, f x = 1) → L f = 1 := by
    intro f hf hft
    unfold L
    rw [aniso_unit_test FS hγ_min hγ_meas hγ_ge hv hf ht hft hr, he, div_self hk.ne']
  obtain ⟨μ, hμ, hs, hrep⟩ := rep L hl (fun f hf hnn => div_nonneg (hr f hf hnn) hk.le) hn
  have hw : ∀ f, FiniteField f → ContinuousOn f (closure Ω) →
      Integrable f μ ∧ B_el_aniso γ (FS.F v) (FS.F f) = K * ∫ x, f x ∂μ := by
    intro f hf hc
    obtain ⟨hi, heq⟩ := hrep f hf hc
    exact ⟨hi, by rw [← heq]; unfold L; field_simp⟩
  refine ⟨μ,hμ,?_,hw⟩
  have hbd : μ (frontier Ω) = 0 := by
    by_contra hne
    let m := μ.real (frontier Ω)
    have hm : 0 < m := ENNReal.toReal_pos hne (measure_ne_top _ _)
    obtain ⟨f, hf, hc, hnn, hmaj, hsmall⟩ :=
      pol (2 / γ_min) (by positivity) (K * m ^ 2 / 2) (by positivity)
    obtain ⟨hi, heq⟩ := hw f hf hc.continuousOn
    have hmass : m ≤ ∫ x, f x ∂μ := by
      have hle : (frontier Ω).indicator (fun _ => (1 : ℝ)) ≤ f := by
        intro x
        by_cases hx : x ∈ frontier Ω
        · exact le_trans (le_of_eq (indicator_of_mem hx _)) (hmaj x hx)
        · simp [hx, hnn]
      have := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_frontier) hi hle
      simpa [m, integral_indicator measurableSet_frontier] using this
    have hsquare := pow_le_pow_left₀ (mul_pos hk hm).le
      (mul_le_mul_of_nonneg_left hmass hk.le) 2
    have hγ_pos := fun q => hγ_min.trans_le (hγ_ge q)
    have hcs := B_el_aniso_cauchy_schwarz FS hγ_pos hv hf
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv)
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hf)
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hv hf)
    rw [heq, show 4 * U_el_aniso γ (FS.F v) = 2 * K by linarith] at hcs
    have hlt := ((U_el_aniso_two_sided_bounds FS hγ_min hγ_meas hγ_ge hγ_le hf).2).trans_lt hsmall
    linarith [mul_lt_mul_of_pos_left hlt hk]
  have ha : ∀ᵐ x ∂μ, x ∈ closure Ω := ae_iff.mpr hs
  have hf : ∀ᵐ x ∂μ, x ∉ frontier Ω := ae_iff.mpr (by simpa using hbd)
  filter_upwards [ha, hf] with x hx hy
  by_contra hnot
  exact hy ⟨hx, by rwa [ho.interior_eq]⟩
/-- Regularity input for isolated unit potentials. It gives a continuous
representative, with no measure or reaction identity. -/
def ContinuousUnitPotential (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2) : Prop :=
  ∀ v, FiniteField v → (∀ᵐ x ∂volume.restrict Ω, v x = 1) →
    K_anisoENN FS γ Ω = ENNReal.ofReal (2 * U_el_aniso γ (FS.F v)) →
    ∃ f, FiniteField f ∧ Continuous f ∧ v =ᵐ[volume] f

/-- Theorem 6(a)(iii) for bounded islands and the total charge as a measure. The measure
and the interaction identity are conclusions. Its trace representation
uses the Riesz input, polar boundary and continuous isolated potentials. -/
theorem thm_6a_cross_talk_charge (FS : FourierScaling2D) {γ k : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData E hE)
    (hK_id : AnisoKernelIdentity FS γ k) (hroute : StrictKernelRoute hK_id)
    {N : ℕ} (hN : 2 ≤ N) (A : Fin N → Set R2)
    (ho : ∀ i, IsOpen (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (_hb : ∀ i, Bornology.IsBounded (A i))
    (hf : volume (⋃ i, A i) < ⊤) (hp : ∀ i, 0 < volume (A i))
    (X : ExtensionInput (⋃ i, A i)) (Xi : ∀ i, ExtensionInput (A i))
    (rep : CompactTraceRepresentation (⋃ i, A i)) (pol : PolarPatchBoundary (⋃ i, A i))
    (reg : ∀ i, ContinuousUnitPotential FS γ (A i)) :
    let Ω := ⋃ i, A i
    let K := (K_anisoENN FS γ Ω).toReal
    let K' := fun i => (K_anisoENN FS γ (A i)).toReal
    ∃ (v : R2 → ℝ) (f : Fin N → R2 → ℝ) (μ : Measure R2),
      FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      K = 2 * U_el_aniso γ (FS.F v) ∧
      (∀ i, FiniteField (f i) ∧ Continuous (f i) ∧ (∀ x ∈ A i, f i x = 1) ∧
        K' i = 2 * U_el_aniso γ (FS.F (f i))) ∧
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Ω) ∧
      (∀ z, FiniteField z → ContinuousOn z (closure Ω) →
        B_el_aniso γ (FS.F v) (FS.F z) = K * ∫ x, z x ∂μ) ∧
      (∑ i, K' i) - K = ∑ i, ∑ j ∈ Finset.univ.erase i, K * ∫ x in A j, f i x ∂μ ∧
      0 < (∑ i, K' i) - K := by
  intro Ω K K'
  let i₀ : Fin N := ⟨0, by omega⟩
  have hΩ : IsOpen Ω := isOpen_iUnion ho
  have hΩp := (hp i₀).trans_le (measure_mono (subset_iUnion A i₀))
  obtain ⟨v,hv,ht,hK_val,hpos,_⟩ := aniso_flat_potential FS hγ_min hγ_meas hγ_ge hγ_le D X hf hΩp
  have hK : K = 2 * U_el_aniso γ (FS.F v) := by
    unfold K Ω; rw [hK_val, ENNReal.toReal_ofReal hpos.le]
  have react : ∀ {S : Set R2} {z}, FiniteField z → (∀ᵐ x ∂volume.restrict S, z x = 1) →
      K_anisoENN FS γ S = ENNReal.ofReal (2 * U_el_aniso γ (FS.F z)) →
      PositivePatchReaction FS γ S z := by
    intro S z hz hzt hze
    rw [K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S] at hze
    exact aniso_obstacle_reaction FS hγ_min hγ_meas hγ_ge hz (hzt.mono fun _ h => h.ge) hze
  obtain ⟨μ,hμ,hs,hweak⟩ := aniso_charge FS hγ_min hγ_meas hγ_ge hγ_le hΩ rep pol hv ht
    (react hv ht hK_val) (hpos.trans_eq hK.symm) hK.symm
  have isolated : ∀ i, ∃ z, FiniteField z ∧ Continuous z ∧ (∀ x ∈ A i, z x = 1) ∧
      K_anisoENN FS γ (A i) = ENNReal.ofReal (2 * U_el_aniso γ (FS.F z)) ∧
      0 < 2 * U_el_aniso γ (FS.F z) := by
    intro i
    obtain ⟨r,hr,hrt,hre,hrp,_⟩ := aniso_flat_potential FS hγ_min hγ_meas hγ_ge hγ_le D
      (Xi i) ((measure_mono (subset_iUnion A i)).trans_lt hf) (hp i)
    obtain ⟨z,hz,hc,ha⟩ := reg i r hr hrt hre
    rw [U_el_aniso_congr_ae FS γ hr hz ha] at hre hrp
    have hzt : z =ᵐ[volume.restrict (A i)] (fun _ => 1) := by
      filter_upwards [ae_restrict_of_ae ha, hrt] with x hx hy
      exact hx.symm.trans hy
    have heq := Measure.eqOn_of_ae_eq hzt hc.continuousOn continuousOn_const
      (by rw [(ho i).interior_eq]; exact subset_closure)
    exact ⟨z,hz,hc,fun x hx => heq hx,hre,hrp⟩
  choose f hff hfc hft hKi_val hpk using isolated
  have hfm : ∀ i, MeasurableSet (A i) := fun i => (ho i).measurableSet
  have hKi : ∀ i, K' i = 2 * U_el_aniso γ (FS.F (f i)) := by
    intro i; unfold K'; rw [hKi_val, ENNReal.toReal_ofReal (hpk i).le]
  refine ⟨v,f,μ,hv,ht,hK,fun i => ⟨hff i,hfc i,hft i,hKi i⟩,hμ,hs,
    fun z hz hc => (hweak z hz hc).2, ?_, ?_⟩
  · have heq (i : Fin N) : K' i = K * μ.real (A i) +
        ∑ j ∈ Finset.univ.erase i, K * ∫ x in A j, f i x ∂μ := by
      have ht' : ∀ᵐ x ∂volume.restrict (A i), f i x = 1 :=
        (ae_restrict_mem (hfm i)).mono (hft i)
      have hi : ∀ᵐ x ∂volume.restrict (A i), v x = 1 :=
        ae_restrict_of_ae_restrict_of_subset (subset_iUnion A i) ht
      have hB : K' i = K * ∫ x, f i x ∂μ := by
        rw [hKi i, ← aniso_unit_test FS hγ_min hγ_meas hγ_ge (hff i) hv ht' hi
          (react (hff i) ht' (hKi_val i)), B_el_aniso_symm]
        exact (hweak _ (hff i) (hfc i).continuousOn).2
      have hdiag : (∫ x in A i, f i x ∂μ) = μ.real (A i) := by
        rw [setIntegral_congr_fun (hfm i) (g := fun _ => (1 : ℝ)) (fun x hx => hft i x hx)]
        simp
      have hint := (hweak _ (hff i) (hfc i).continuousOn).1
      have hsum := integral_iUnion_fintype hfm hd (fun _ => hint.integrableOn)
      rw [Measure.restrict_eq_self_of_ae_mem hs] at hsum
      rw [hB, hsum, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
    have hsum : (∑ i, μ.real (A i)) = 1 := by
      rw [← measureReal_iUnion_fintype hd hfm, measureReal_def,
        ← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hs, measure_univ, ENNReal.toReal_one]
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one, add_sub_cancel_left]
  · let j₀ : Fin N := ⟨1, by omega⟩
    have hKi_pos : ∀ i, 0 < K_anisoENN FS γ (A i) := fun i => by
      rw [hKi_val i]; exact ENNReal.ofReal_pos.mpr (hpk i)
    have hf_ne : ∀ i, K_anisoENN FS γ (A i) ≠ ⊤ := fun i => by
      rw [hKi_val i]; exact ENNReal.ofReal_ne_top
    have hlt := aniso_strict_subadditivity_N FS hγ_min hγ_meas hγ_ge hγ_le D hK_id hroute
      A i₀ j₀ (by simp [i₀, j₀]) (hKi_pos i₀) (hKi_pos j₀) hf_ne
    have hr := (ENNReal.toReal_lt_toReal (by rw [hK_val]; exact ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr fun i _ => hf_ne i)).mpr hlt
    rw [ENNReal.toReal_sum fun i _ => hf_ne i] at hr
    exact sub_pos.mpr hr

end AdhesionContactLaw.Paper
