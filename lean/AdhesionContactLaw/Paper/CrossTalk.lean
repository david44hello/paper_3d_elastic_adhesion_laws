-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.PatchField
public import AdhesionContactLaw.Proofs.CapacityProjection

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

/-- Theorem 2(d), the exact interaction deficit. The measure μ is
normalized to be a probability measure, so K μ is the full equilibrium
charge. Capacity data are required for the union and each component. Strict positivity uses the critical
Sobolev inequality. -/
theorem thm_2d_cross_talk {E : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    (C : CoulombDualEstimate) {N : ℕ} (hN : 2 ≤ N) (A : Fin N → Set R2)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (P : PatchInput (⋃ i, A i)) (Q : ∀ i, PatchInput (A i)) :
    let Ω := ⋃ i, A i
    let K := (K_varENN E Ω).toReal
    let K' := fun i => (K_varENN E (A i)).toReal
    ∃ (μ : Measure R2) (ν : Fin N → Measure R2),
      IsProbabilityMeasure μ ∧ μ ≪ volume.restrict Ω ∧
      planarEnergy μ = planarInf (closure Ω) ∧
      (∀ i, IsProbabilityMeasure (ν i) ∧ ν i ≪ volume.restrict (A i) ∧
        planarEnergy (ν i) = planarInf (closure (A i))) ∧
      (∑ i, K' i) - K =
        ∑ i, ∑ j ∈ Finset.univ.erase i, K * ∫ x in A j, normalizedPotential (ν i) x ∂μ ∧
      0 < (∑ i, K' i) - K := by
  intro Ω K K'
  obtain ⟨μ,hμ,habs,he,hv,ht,hp,_,hk,hw⟩ := equilibrium_reaction hE C P
  choose ν hν habs' he' hv' ht' hp' _heK' hk' hw' using fun i => equilibrium_reaction hE C (Q i)
  let v := normalizedPotential μ
  let f := fun i => normalizedPotential (ν i)
  have hK : K = 2 * U_el E v := by
    unfold K Ω
    rw [hk,ENNReal.toReal_ofReal hp.le]
  have hKi (i : Fin N) : K' i = 2*U_el E (f i) := by
    unfold K'
    rw [hk' i, ENNReal.toReal_ofReal (hp' i).le]
  have hs : ∀ᵐ x ∂μ, x ∈ Ω :=
    (ae_restrict_mem (MeasurableSet.iUnion hm)).filter_mono habs.ae_le
  have heq (i : Fin N) : K' i = K * μ.real (A i) +
      ∑ j ∈ Finset.univ.erase i, K * ∫ x in A j, f i x ∂μ := by
    have : IsProbabilityMeasure (ν i) := hν i
    have hone : (∫ x, v x ∂ν i) = 1 := by
      have hi : ∀ᵐ x ∂volume.restrict (A i), v x = 1 :=
        ae_restrict_of_ae_restrict_of_subset (subset_iUnion A i) ht
      rw [integral_congr_ae (g := fun _ => (1:ℝ)) (hi.filter_mono (habs' i).ae_le)]
      simp
    have htest : B_el E (f i) v = K' i := by
      rw [hKi i]
      have hx := (hw' i v hv).2
      rw [hone,mul_one] at hx
      exact hx
    have hB : K' i = K * ∫ x, f i x ∂μ := by
      rw [← htest,pairing_comm,hK]
      exact (hw _ (hv' i)).2
    have hdiag : (∫ x in A i, f i x ∂μ) = μ.real (A i) := by
      have hvol : μ ≪ volume := habs.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      rw [integral_congr_ae (g := fun _ => (1:ℝ))
        ((ht' i).filter_mono (hvol.restrict (A i)).ae_le)]
      simp
    have hint : Integrable (f i) μ := (hw _ (hv' i)).1
    have hsum := integral_iUnion_fintype hm hd (fun _ => hint.integrableOn)
    rw [Measure.restrict_eq_self_of_ae_mem hs] at hsum
    rw [hB,hsum,Finset.mul_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hdiag]
  refine ⟨μ,ν,hμ,habs,he,fun i => ⟨hν i,habs' i,he' i⟩,?_,?_⟩
  · have hsum : (∑ i, μ.real (A i)) = 1 := by
      rw [← measureReal_iUnion_fintype hd hm,measureReal_def,
        ← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem hs,measure_univ,ENNReal.toReal_one]
    simp_rw [heq]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_one,add_sub_cancel_left]
  · let i : Fin N := ⟨0,by omega⟩
    let j : Fin N := ⟨1,by omega⟩
    have hne : i ≠ j := by simp [i,j]
    have hpos (k : Fin N) : 0 < K_varENN E (A k) := by
      rw [hk' k]
      exact ENNReal.ofReal_pos.mpr (hp' k)
    have hf (k : Fin N) : K_varENN E (A k) ≠ ⊤ := by rw [hk' k]; exact ENNReal.ofReal_ne_top
    have hlt := HdotHalf.strict_capacity_union D A i j hne (hpos i) (hpos j) hf
    have hr := (ENNReal.toReal_lt_toReal (by rw [hk]; exact ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr (fun k _ => hf k))).mpr hlt
    rw [ENNReal.toReal_sum (fun k _ => hf k)] at hr
    exact sub_pos.mpr hr

end AdhesionContactLaw.Paper
