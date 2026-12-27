-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.AnnulusCapacity
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

open ProbabilityTheory

/-! Couple any two radial charges by increasing quantiles of the same
uniform variable. The common order is essential because the kernel is
convex separately on the two strict order regions and infinite on the diagonal. -/

noncomputable def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance uniform_probability : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform, Real.volume_Ioc]

theorem quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {b a : ℝ}
    (hba : b ≤ a) (hs : μ (Icc b a)ᶜ = 0) :
    ∃ q : ℝ → ℝ, Monotone q ∧ (∀ t, q t ∈ Icc b a) ∧ uniform.map q = μ := by
  let S := fun t : ℝ => {x : ℝ | b ≤ x ∧ min t 1 ≤ cdf μ x}
  have ha : cdf μ a = 1 := by
    have ha' : μ (Iic a)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr Icc_subset_Iic_self) hs
    rw [cdf_eq_real, measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).mp ha',
      ENNReal.toReal_one]
  have hmem : ∀ t, a ∈ S t := fun t => ⟨hba, ha.symm ▸ min_le_right t 1⟩
  have hbd : ∀ t, BddBelow (S t) := fun _ => ⟨b, fun _ hx => hx.1⟩
  let q := fun t => sInf (S t)
  have hmono : Monotone q := by
    intro t u htu
    exact le_csInf ⟨a, hmem u⟩ fun x hx =>
      csInf_le (hbd t) ⟨hx.1, (min_le_min_right 1 htu).trans hx.2⟩
  have hr : ∀ t, q t ∈ Icc b a := fun t =>
    ⟨le_csInf ⟨a,hmem t⟩ fun _ hx => hx.1, csInf_le (hbd t) (hmem t)⟩
  have hiff (x t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : q t ≤ x ↔ t ≤ cdf μ x := by
    constructor
    · intro hxt
      have hc : Tendsto (cdf μ) (𝓝[>] x) (𝓝 (cdf μ x)) :=
        continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x)
      refine ge_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨z,hz,hzy⟩ := (csInf_lt_iff (hbd t) ⟨a,hmem t⟩).mp
        (lt_of_le_of_lt hxt (show x < y from hy))
      exact (show t ≤ cdf μ z by simpa only [min_eq_left ht.2] using hz.2).trans
        ((cdf μ).mono hzy.le)
    · intro hx
      have hbx : b ≤ x := by
        by_contra! h
        have hh : μ (Iic x) = 0 :=
          measure_mono_null (show Iic x ⊆ (Icc b a)ᶜ from
            fun _ hy hz => (not_lt_of_ge hz.1) (lt_of_le_of_lt hy h)) hs
        rw [cdf_eq_real, measureReal_def, hh, ENNReal.toReal_zero] at hx
        exact ht.1.not_ge hx
      exact csInf_le (hbd t) ⟨hbx, (min_le_left _ _).trans hx⟩
  refine ⟨q,hmono,hr,Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [Measure.map_apply hmono.measurable measurableSet_Iic, uniform,
    Measure.restrict_apply (hmono.measurable measurableSet_Iic)]
  have hset : q ⁻¹' Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 (cdf μ x) := by
    ext t
    constructor
    · exact fun ht => ⟨ht.2.1, (hiff x t ht.2).mp ht.1⟩
    · intro ht
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (cdf_le_one μ x)⟩
      exact ⟨(hiff x t ht').mpr ht.2, ht'⟩
  rw [hset, Real.volume_Ioc, sub_zero, ofReal_cdf]

theorem trial_le {q : ℝ → ℝ} (hm : Measurable q) {b a : ℝ}
    (hs : ∀ t, q t ∈ Icc b a) : K_ringInvENN b a ≤ ringEnergyENN (uniform.map q) := by
  have hprob : IsProbabilityMeasure (uniform.map q) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hsupp : uniform.map q (Icc b a)ᶜ = 0 := by
    rw [Measure.map_apply hm measurableSet_Icc.compl]
    have hzero : q ⁻¹' (Icc b a)ᶜ = ∅ := eq_empty_iff_forall_notMem.mpr (fun t ht => ht (hs t))
    rw [hzero, measure_empty]
  exact iInf_le_of_le _ (iInf_le_of_le hprob (iInf_le _ hsupp))

noncomputable def cost (q : ℝ → ℝ) (p : ℝ × ℝ) := G_axiENN (q p.1) (q p.2)

theorem measurable_cost {q : ℝ → ℝ} (hm : Measurable q) : Measurable (cost q) :=
  measurable_G_axiENN.comp ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))

theorem cost_map {q : ℝ → ℝ} (hm : Measurable q) :
    ringEnergyENN (uniform.map q) =
      ∫⁻ p, cost q p ∂(uniform.prod uniform) := by
  rw [lintegral_prod _ (measurable_cost hm).aemeasurable]
  unfold ringEnergyENN
  have hi (x : ℝ) : (∫⁻ y, G_axiENN x y ∂(uniform.map q)) =
      ∫⁻ t, G_axiENN x (q t) ∂uniform :=
    lintegral_map (measurable_G_axiENN.comp (measurable_const.prodMk measurable_id)) hm
  simp_rw [hi]
  have ho : Measurable (fun x : ℝ => ∫⁻ t, G_axiENN x (q t) ∂uniform) :=
    (measurable_G_axiENN.comp (measurable_fst.prodMk (hm.comp measurable_snd))).lintegral_prod_right'
  exact lintegral_map ho hm

noncomputable def invCost (b a : ℝ) := (K_ringInvENN b a).toReal

theorem near_optimal {b a ε : ℝ} (hb : 0 < b) (hba : b < a) (hε : 0 < ε) :
    ∃ q : ℝ → ℝ, Monotone q ∧ (∀ t, q t ∈ Icc b a) ∧
      ringEnergyENN (uniform.map q) ≤ ENNReal.ofReal (invCost b a + ε) := by
  have h : K_ringInvENN b a < ENNReal.ofReal (invCost b a + ε) := by
    have hp := K_ringInvENN_toReal_pos hb hba
    rw [← ENNReal.toReal_lt_toReal (K_ringInvENN_lt_top hb hba).ne ENNReal.ofReal_ne_top,
      invCost, ENNReal.toReal_ofReal (by positivity)]
    exact lt_add_of_pos_right _ hε
  unfold K_ringInvENN at h
  simp only [iInf_lt_iff] at h
  obtain ⟨μ,hμ,hs,he⟩ := h
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨q,hm,hq,rfl⟩ := quantile hba.le hs
  exact ⟨q,hm,hq,he.le⟩

end AdhesionContactLaw.Radial
