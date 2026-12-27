-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.RegularPatch
public import AdhesionContactLaw.Proofs.PlanarPairing

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

theorem finiteField_positive {E : ℝ} (hE : 0 < E)
    {v : R2 → ℝ} (hv : FiniteField v) (hne : ¬ v =ᵐ[volume] 0) :
    0 < U_el E v := by
  apply ENNReal.toReal_pos _ (Galin.finite_elastic hv E)
  apply (U_elENN_pos_of_memLp_ne_zero hE hv.1 hv.2.1 _).ne'
  intro h
  exact hne (ae_iff.mpr h)

theorem equilibrium_reaction {E : ℝ} (hE : 0 < E) (C : CoulombDualEstimate)
    {Ω : Set R2} (P : PatchInput Ω) :
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ ≪ volume.restrict Ω ∧
      planarEnergy μ = planarInf (closure Ω) ∧
      let v := normalizedPotential μ
      let K := 2 * U_el E v
      FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      0 < K ∧ K = Real.pi*E/(planarEnergy μ).toReal ∧
      K_varENN E Ω = ENNReal.ofReal K ∧
      ∀ f : R2 → ℝ, FiniteField f → Integrable f μ ∧ B_el E v f = K * ∫ x, f x ∂μ := by
  obtain ⟨μ,hμ,hs,hac,he⟩ := P.equilibrium
  have habs := hac.restrict Ω
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂μ, x ∈ Ω from ae_iff.mpr hs)] at habs
  obtain ⟨hv,ht,hn⟩ := P.trace μ hμ (measure_mono_null
    (compl_subset_compl.mpr subset_closure) hs) he
  let v := normalizedPotential μ
  let K := 2 * U_el E v
  have ht' : ∀ᵐ x ∂volume.restrict Ω, v x = 1 :=
    ae_restrict_of_ae_restrict_of_subset subset_closure ht
  have htμ : ∀ᵐ x ∂μ, v x = 1 := ht'.filter_mono habs.ae_le
  have hne : ¬ v =ᵐ[volume] 0 := by
    intro h
    obtain ⟨x,h1,h2⟩ := (htμ.and (h.filter_mono hac.ae_le)).exists
    exact one_ne_zero (h1.symm.trans h2)
  have hp : 0 < K := mul_pos two_pos (finiteField_positive hE hv hne)
  have hK : K = Real.pi*E/(planarEnergy μ).toReal := by
    unfold K v
    rw [planar_unit_norm hE hn,P.capacity,← he,ENNReal.toReal_div,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hI : 0 < (planarEnergy μ).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg ?_
    intro hz
    rw [hK,← hz,div_zero] at hp
    exact lt_irrefl _ hp
  have hf := (ENNReal.toReal_pos_iff.mp hI).2
  have hw (f : R2 → ℝ) (h : FiniteField f) : Integrable f μ ∧ B_el E v f = K * ∫ x, f x ∂μ :=
    ⟨(C μ hac hf f h.1 h.2.1 h.2.2).1,planar_pairing hE C hac hf hI hK hv htμ rfl h⟩
  refine ⟨μ,hμ,habs,he,hv,ht',hp,hK,?_,hw⟩
  change K_varENN E Ω = ENNReal.ofReal (2 * U_el E v)
  unfold K_varENN
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num,
    show U_el E v = (U_elENN E v).toReal by rfl, ENNReal.ofReal_toReal (Galin.finite_elastic hv E)]
  congr 1
  refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv.1 (iInf_le_of_le hv.2.1
    (iInf_le _ (ht'.mono fun _ hx => hx.ge))))) ?_
  refine le_iInf fun f => le_iInf fun hfm => le_iInf fun hl => le_iInf fun hge => ?_
  by_cases htop : gagliardoEnergyENN univ f = ⊤
  · conv_rhs => rw [U_elENN,U_gagENN,htop,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hfin : FiniteField f := ⟨hfm,hl,lt_top_iff_ne_top.mpr htop⟩
  obtain ⟨hi,hpair⟩ := hw f hfin
  apply Galin.energy_ge_of_pairing hE hv hfin
  rw [Galin.B_self hE hv,hpair]
  have h1 : 1 ≤ ∫ x, f x ∂μ := by
    have hge' : (fun _ : R2 => (1:ℝ)) ≤ᵐ[μ] f := hge.filter_mono habs.ae_le
    simpa using integral_mono_ae (integrable_const (1:ℝ)) hi hge'
  exact le_mul_of_one_le_right hp.le h1

end AdhesionContactLaw
