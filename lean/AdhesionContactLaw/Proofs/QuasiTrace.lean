-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.QuasiEnergy
public import AdhesionContactLaw.Proofs.Theorem4
public import AdhesionContactLaw.Defs.CitedInputs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

theorem graph_bound {E : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {S O : Set R2} (ho : IsOpen O) (hs : S ⊆ O) {v : R2 → ℝ} (hv : FiniteField v)
    (ht : ∀ᵐ x ∂volume.restrict O, 1 ≤ v x) :
    outerHalfCap S ≤ (ENNReal.ofReal D.C_DL + 1)*gagliardoEnergyENN univ v := by
  unfold outerHalfCap
  refine iInf_le_of_le O (iInf_le_of_le ho (iInf_le_of_le hs (iInf_le_of_le v
    (iInf_le_of_le hv (iInf_le_of_le ht ?_)))))
  rw [add_mul,one_mul]
  exact add_le_add_left (D.deny_lions_L4 v hv.1 hv.2.1) _

theorem quarter_volume_le {S : Set R2} :
    (volume S ^ (1/4:ℝ))^2 ≤ outerHalfCap S := by
  unfold outerHalfCap
  refine le_iInf fun O => le_iInf fun ho => le_iInf fun hs => le_iInf fun v =>
    le_iInf fun _ => le_iInf fun ht => ?_
  have hh : eLpNorm (O.indicator (fun _ => (1:ℝ))) 4 volume ≤ eLpNorm v 4 volume := by
    apply eLpNorm_mono_ae (measurable_const.indicator ho.measurableSet).aestronglyMeasurable
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp ht] with x hx
    by_cases h : x ∈ O
    · rw [indicator_of_mem h, norm_one, Real.norm_eq_abs]
      exact (hx h).trans (le_abs_self _)
    · simp [h]
  rw [eLpNorm_indicator_const ho.measurableSet.nullMeasurableSet (by norm_num) (by norm_num)] at hh
  norm_num at hh
  exact le_trans (pow_le_pow_left ((ENNReal.rpow_le_rpow (measure_mono hs)
    (by norm_num : 0 ≤ (1/4:ℝ))).trans hh) 2) le_self_add

theorem volume_zero_of_polar {S : Set R2} (hs : outerHalfCap S = 0) : volume S = 0 := by
  by_contra hh
  have hp := ENNReal.rpow_pos_of_nonneg (pos_of_ne_zero hh) (by norm_num : 0 ≤ (1/4:ℝ))
  have hle := quarter_volume_le (S := S)
  rw [hs] at hle
  exact (pow_ne_zero 2 hp.ne') (le_bot_iff.mp hle)

theorem QuasiTrace.ae {Ω : Set R2} {v g : R2 → ℝ} (ht : QuasiTrace Ω v g) (hΩ : MeasurableSet Ω) :
    v =ᵐ[volume.restrict Ω] g := by
  obtain ⟨f,hf,_,S,hs,h⟩ := ht
  have hex : ∀ᵐ x ∂volume, x ∉ S := ae_iff.mpr (by simpa using volume_zero_of_polar hs)
  refine EventuallyEq.trans (ae_restrict_of_ae hf.symm) ?_
  apply (ae_restrict_iff' hΩ).mpr
  filter_upwards [hex] with x hx hmem
  exact h x ⟨hmem,hx⟩

theorem rough_chain (E : ℝ) {Ω : Set R2} (hΩ : MeasurableSet Ω) (h : R2 → ℝ) :
    U_roughENN E Ω h ≤ unrestrictedEnergy E Ω h ∧ unrestrictedEnergy E Ω h ≤ quasiRough E Ω h := by
  constructor
  · unfold unrestrictedEnergy U_roughENN
    refine le_iInf fun d => le_iInf fun v => le_iInf fun hv => le_iInf fun ht => ?_
    exact iInf_le_of_le d (iInf_le_of_le v (iInf_le_of_le hv.1 (iInf_le _ ht)))
  · unfold unrestrictedEnergy quasiRough
    refine le_iInf fun d => le_iInf fun v => le_iInf fun hv => le_iInf fun ht => ?_
    exact iInf_le_of_le d (iInf_le_of_le v (iInf_le_of_le hv (iInf_le _ (ht.ae hΩ))))

theorem memLp_two_of_finite_trace {E : ℝ} {Ω : Set R2} (hΩ : volume Ω < ⊤)
    {h : R2 → ℝ} (he : unrestrictedEnergy E Ω h < ⊤) :
    MemLp h 2 (volume.restrict Ω) := by
  unfold unrestrictedEnergy at he
  simp only [iInf_lt_iff] at he
  obtain ⟨d,v,hv,ht,_⟩ := he
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ⟩
  have h2 : MemLp v 2 (volume.restrict Ω) := (hv.2.1.restrict Ω).mono_exponent (by norm_num)
  refine ((memLp_const d).sub h2).ae_eq ?_
  filter_upwards [ht] with x hx
  simp [hx]

end AdhesionContactLaw
