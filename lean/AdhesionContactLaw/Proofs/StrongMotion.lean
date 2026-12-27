-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.StrongPullback

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

local instance : (volume : Measure PairPlane).IsAddHaarMeasure := by
  change ((volume : Measure R2).prod (volume : Measure R2)).IsAddHaarMeasure
  infer_instance

theorem pair_dilation :
    SquareMotion (X := PairPlane) (fun t x => t • x) (fun t => √(t^3)) (fun t => t⁻¹) 1 := by
  refine ⟨?_,?_,?_,fun t => by fun_prop,?_⟩
  · simpa using (show Continuous (fun t : ℝ => √(t^3)) by fun_prop).tendsto 1
  · simpa using tendsto_id.inv₀ (one_ne_zero : (1:ℝ) ≠ 0)
  · intro x
    simpa using (show Continuous (fun t : ℝ => t • x) by fun_prop).tendsto 1
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
  intro f hf hm
  have hcomp : MemLp (fun x => f (t • x)) 2 volume :=
    (memLp_two_iff_integrable_sq
      (hf.comp (by fun_prop : Measurable (fun x => t • x))).aestronglyMeasurable).mpr
      (hm.integrable_sq.comp_smul ht.ne')
  refine ⟨hcomp.const_mul _,?_⟩
  simp_rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ t^3),integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => f x^2) t (hR := ht.le),
    smul_eq_mul,show Module.finrank ℝ PairPlane = 4 by simp [PairPlane,R2]]
  field_simp

theorem pair_translation (v : R2) :
    SquareMotion (X := PairPlane) (fun t x => x+t • (v,v)) (fun _ => 1) (fun _ => 1) 0 := by
  refine ⟨tendsto_const_nhds,tendsto_const_nhds,?_,fun t => by fun_prop,?_⟩
  · intro x
    simpa using (show Continuous (fun t : ℝ => x+t • (v,v)) by fun_prop).tendsto 0
  filter_upwards with t f _ hm
  simp only [one_mul]
  exact ⟨hm.comp_measurePreserving (measurePreserving_add_right volume _),
    integral_add_right_eq_self (fun x => f x^2) _⟩

noncomputable def differenceQuotient (u : R2 → ℝ) (x : PairPlane) : ℝ :=
  (u x.1-u x.2) / √(‖x.1-x.2‖^3)

theorem quotient_meas {u : R2 → ℝ} (hu : Measurable u) : Measurable (differenceQuotient u) := by
  unfold differenceQuotient
  fun_prop

theorem quotient_sq (u : R2 → ℝ) (x : PairPlane) :
    differenceQuotient u x ^ 2 = (u x.1-u x.2)^2 / ‖x.1-x.2‖^3 := by
  rw [differenceQuotient,div_pow,Real.sq_sqrt (by positivity)]

theorem quotient_mem {u : R2 → ℝ} (hu : FiniteField u) :
    MemLp (differenceQuotient u) 2 volume := by
  obtain ⟨U,hU⟩ := HdotHalf.exists_HdotHalf_of_func hu.1 hu.2.1 hu.2.2
  rw [memLp_two_iff_integrable_sq (quotient_meas hu.1).aestronglyMeasurable]
  simp_rw [quotient_sq]
  exact HdotHalf.gagliardo_integrable_of_ae_toLp4 hu.1 hU.symm

theorem energy_quotient (E : ℝ) {u : R2 → ℝ} (hu : Measurable u) :
    U_el E u = (ENNReal.ofReal (E/(16*Real.pi))).toReal *
      (∫ x, differenceQuotient u x^2) := by
  have hmeas := (quotient_meas hu).pow_const 2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    hmeas.aestronglyMeasurable]
  change _ = _ * (∫⁻ x, ENNReal.ofReal (differenceQuotient u x^2)
    ∂(volume.prod volume)).toReal
  rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
  simp only [quotient_sq,U_el,U_gag,U_gagENN,gagliardoEnergyENN,
    Measure.restrict_univ,ENNReal.toReal_mul]

theorem strong_energy_dilate {u : R2 → ℝ} (hu : FiniteField u) (E : ℝ) :
    Tendsto (fun t => U_el E (fun x => dilate t u x - u x)) (𝓝 1) (𝓝 0) := by
  have hl := (pair_dilation.strong (quotient_meas hu.1) (quotient_mem hu)).const_mul
    (ENNReal.ofReal (E/(16*Real.pi))).toReal
  rw [mul_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
  have hm : Measurable (fun x => dilate t u x-u x) := (measurable_dilate hu.1).sub hu.1
  rw [energy_quotient E hm]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [differenceQuotient,dilate,Prod.smul_fst,Prod.smul_snd,← smul_sub,norm_smul,
    Real.norm_of_nonneg ht.le,mul_pow,Real.sqrt_mul (by positivity : 0 ≤ t^3)]
  have hp : 0 < √(t^3) := by positivity
  rw [← mul_div_assoc, mul_div_mul_left _ _ hp.ne']
  ring

theorem strong_energy_translate {u : R2 → ℝ} (hu : FiniteField u) (E : ℝ) (v : R2) :
    Tendsto (fun t : ℝ => U_el E (fun x => translate (t • v) u x - u x)) (𝓝 0) (𝓝 0) := by
  have hl := ((pair_translation v).strong (quotient_meas hu.1) (quotient_mem hu)).const_mul
    (ENNReal.ofReal (E/(16*Real.pi))).toReal
  rw [mul_zero] at hl
  apply hl.congr'
  filter_upwards with t
  have hm : Measurable (fun x => translate (t • v) u x - u x) := by
    have hm := hu.1
    unfold translate
    fun_prop
  rw [energy_quotient E hm]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [differenceQuotient,translate,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    add_sub_add_right_eq_sub,one_mul]
  ring

end AdhesionContactLaw
