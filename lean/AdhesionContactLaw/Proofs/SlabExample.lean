-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.AnisoGreenAndSlab
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open MeasureTheory Set Filter Topology
namespace AdhesionContactLaw

/-- Even before integrating over x, a zero vertical gradient forces zero
normal trace. A jump at z = 0 cannot encode a nonzero displacement. -/
theorem BondedSlabField.trace_zero_of_vertical_zero {T : ElasticTensor3D} {H : ℝ} {u : R2 → ℝ}
    (F : BondedSlabField T H u) (hH : 0 < H) (x : R2)
    (h : ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) H), F.G x z 2 2 = 0) : u x = 0 := by
  have he := F.vertical_ftc x 2 0 H le_rfl hH.le le_rfl
  rw [F.bottom_bonded x H le_rfl 2, F.top_trace x, intervalIntegral.integral_of_le hH.le,
    integral_Ioc_eq_integral_Ioo, integral_congr_ae (show (fun z => F.G x z 2 2)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) H)] fun _ => (0 : ℝ) from h), integral_zero] at he
  linarith

private lemma slabL1_compact {e : R2 → ℝ → ℝ} (hc : Continuous (Function.uncurry e))
    {K : Set R2} (hK : IsCompact K) (he : ∀ x ∉ K, ∀ z, e x z = 0) :
    SlabL1 1 e := by
  constructor
  · intro x
    have cx : Continuous (e x) := hc.comp (show Continuous (fun z : ℝ => (x,z)) by fun_prop)
    exact cx.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · have hi : Continuous (fun x => ∫ z in Ioo (0 : ℝ) 1, e x z) := by
      simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
    apply hi.integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hK (fun x hx => by simp [he x hx])

/-- The explicit vertical lift of a compactly supported C¹ trace is admissible
at unit thickness. Horizontal derivatives are verified by the line FTC. -/
theorem slab_lift_C1 (T : ElasticTensor3D) {u : R2 → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Nonempty (BondedSlabField T 1 u) := by
  let e₁ : R2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₂ : R2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let w : R2 → ℝ → Fin 3 → ℝ := fun x z i => if i = 2 then max (1 - z) 0 * u x else 0
  let G : SlabGradient := fun x z i j => if i = 2 then
    (if j = 2 then -u x else (1 - z) * fderiv ℝ u x (if j = 0 then e₁ else e₂)) else 0
  have cu := hu.continuous
  have cd := hu.continuous_fderiv (by decide)
  have cw : ∀ i, Continuous (fun p : R2 × ℝ => w p.1 p.2 i) := by
    intro i; by_cases hi : i = 2 <;> simp [w, hi] <;> fun_prop
  have cg : Continuous (Function.uncurry G) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    by_cases hi : i = 2 <;> by_cases hj : j = 2 <;>
      simp [Function.uncurry, G, hi, hj] <;> fun_prop
  refine ⟨⟨w, G, ?_, ?_, fun i => (cw i).measurable, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x; simp [w]
  · intro x z hz i; simp [w, max_eq_right (sub_nonpos.mpr hz)]
  · intro i j
    exact ((continuous_apply j).comp ((continuous_apply i).comp cg)).measurable
  · intro i
    exact slabL1_compact ((cw i).pow 2) hc (fun x hx z => by
      simp [w, image_eq_zero_of_notMem_tsupport hx])
  · intro P hP hq
    have hzero : P (fun _ _ => 0) = 0 := by simpa using hq 0 0
    refine slabL1_compact (hP.comp cg) hc ?_
    intro x hx z
    have hz : fderiv ℝ u x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
    have hG : G x z = fun _ _ => 0 := by
      funext i j; simp [G, hz, image_eq_zero_of_notMem_tsupport hx]
    exact (congrArg P hG).trans hzero
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz e i
    refine Eventually.of_forall fun x => ?_
    by_cases hi : i = 2
    · have he : e 0 • e₁ + e 1 • e₂ = e := by
        ext k; fin_cases k <;> simp [e₁, e₂]
      let d := fun t : ℝ => (1 - z) * fderiv ℝ u (x + t • e) e
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 - z) * u (x + s • e)) (d t) t := by
        intro t
        have hp : HasDerivAt (fun s : ℝ => x + s • e) e t := by
          simpa using (((hasDerivAt_id' t).smul_const e).const_add x)
        exact (((hu.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t hp).const_mul _
      have hc' : Continuous d := by unfold d; fun_prop
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (fun t _ => hd t) (hc'.intervalIntegrable _ _)
      simp only [one_smul, zero_smul, add_zero] at hint
      simp only [w, hi, ↓reduceIte, max_eq_left (sub_nonneg.mpr hz.2.le)]
      rw [← hint]
      apply intervalIntegral.integral_congr
      intro t _
      have hr := congrArg (fderiv ℝ u (x + t • e)) he
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hr
      simp [G, d]
      rw [← hr]; ring
    · simp [G, w, hi]
  · intro x i; by_cases hi : i = 2 <;> simp [G, hi]
  · intro x i a b _ hab hb
    by_cases hi : i = 2 <;> simp [w, G, hi, max_eq_left (sub_nonneg.mpr (hab.trans hb)),
      max_eq_left (sub_nonneg.mpr hb), smul_eq_mul]
    ring

/-- A nonzero trace on a disk gives positive energy at every positive
thickness, for every positive-definite tensor. -/
theorem slab_nonzero_example (T : ElasticTensor3D) :
    ∃ u : R2 → ℝ, u 0 = 1 ∧ ∀ H : ℝ, 0 < H →
      Nonempty (BondedSlabField T H u) ∧ 0 < U_slab_3D T H u := by
  let f : ContDiffBump (0 : R2) := ⟨1, 2, by norm_num, by norm_num⟩
  have h1 : f 0 = 1 := f.one_of_mem_closedBall (by simp [f])
  have hf : ContDiff ℝ 1 (f : R2 → ℝ) := f.contDiff (n := 1)
  obtain ⟨F⟩ := slab_lift_C1 T hf f.hasCompactSupport
  have ci : Continuous (fun x => (f x) ^ 2) := hf.continuous.pow 2
  have hi : Integrable (fun x => (f x) ^ 2) volume :=
    ci.integrable_of_hasCompactSupport (f.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) (by simp))
  have hp : 0 < ∫ x : R2, (f x) ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) ci hi (fun _ => sq_nonneg _) (by simp [h1])
  refine ⟨f, h1, fun H hH => ⟨⟨F.fromUnit hH⟩, ?_⟩⟩
  exact U_slab_3D_pos_of_L2_pos T hH ⟨F.fromUnit hH⟩ hi hp

/-- The orthogonal projection onto symmetric matrices realizes a
positive-definite elasticity tensor on strains. -/
noncomputable def symmetricStrainTensor : ElasticTensor3D where
  C := fun i j k l =>
    ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) / 2
  major_symm := by
    intro i j k l
    simp only [eq_comm, and_comm]
  minor_symm_left := by
    intro i j k l
    simp only [and_comm, add_comm]
  pos_def := by
    refine ⟨1, zero_lt_one, fun G => ?_⟩
    apply le_of_eq
    norm_num [Fin.sum_univ_three]
    ring

theorem slab_positive_witness : ∃ (T : ElasticTensor3D) (u : R2 → ℝ), u 0 = 1 ∧
    ∀ H : ℝ, 0 < H → Nonempty (BondedSlabField T H u) ∧ 0 < U_slab_3D T H u :=
  ⟨symmetricStrainTensor, slab_nonzero_example symmetricStrainTensor⟩

theorem BondedSlabField.trace_measurable {T : ElasticTensor3D} {H : ℝ} {u : R2 → ℝ}
    (F : BondedSlabField T H u) : Measurable u := by
  have h := (F.meas_w 2).comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  have he : (fun x : R2 => F.w x 0 2) = u := funext F.top_trace
  rw [← he]; exact h

theorem BondedSlabField.trace_sq_integrable {T : ElasticTensor3D} {H : ℝ} (hH : 0 < H) {u : R2 → ℝ}
    (F : BondedSlabField T H u) : Integrable (fun x => u x ^ 2) volume := by
  have hP := F.moments (fun M => (M 2 2) ^ 2) (by fun_prop) (by intro c M; ring)
  refine (hP.outer.const_mul H).mono' ((F.trace_measurable).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have he : -u x = ∫ z in (0 : ℝ)..H, F.G x z 2 2 := by
    have h1 := F.vertical_ftc x 2 0 H le_rfl hH.le le_rfl
    rw [F.bottom_bonded x H le_rfl 2, F.top_trace x, zero_sub] at h1
    exact h1
  have hg : IntegrableOn (fun z => F.G x z 2 2) (Ioo 0 H) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le).mp (F.vert_int x 2)).mono_set
      Ioo_subset_Ioc_self
  have hs := hP.inner x
  set c := -u x / H with hc
  have hcst : IntegrableOn (fun _ : ℝ => c ^ 2) (Ioo 0 H) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hm : ∫ z in Ioo (0 : ℝ) H, (2 * c * F.G x z 2 2 - c ^ 2) ≤
      ∫ z in Ioo (0 : ℝ) H, (F.G x z 2 2) ^ 2 :=
    setIntegral_mono_on ((hg.const_mul (2 * c)).sub hcst) hs measurableSet_Ioo
      (fun z _ => by nlinarith [sq_nonneg (F.G x z 2 2 - c)])
  have hv : ∫ z in Ioo (0 : ℝ) H, (2 * c * F.G x z 2 2 - c ^ 2) = u x ^ 2 / H := by
    rw [integral_sub (hg.const_mul (2 * c)) hcst,
      integral_const_mul, setIntegral_const, smul_eq_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le, ← he,
      measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hH.le]
    rw [hc]; field_simp; ring
  rw [hv, div_le_iff₀ hH] at hm
  linarith

/-- On the admissible class, zero minimum energy forces u = 0 a.e. -/
theorem U_slab_3D_zero_forces_zero_trace (T : ElasticTensor3D) {H : ℝ} (hH : 0 < H) {u : R2 → ℝ}
    (hne : Nonempty (BondedSlabField T H u)) (h0 : U_slab_3D T H u = 0) : u =ᵐ[volume] 0 := by
  have hi := BondedSlabField.trace_sq_integrable hH hne.some
  have hle : ¬ 0 < ∫ x, u x ^ 2 := fun hp => (U_slab_3D_pos_of_L2_pos T hH hne hi hp).ne' h0
  have hz : ∫ x, u x ^ 2 = 0 := le_antisymm (not_lt.mp hle) (integral_nonneg fun _ => sq_nonneg _)
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz
  filter_upwards [ha] with x hx
  simpa using hx


/-- Extended energy on arbitrary functions. The real infimum is used
only on admissible traces. An empty class has infinite energy. -/
noncomputable def U_slab_3DENN (T : ElasticTensor3D) (H : ℝ) (u : R2 → ℝ) : ENNReal := by
  classical
  exact if Nonempty (BondedSlabField T H u) then ENNReal.ofReal (U_slab_3D T H u) else ⊤

theorem U_slab_3DENN_lt_top_iff (T : ElasticTensor3D) (H : ℝ) (u : R2 → ℝ) :
    U_slab_3DENN T H u < ⊤ ↔ Nonempty (BondedSlabField T H u) := by
  classical
  unfold U_slab_3DENN
  split <;> simp_all

theorem U_slab_3DENN_pos (T : ElasticTensor3D) {H : ℝ} (hH : 0 < H) {u : R2 → ℝ}
    (hu : ¬ u =ᵐ[volume] 0) : 0 < U_slab_3DENN T H u := by
  classical
  unfold U_slab_3DENN
  split
  · rename_i ha
    have hn : 0 ≤ U_slab_3D T H u := by
      obtain ⟨F⟩ := ha
      refine le_csInf ⟨_, F, rfl⟩ ?_
      rintro _ ⟨G, rfl⟩
      exact integral_nonneg fun _ => integral_nonneg fun _ => T.density_nonneg _
    exact ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hn fun he =>
      hu (U_slab_3D_zero_forces_zero_trace T hH ha he.symm))
  · exact ENNReal.zero_lt_top

theorem U_slab_3DENN_constant (T : ElasticTensor3D) {H : ℝ} (hH : 0 < H) :
    U_slab_3DENN T H (fun _ => 1) = ⊤ := by
  by_contra hne
  obtain ⟨F⟩ := (U_slab_3DENN_lt_top_iff T H _).mp (lt_top_iff_ne_top.mpr hne)
  have hi := BondedSlabField.trace_sq_integrable hH F
  simp [integrable_const_iff, isFiniteMeasure_iff] at hi

end AdhesionContactLaw
