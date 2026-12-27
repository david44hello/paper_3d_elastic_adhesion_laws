-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.AnisoGreenAndSlab
public import AdhesionContactLaw.Paper.Cohesive
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

/-! # The bonded slab on the closure of the space of displacement gradients

The Hilbert space is an L² space of matrix fields. The three forms are
constructed from the tensor. The Korn inequality on homogeneous variations
follows by integration by parts along horizontal and vertical segments.
Dilation continuity transfers the local minimum to the dilation path. -/
open MeasureTheory Set Filter Topology
namespace AdhesionContactLaw.BondedSlab

/-! ## 1. Integrability tools -/

def sqN (M : SlabMatrix) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, M i j ^ 2
noncomputable def symSq (M : SlabMatrix) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ((M i j + M j i) / 2) ^ 2

lemma sqN_nonneg (M : SlabMatrix) : 0 ≤ sqN M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma entry_le_sqN (M : SlabMatrix) (i j : Fin 3) : M i j ^ 2 ≤ sqN M :=
  (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j : Fin 3, M i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma continuous_sqN : Continuous sqN := by unfold sqN; fun_prop
lemma continuous_symSq : Continuous symSq := by unfold symSq; fun_prop
lemma sqN_smul (c : ℝ) (M : SlabMatrix) : sqN (fun i j => c * M i j) = c ^ 2 * sqN M := by
  simp only [sqN, Finset.mul_sum, mul_pow]
lemma symSq_smul (c : ℝ) (M : SlabMatrix) : symSq (fun i j => c * M i j) = c ^ 2 * symSq M := by
  simp only [symSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma l1_mono {H : ℝ} {e g : R2 → ℝ → ℝ} (he : Measurable (Function.uncurry e))
    (hg : SlabL1 H g) (hle : ∀ x z, |e x z| ≤ g x z) : SlabL1 H e where
  inner x := (hg.inner x).mono' (he.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun z => hle x z)
  outer := by
    refine hg.outer.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (he.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioo (0 : ℝ) H))).aestronglyMeasurable
    · exact norm_integral_le_of_norm_le (hg.inner x) (Eventually.of_forall fun z => hle x z)

lemma l1_const_mul {H : ℝ} {e : R2 → ℝ → ℝ} (h : SlabL1 H e) (c : ℝ) :
    SlabL1 H (fun x z => c * e x z) where
  inner x := (h.inner x).const_mul c
  outer := by simp_rw [integral_const_mul]; exact h.outer.const_mul c

lemma l1_add {H : ℝ} {e g : R2 → ℝ → ℝ} (h : SlabL1 H e) (k : SlabL1 H g) :
    SlabL1 H (fun x z => e x z + g x z) where
  inner x := (h.inner x).add (k.inner x)
  outer := by
    have he : (fun x => ∫ z in Ioo 0 H, (e x z + g x z)) =
        fun x => (∫ z in Ioo 0 H, e x z) + ∫ z in Ioo 0 H, g x z :=
      funext fun x => integral_add (h.inner x) (k.inner x)
    rw [he]; exact h.outer.add k.outer

lemma quad_bound {P : SlabMatrix → ℝ} (hc : Continuous P)
    (hq : ∀ (c : ℝ) (M : SlabMatrix), P (fun i j => c * M i j) = c ^ 2 * P M) :
    ∃ C, 0 ≤ C ∧ ∀ M, |P M| ≤ C * sqN M := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : SlabMatrix) 1).exists_bound_of_continuousOn hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C, hC0, fun M => ?_⟩
  by_cases hM : M = 0
  · subst hM
    have h0 : P 0 = 0 := (by simpa using hq 0 0 : P (fun _ _ => 0) = 0)
    rw [h0, abs_zero]; exact mul_nonneg hC0 (sqN_nonneg _)
  · have hn : 0 < ‖M‖ := norm_pos_iff.mpr hM
    have h1 := hq ‖M‖ (fun i j => ‖M‖⁻¹ * M i j)
    have h2 : (fun i j => ‖M‖ * (‖M‖⁻¹ * M i j)) = M := by
      funext i j; rw [mul_inv_cancel_left₀ hn.ne']
    rw [h2] at h1
    have h3 := hC (fun i j => ‖M‖⁻¹ * M i j) (by
      have he : (fun i j => ‖M‖⁻¹ * M i j) = ‖M‖⁻¹ • M := rfl
      rw [he, mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have h4 : ‖M‖ ^ 2 ≤ sqN M := by
      have h5 : ‖M‖ ≤ √(sqN M) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => by
          rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (entry_le_sqN M i j)
      calc ‖M‖ ^ 2 ≤ √(sqN M) ^ 2 := pow_le_pow_left₀ hn.le h5 2
        _ = sqN M := Real.sq_sqrt (sqN_nonneg M)
    rw [h1, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul h3 h4 (sq_nonneg _) hC0

lemma meas_mat {G : SlabGradient} (hm : ∀ i j, Measurable (fun p : R2 × ℝ => G p.1 p.2 i j)) :
    Measurable (fun p : R2 × ℝ => G p.1 p.2) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hm i j

lemma moments_of_sq {H : ℝ} {G : SlabGradient}
    (hm : ∀ i j, Measurable (fun p : R2 × ℝ => G p.1 p.2 i j))
    (h : SlabL1 H (fun x z => sqN (G x z))) : SlabMoments H G := fun P hc hq => by
  obtain ⟨C, _, hC⟩ := quad_bound hc hq
  exact l1_mono (hc.measurable.comp (meas_mat hm)) (l1_const_mul h C) (fun x z => hC _)

lemma sq_of_moments {H : ℝ} {G : SlabGradient} (h : SlabMoments H G) :
    SlabL1 H (fun x z => sqN (G x z)) := h sqN continuous_sqN sqN_smul

lemma prod_integrable {H : ℝ} {G : SlabGradient}
    (hm : ∀ i j, Measurable (fun p : R2 × ℝ => G p.1 p.2 i j)) (h : SlabMoments H G)
    {P : SlabMatrix → ℝ} (hc : Continuous P)
    (hq : ∀ (c : ℝ) (M : SlabMatrix), P (fun i j => c * M i j) = c ^ 2 * P M) :
    Integrable (fun p : R2 × ℝ => P (G p.1 p.2))
      ((volume : Measure R2).prod (volume.restrict (Ioo (0 : ℝ) H))) := by
  have ha := h (fun M => |P M|) hc.abs (fun c M => by rw [hq, abs_mul, abs_of_nonneg (sq_nonneg c)])
  refine (integrable_prod_iff (hc.measurable.comp (meas_mat hm)).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => (h P hc hq).inner x, ?_⟩
  exact ha.outer.congr (Eventually.of_forall fun x => by simp [Function.comp])

/-! ## 2. Bonded fields form an affine family -/

lemma line_integrable {g : R2 → ℝ} (hm : Measurable g) (hg : Integrable (fun x => g x ^ 2) volume)
    (e : R2) : ∀ᵐ x ∂volume, IntervalIntegrable (fun t : ℝ => g (x + t • e)) volume 0 1 := by
  have hmp : MeasurePreserving (fun p : ℝ × R2 => (p.1, p.2 + p.1 • e))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun t x => x + t • e) (by fun_prop)
      (Eventually.of_forall fun t => (measurePreserving_add_right volume (t • e)).map_eq)
  have h1 : Integrable (fun p : ℝ × R2 => g p.2 ^ 2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := hg.comp_snd _
  have h2 := hmp.integrable_comp_of_integrable h1
  filter_upwards [h2.prod_left_ae] with x hx
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((integrable_const (1 : ℝ)).add hx).mono'
    (hm.comp (by fun_prop : Measurable fun t : ℝ => x + t • e)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h3 := sq_nonneg (|g (x + t • e)| - 1)
  have h4 := sq_abs (g (x + t • e))
  simp only [Pi.add_apply, Function.comp_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (g (x + t • e))]

lemma field_line_integrable {T : ElasticTensor3D} {H : ℝ} {u : R2 → ℝ} (F : BondedSlabField T H u) :
    ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) H), ∀ (e : R2) (i j : Fin 3), ∀ᵐ x : R2 ∂volume,
      IntervalIntegrable (fun t : ℝ => F.G (x + t • e) z i j) volume 0 1 := by
  have h : ∀ i j : Fin 3, ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) H),
      Integrable (fun x => F.G x z i j ^ 2) volume := fun i j =>
    (prod_integrable F.meas_G F.moments (P := fun M => M i j ^ 2) (by fun_prop)
      (fun c M => by ring)).prod_left_ae
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with z hz e i j
  exact line_integrable ((F.meas_G i j).comp (measurable_id.prodMk measurable_const)) (hz i j) e

noncomputable def lin {T : ElasticTensor3D} {H : ℝ} {u v t : R2 → ℝ}
    (F : BondedSlabField T H u) (K : BondedSlabField T H v) (a : ℝ)
    (ht : ∀ x, u x + a * v x = t x) : BondedSlabField T H t where
  w := fun x z i => F.w x z i + a * K.w x z i
  G := fun x z i j => F.G x z i j + a * K.G x z i j
  top_trace := fun x => by rw [F.top_trace, K.top_trace, ht]
  bottom_bonded := fun x z hz i => by
    rw [F.bottom_bonded x z hz i, K.bottom_bonded x z hz i]; ring
  meas_w := fun i => (F.meas_w i).add ((K.meas_w i).const_mul a)
  meas_G := fun i j => (F.meas_G i j).add ((K.meas_G i j).const_mul a)
  sq_w := fun i => l1_mono (((F.meas_w i).add ((K.meas_w i).const_mul a)).pow_const 2)
    (l1_add (l1_const_mul (F.sq_w i) 2) (l1_const_mul (K.sq_w i) (2 * a ^ 2))) (fun x z => by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (F.w x z i - a * K.w x z i)])
  moments := by
    have hm : ∀ i j, Measurable (fun p : R2 × ℝ => F.G p.1 p.2 i j + a * K.G p.1 p.2 i j) :=
      fun i j => (F.meas_G i j).add ((K.meas_G i j).const_mul a)
    refine moments_of_sq hm (l1_mono (continuous_sqN.measurable.comp
      (meas_mat (G := fun x z i j => F.G x z i j + a * K.G x z i j) hm))
      (l1_add (l1_const_mul (sq_of_moments F.moments) 2)
        (l1_const_mul (sq_of_moments K.moments) (2 * a ^ 2))) (fun x z => ?_))
    rw [abs_of_nonneg (sqN_nonneg _)]
    simp only [sqN, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (F.G x z i j - a * K.G x z i j)]
  horizontal_ftc := by
    filter_upwards [F.horizontal_ftc, K.horizontal_ftc, field_line_integrable F,
      field_line_integrable K] with z h1 h2 h3 h4 e i
    filter_upwards [h1 e i, h2 e i, h3 e i 0, h3 e i 1, h4 e i 0, h4 e i 1]
      with x k1 k2 a0 a1 b0 b1
    have e1 : F.w (x + e) z i + a * K.w (x + e) z i - (F.w x z i + a * K.w x z i) =
        (F.w (x + e) z i - F.w x z i) + a * (K.w (x + e) z i - K.w x z i) := by ring
    rw [e1, k1, k2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((a0.mul_const _).add (a1.mul_const _))
        (((b0.mul_const _).add (b1.mul_const _)).const_mul a)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  vert_int := fun x i => (F.vert_int x i).add ((K.vert_int x i).const_mul a)
  vertical_ftc := fun x i z₁ z₂ h1 h12 h2 => by
    have hs : uIcc z₁ z₂ ⊆ uIcc 0 H := by
      rw [uIcc_of_le h12, uIcc_of_le ((h1.trans h12).trans h2)]; exact Icc_subset_Icc h1 h2
    rw [intervalIntegral.integral_add ((F.vert_int x i).mono_set hs)
      (((K.vert_int x i).mono_set hs).const_mul a), intervalIntegral.integral_const_mul,
      ← F.vertical_ftc x i z₁ z₂ h1 h12 h2, ← K.vertical_ftc x i z₁ z₂ h1 h12 h2]
    ring

/-- The zero field, built from any admissible field. -/
noncomputable def zeroField {T : ElasticTensor3D} {H : ℝ} {u : R2 → ℝ}
    (F : BondedSlabField T H u) : BondedSlabField T H (fun _ => 0) :=
  lin F F (-1) (fun x => by ring)

/-! ## 3. The gradient class in L²(slab; R⁹) and the three forms -/

abbrev Mat := EuclideanSpace ℝ (Fin 3 × Fin 3)
noncomputable abbrev mu1 : Measure (R2 × ℝ) :=
  (volume : Measure R2).prod (volume.restrict (Ioo (0 : ℝ) 1))

noncomputable def pack (G : SlabGradient) (p : R2 × ℝ) : Mat :=
  WithLp.toLp 2 (fun a : Fin 3 × Fin 3 => G p.1 p.2 a.1 a.2)

lemma pack_apply (G : SlabGradient) (p : R2 × ℝ) (a : Fin 3 × Fin 3) :
    pack G p a = G p.1 p.2 a.1 a.2 := rfl

lemma pack_norm_sq (G : SlabGradient) (p : R2 × ℝ) : ‖pack G p‖ ^ 2 = sqN (G p.1 p.2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [pack_apply, Real.norm_eq_abs, sq_abs, sqN]

lemma pack_memLp {G : SlabGradient} (hm : ∀ i j, Measurable (fun p : R2 × ℝ => G p.1 p.2 i j))
    (h : SlabMoments 1 G) : MemLp (pack G) 2 mu1 := by
  have hp : Measurable (pack G) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun a => hm a.1 a.2)
  rw [memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable]
  simp only [pack_norm_sq]
  exact prod_integrable hm h continuous_sqN sqN_smul

noncomputable def gam {T : ElasticTensor3D} {u : R2 → ℝ} (F : BondedSlabField T 1 u) :
    Lp Mat 2 mu1 := (pack_memLp F.meas_G F.moments).toLp (pack F.G)

lemma gam_lin {T : ElasticTensor3D} {u v t : R2 → ℝ} (F : BondedSlabField T 1 u)
    (K : BondedSlabField T 1 v) (a : ℝ) (ht : ∀ x, u x + a * v x = t x) :
    gam (lin F K a ht) = gam F + a • gam K := by
  unfold gam
  rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  rfl

lemma gam_norm_sq {T : ElasticTensor3D} {u : R2 → ℝ} (F : BondedSlabField T 1 u) :
    ‖gam F‖ ^ 2 = ∫ p, sqN (F.G p.1 p.2) ∂mu1 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(pack_memLp F.meas_G F.moments).coeFn_toLp] with p hp
  change inner ℝ ((gam F) p) ((gam F) p) = _
  rw [show (gam F) p = pack F.G p from hp, real_inner_self_eq_norm_sq, pack_norm_sq]

abbrev Coef := Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℝ

noncomputable def opS (s : Coef) : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => WithLp.toLp 2 (fun a => ∑ b, s a b * M b)
      map_add' := fun M N => by
        ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext a; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring }

lemma opS_inner (s : Coef) (M N : Mat) :
    (inner ℝ (opS s M) N : ℝ) = ∑ a, ∑ b, s a b * M b * N a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change N a * (∑ b, s a b * M b) = _
  rw [mul_comm, Finset.sum_mul]

noncomputable def formB (s : Coef) : Lp Mat 2 mu1 →L[ℝ] Lp Mat 2 mu1 →L[ℝ] ℝ :=
  ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Lp Mat 2 mu1)).toContinuousLinearMap).comp
    ((opS s).compLpL 2 mu1)

lemma formB_apply (s : Coef) (f g : Lp Mat 2 mu1) :
    formB s f g = ∫ p, ∑ a, ∑ b, s a b * f p b * g p a ∂mu1 := by
  change (inner ℝ ((opS s).compLpL 2 mu1 f) g : ℝ) = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(opS s).coeFn_compLpL f] with p hp
  rw [hp, opS_inner]

lemma formB_symm {s : Coef} (hs : ∀ a b, s a b = s b a) (f g : Lp Mat 2 mu1) :
    formB s f g = formB s g f := by
  rw [formB_apply, formB_apply]
  congr 1; funext p
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs b a]; ring

lemma formB_gam (s : Coef) {T : ElasticTensor3D} {u : R2 → ℝ} (F : BondedSlabField T 1 u) :
    formB s (gam F) (gam F) =
      ∫ p, ∑ a : Fin 3 × Fin 3, ∑ b : Fin 3 × Fin 3,
        s a b * F.G p.1 p.2 b.1 b.2 * F.G p.1 p.2 a.1 a.2 ∂mu1 := by
  rw [formB_apply]
  refine integral_congr_ae ?_
  filter_upwards [(pack_memLp F.meas_G F.moments).coeFn_toLp] with p hp
  simp only [show (gam F) p = pack F.G p from hp, pack_apply]

/-! Coefficients at thickness K: K, 1 and 1/K times fixed symmetric matrices. -/

noncomputable def cHH (T : ElasticTensor3D) : Coef := fun a b =>
  if a.2 = 2 then 0 else if b.2 = 2 then 0 else T.C a.1 a.2 b.1 b.2 / 2
noncomputable def cHV (T : ElasticTensor3D) : Coef := fun a b =>
  if a.2 = 2 then (if b.2 = 2 then 0 else T.C a.1 a.2 b.1 b.2 / 2)
    else (if b.2 = 2 then T.C a.1 a.2 b.1 b.2 / 2 else 0)
noncomputable def cVV (T : ElasticTensor3D) : Coef := fun a b =>
  if a.2 = 2 then (if b.2 = 2 then T.C a.1 a.2 b.1 b.2 / 2 else 0) else 0

lemma cHH_symm (T : ElasticTensor3D) (a b) : cHH T a b = cHH T b a := by
  unfold cHH; rw [T.major_symm a.1 a.2 b.1 b.2]; split_ifs <;> rfl
lemma cHV_symm (T : ElasticTensor3D) (a b) : cHV T a b = cHV T b a := by
  unfold cHV; rw [T.major_symm a.1 a.2 b.1 b.2]; split_ifs <;> rfl
lemma cVV_symm (T : ElasticTensor3D) (a b) : cVV T a b = cVV T b a := by
  unfold cVV; rw [T.major_symm a.1 a.2 b.1 b.2]; split_ifs <;> rfl

noncomputable def quadC (s : Coef) (M : SlabMatrix) : ℝ :=
  ∑ a : Fin 3 × Fin 3, ∑ b : Fin 3 × Fin 3, s a b * M b.1 b.2 * M a.1 a.2

lemma continuous_quadC (s : Coef) : Continuous (quadC s) := by unfold quadC; fun_prop
lemma quadC_smul (s : Coef) (c : ℝ) (M : SlabMatrix) :
    quadC s (fun i j => c * M i j) = c ^ 2 * quadC s M := by
  simp only [quadC, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The strain argument at one point. -/
noncomputable def arg (K : ℝ) (M : SlabMatrix) : SlabMatrix :=
  fun i j => slabHorizontal M i j + K⁻¹ * slabVertical M i j

lemma continuous_arg (K : ℝ) : Continuous (arg K) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hj : j = 2 <;> simp [arg, slabHorizontal, slabVertical, hj] <;> fun_prop
lemma arg_smul (K c : ℝ) (M : SlabMatrix) :
    arg K (fun i j => c * M i j) = fun i j => c * arg K M i j := by
  funext i j; by_cases hj : j = 2 <;> simp [arg, slabHorizontal, slabVertical, hj] <;> ring

lemma density_expand (T : ElasticTensor3D) {K : ℝ} (hK : K ≠ 0) (M : SlabMatrix) :
    K * T.density (arg K M) = K * quadC (cHH T) M + 1 * quadC (cHV T) M + K⁻¹ * quadC (cVV T) M := by
  simp only [ElasticTensor3D.density, quadC, Fintype.sum_prod_type, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hj : j = 2 <;> by_cases hl : l = 2 <;>
    simp [arg, slabHorizontal, slabVertical, cHH, cHV, cVV, hj, hl] <;> (try field_simp) <;>
    (try simp)

lemma iter_eq {G : SlabGradient} (hm : ∀ i j, Measurable (fun p : R2 × ℝ => G p.1 p.2 i j))
    (h : SlabMoments 1 G) {P : SlabMatrix → ℝ} (hc : Continuous P)
    (hq : ∀ (c : ℝ) (M : SlabMatrix), P (fun i j => c * M i j) = c ^ 2 * P M) :
    ∫ p, P (G p.1 p.2) ∂mu1 = ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, P (G x z) :=
  integral_prod _ (prod_integrable hm h hc hq)

lemma continuous_density (T : ElasticTensor3D) : Continuous T.density := by
  unfold ElasticTensor3D.density; fun_prop

noncomputable def fam (T : ElasticTensor3D) : Fin 3 → Lp Mat 2 mu1 →L[ℝ] Lp Mat 2 mu1 →L[ℝ] ℝ :=
  ![formB (cHH T), formB (cHV T), formB (cVV T)]
noncomputable def cof : Fin 3 → ℝ → ℝ := ![fun s => s, fun _ => 1, fun s => s⁻¹]

/-- The pulled back energy IS the sum of the three constructed forms. -/
lemma energy_eq (T : ElasticTensor3D) {K : ℝ} (hK : 0 < K) {u : R2 → ℝ}
    (F : BondedSlabField T 1 u) :
    ∑ k : Fin 3, cof k K * fam T k (gam F) (gam F) =
      K * slab3DEnergy T 1 (unitStrainArg K F.G) := by
  have hi := fun s => prod_integrable F.meas_G F.moments (continuous_quadC s) (quadC_smul s)
  have hR : K * slab3DEnergy T 1 (unitStrainArg K F.G) =
      ∫ p, K * T.density (arg K (F.G p.1 p.2)) ∂mu1 := by
    rw [integral_const_mul, iter_eq F.meas_G F.moments (P := fun M => T.density (arg K M))
      ((continuous_density T).comp (continuous_arg K))
      (fun c M => by rw [arg_smul, T.density_smul])]
    rfl
  rw [hR]
  simp only [density_expand T hK.ne']
  have i1 : Integrable (fun p : R2 × ℝ => K * quadC (cHH T) (F.G p.1 p.2)) mu1 := (hi _).const_mul K
  have i2 : Integrable (fun p : R2 × ℝ => 1 * quadC (cHV T) (F.G p.1 p.2)) mu1 := (hi _).const_mul 1
  have i3 : Integrable (fun p : R2 × ℝ => K⁻¹ * quadC (cVV T) (F.G p.1 p.2)) mu1 := (hi _).const_mul K⁻¹
  have i12 : Integrable (fun p : R2 × ℝ => K * quadC (cHH T) (F.G p.1 p.2) +
    1 * quadC (cHV T) (F.G p.1 p.2)) mu1 := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, Fin.sum_univ_three]
  simp only [fam, cof, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, formB_gam, quadC]

/-! ## 4. Coercivity from ONE geometric inequality at thickness one -/

/-- First Korn inequality for unit-thickness fields bonded below with zero normal trace.
No elastic constant, no thickness, no Hilbert space. -/
def UnitKorn (c : ℝ) : Prop :=
  ∀ (T : ElasticTensor3D) (F : BondedSlabField T 1 (fun _ => 0)),
    c * ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, sqN (F.G x z) ≤
      ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, symSq (F.G x z)

lemma dil_int {K : ℝ} (hK : 0 < K) (g : R2 → ℝ) :
    K ^ 2 * ∫ x : R2, g (K • x) = ∫ x : R2, g x := by
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure R2) g K
    (hR := hK.le)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

/-- The inequality at every thickness K follows from the one at thickness one, by a
horizontal change of scale. -/
lemma korn_scaled {c : ℝ} (hc : UnitKorn c) {T : ElasticTensor3D} {K : ℝ} (hK : 0 < K)
    (F : BondedSlabField T 1 (fun _ => 0)) :
    c * ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, sqN (arg K (F.G x z)) ≤
      ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, symSq (arg K (F.G x z)) := by
  let F' : BondedSlabField T 1 (fun _ => 0) :=
    F.rescale zero_lt_one hK zero_lt_one (one_mul 1) (fun _ => rfl)
  have hG : ∀ x z, F'.G x z = fun i j => K * arg K (F.G (K • x) z) i j := by
    intro x z; funext i j
    by_cases hj : j = 2 <;>
      simp [F', BondedSlabField.rescale, slabFactor, arg, slabHorizontal, slabVertical, hj,
        mul_inv_cancel_left₀ hK.ne']
  have h := hc T F'
  simp only [hG, sqN_smul, symSq_smul, integral_const_mul] at h
  rwa [dil_int hK (fun x => ∫ z in Ioo (0 : ℝ) 1, sqN (arg K (F.G x z))),
    dil_int hK (fun x => ∫ z in Ioo (0 : ℝ) 1, symSq (arg K (F.G x z)))] at h

lemma sqN_arg_ge (K : ℝ) (M : SlabMatrix) : min 1 (K⁻¹ ^ 2) * sqN M ≤ sqN (arg K M) := by
  simp only [sqN, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = 2
  · simp only [arg, slabHorizontal, slabVertical, hj, ↓reduceIte, zero_add, mul_pow]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  · simp only [arg, slabHorizontal, slabVertical, hj, ↓reduceIte, mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (one_mul _).le

lemma coercive_on_fields {c : ℝ} (hc0 : 0 < c) (hc : UnitKorn c) (T : ElasticTensor3D) :
    ∃ α₀ > 0, ∀ K : ℝ, 0 < K → ∀ F : BondedSlabField T 1 (fun _ => 0),
      α₀ * min K K⁻¹ * ‖gam F‖ ^ 2 ≤ ∑ k : Fin 3, cof k K * fam T k (gam F) (gam F) := by
  obtain ⟨α₀, hα₀, hpd⟩ := T.pos_def
  refine ⟨α₀ / 2 * c, by positivity, fun K hK F => ?_⟩
  rw [energy_eq T hK F, gam_norm_sq, iter_eq F.meas_G F.moments continuous_sqN sqN_smul]
  have hhom : ∀ {P : SlabMatrix → ℝ}, (∀ (c : ℝ) (M : SlabMatrix), P (fun i j => c * M i j) = c ^ 2 * P M) →
      ∀ (c : ℝ) (M : SlabMatrix), P (arg K (fun i j => c * M i j)) = c ^ 2 * P (arg K M) :=
    fun hP c M => by rw [arg_smul, hP]
  have mono : ∀ {P Q : SlabMatrix → ℝ}, Continuous P → Continuous Q →
      (∀ (c : ℝ) (M : SlabMatrix), P (fun i j => c * M i j) = c ^ 2 * P M) →
      (∀ (c : ℝ) (M : SlabMatrix), Q (fun i j => c * M i j) = c ^ 2 * Q M) → (∀ M, P M ≤ Q M) →
      ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, P (F.G x z) ≤ ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, Q (F.G x z) :=
    fun hP hQ hp hq hle => integral_mono (F.moments _ hP hp).outer (F.moments _ hQ hq).outer
      fun x => integral_mono ((F.moments _ hP hp).inner x) ((F.moments _ hQ hq).inner x)
        fun z => hle _
  have h1 : min 1 (K⁻¹ ^ 2) * ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, sqN (F.G x z) ≤
      ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, sqN (arg K (F.G x z)) := by
    have h := mono (P := fun M => min 1 (K⁻¹ ^ 2) * sqN M) (Q := fun M => sqN (arg K M))
      (continuous_const.mul continuous_sqN) (continuous_sqN.comp (continuous_arg K))
      (fun c M => by rw [sqN_smul]; ring) (hhom sqN_smul) (sqN_arg_ge K)
    simpa only [integral_const_mul] using h
  have h2 : α₀ / 2 * ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, symSq (arg K (F.G x z)) ≤
      ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, T.density (arg K (F.G x z)) := by
    have h := mono (P := fun M => α₀ / 2 * symSq (arg K M)) (Q := fun M => T.density (arg K M))
      (continuous_const.mul (continuous_symSq.comp (continuous_arg K)))
      ((continuous_density T).comp (continuous_arg K))
      (fun c M => by rw [arg_smul, symSq_smul]; ring) (hhom T.density_smul)
      (fun M => by have := hpd (arg K M); unfold ElasticTensor3D.density symSq; linarith)
    simpa only [integral_const_mul] using h
  have h3 := korn_scaled hc hK F
  have hm : min K K⁻¹ = K * min 1 (K⁻¹ ^ 2) := by
    rw [mul_min_of_nonneg _ _ hK.le, mul_one]; congr 1; field_simp
  change _ ≤ K * ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, T.density (arg K (F.G x z))
  set A := ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, sqN (F.G x z)
  set B := ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, sqN (arg K (F.G x z))
  set S := ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, symSq (arg K (F.G x z))
  set E := ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, T.density (arg K (F.G x z))
  calc α₀ / 2 * c * min K K⁻¹ * A = K * (α₀ / 2 * (c * (min 1 (K⁻¹ ^ 2) * A))) := by rw [hm]; ring
    _ ≤ K * (α₀ / 2 * (c * B)) := by gcongr
    _ ≤ K * (α₀ / 2 * S) := by gcongr
    _ ≤ K * E := by gcongr

/-! ## 5. The closed subspace, and the infimum by density -/

/-- Gradient classes of bonded unit fields with zero normal trace. -/
noncomputable def preV (T : ElasticTensor3D) {u : R2 → ℝ} (F₀ : BondedSlabField T 1 u) :
    Submodule ℝ (Lp Mat 2 mu1) where
  carrier := Set.range (fun F : BondedSlabField T 1 (fun _ => 0) => gam F)
  zero_mem' := ⟨lin F₀ F₀ (-1) (fun x => by ring), by
    change gam (lin F₀ F₀ (-1) _) = 0
    rw [gam_lin]; simp⟩
  add_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨K, rfl⟩
    exact ⟨lin F K 1 (fun x => by ring), by
      change gam (lin F K 1 _) = gam F + gam K
      rw [gam_lin, one_smul]⟩
  smul_mem' := by
    rintro a _ ⟨F, rfl⟩
    exact ⟨lin F F (a - 1) (fun x => by ring), by
      change gam (lin F F (a - 1) _) = a • gam F
      rw [gam_lin, sub_smul, one_smul]; abel⟩

noncomputable def qf (T : ElasticTensor3D) (K : ℝ) (v : Lp Mat 2 mu1) : ℝ :=
  ∑ k : Fin 3, cof k K * fam T k v v

lemma continuous_qf (T : ElasticTensor3D) (K : ℝ) : Continuous (qf T K) := by
  unfold qf
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    ((fam T k).continuous₂.comp (continuous_id.prodMk continuous_id))

lemma energy_set (T : ElasticTensor3D) {K : ℝ} (hK : 0 < K) {u : R2 → ℝ} :
    {y : ℝ | ∃ F : BondedSlabField T K u, y = slab3DEnergy T K F.G} =
      Set.range (fun F : BondedSlabField T 1 u => qf T K (gam F)) := by
  ext y; constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.toUnit hK, by
      change qf T K (gam (F.toUnit hK)) = _
      unfold qf
      rw [energy_eq T hK, slab3DEnergy_unit_pullback T hK F]⟩
  · rintro ⟨F, rfl⟩
    refine ⟨F.fromUnit hK, ?_⟩
    change qf T K (gam F) = _
    unfold qf
    rw [energy_eq T hK, slab3DEnergy_unit_pullback T hK, BondedSlabField.toUnit_fromUnit]

/-- The minimum over physical fields equals the minimum over the closed affine space.
No trace realization is used: density and continuity suffice. -/
lemma U_eq_inf (T : ElasticTensor3D) {K : ℝ} (hK : 0 < K) {u : R2 → ℝ}
    (F₀ : BondedSlabField T 1 u) :
    U_slab_3D T K u =
      sInf {y : ℝ | ∃ v ∈ (preV T F₀).topologicalClosure, y = qf T K (gam F₀ + v)} := by
  unfold U_slab_3D
  rw [energy_set T hK]
  set S := Set.range (fun F : BondedSlabField T 1 u => qf T K (gam F))
  have hne : S.Nonempty := ⟨_, F₀, rfl⟩
  have hbd : BddBelow S := by
    have h := U_slab_3D_bddBelow T K u
    rwa [energy_set T hK] at h
  have hpre : ∀ v ∈ preV T F₀, sInf S ≤ qf T K (gam F₀ + v) := by
    rintro _ ⟨F, rfl⟩
    refine csInf_le hbd ⟨lin F₀ F 1 (fun x => by ring), ?_⟩
    change qf T K (gam (lin F₀ F 1 _)) = qf T K (gam F₀ + gam F)
    rw [gam_lin, one_smul]
  have hcl : ∀ v ∈ (preV T F₀).topologicalClosure, sInf S ≤ qf T K (gam F₀ + v) := by
    intro v hv
    have hclosed : IsClosed {v : Lp Mat 2 mu1 | sInf S ≤ qf T K (gam F₀ + v)} :=
      isClosed_le continuous_const ((continuous_qf T K).comp (continuous_const.add continuous_id))
    exact closure_minimal (fun v hv => hpre v hv) hclosed hv
  apply le_antisymm
  · refine le_csInf ⟨_, 0, Submodule.zero_mem _, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩; exact hcl v hv
  · refine csInf_le_csInf ⟨sInf S, ?_⟩ hne ?_
    · rintro _ ⟨v, hv, rfl⟩; exact hcl v hv
    · rintro _ ⟨F, rfl⟩
      refine ⟨gam F - gam F₀, (preV T F₀).le_topologicalClosure
        ⟨lin F F₀ (-1) (fun x => by ring), ?_⟩, by simp⟩
      change gam (lin F F₀ (-1) _) = _
      rw [gam_lin, neg_one_smul, sub_eq_add_neg]

/-! ## 6. C¹ dependence on the thickness, for every admissible trace -/

theorem slab_C1_of_unit_korn {c : ℝ} (hc0 : 0 < c) (hc : UnitKorn c) (T : ElasticTensor3D)
    {u : R2 → ℝ} (hu : Nonempty (BondedSlabField T 1 u)) :
    ∃ dE : ℝ → ℝ, ∀ H : ℝ, 0 < H →
      HasDerivAt (fun s => U_slab_3D T s u) (dE H) H ∧ ContinuousAt dE H ∧ dE H ≤ 0 := by
  obtain ⟨F₀⟩ := hu
  obtain ⟨α₀, hα₀, hco⟩ := coercive_on_fields hc0 hc T
  have hsymm : ∀ k f g, fam T k f g = fam T k g f := by
    intro k f g
    fin_cases k
    · exact formB_symm (cHH_symm T) f g
    · exact formB_symm (cHV_symm T) f g
    · exact formB_symm (cVV_symm T) f g
  let cof' : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun s => -(s ^ 2)⁻¹]
  have key : ∀ H : ℝ, 0 < H → ∃ dE : ℝ → ℝ,
      (∀ᶠ K in 𝓝 H, HasDerivAt (fun s => U_slab_3D T s u) (dE K) K) ∧ ContinuousAt dE H := by
    intro H hH
    have hder : ∀ᶠ K in 𝓝 H, ∀ k, HasDerivAt (cof k) (cof' k K) K := by
      filter_upwards [Ioi_mem_nhds hH] with K hK k
      fin_cases k
      · exact hasDerivAt_id' K
      · exact hasDerivAt_const K (1 : ℝ)
      · exact hasDerivAt_inv (ne_of_gt hK)
    have hcont : ∀ k, ContinuousAt (cof' k) H := fun k => by
      fin_cases k
      · exact continuousAt_const
      · exact continuousAt_const
      · exact (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hH.ne') |>.neg
    let m := min (H / 2) (2 * H)⁻¹
    have hm : 0 < m := lt_min (by positivity) (by positivity)
    have hcoer : ∀ᶠ K in 𝓝 H, ∀ v ∈ (preV T F₀).topologicalClosure,
        α₀ * m * ‖v‖ ^ 2 ≤ ∑ k : Fin 3, cof k K * fam T k v v := by
      filter_upwards [Ioo_mem_nhds (half_lt_self hH) (by linarith : H < 2 * H)] with K hK v hv
      have hK0 : 0 < K := (half_pos hH).trans hK.1
      have hmK : m ≤ min K K⁻¹ := min_le_min hK.1.le (inv_anti₀ hK0 hK.2.le)
      have hclosed : IsClosed {v : Lp Mat 2 mu1 | α₀ * m * ‖v‖ ^ 2 ≤ qf T K v} :=
        isClosed_le (by fun_prop) (continuous_qf T K)
      refine closure_minimal ?_ hclosed hv
      rintro _ ⟨F, rfl⟩
      refine le_trans ?_ (hco K hK0 F)
      gcongr
    obtain ⟨w, _, _, hfam, hE⟩ := envelope_hasDerivAt_quadratic_family
      (preV T F₀).topologicalClosure (preV T F₀).isClosed_topologicalClosure (gam F₀)
      (fam T) hsymm cof cof' (mul_pos hα₀ hm) hder hcont hcoer
    refine ⟨_, ?_, hE⟩
    have heq : ∀ᶠ K in 𝓝 H, U_slab_3D T K u = sInf {y : ℝ | ∃ v ∈
        (preV T F₀).topologicalClosure, y = ∑ k : Fin 3, cof k K * fam T k (gam F₀ + v) (gam F₀ + v)} := by
      filter_upwards [Ioi_mem_nhds hH] with K hK using U_eq_inf T hK F₀
    filter_upwards [hfam, eventually_eventually_nhds.mpr heq] with K hK he
    exact hK.2.2.2.2.2.congr_of_eventuallyEq he
  refine ⟨deriv (fun s => U_slab_3D T s u), fun H hH => ?_⟩
  obtain ⟨dE, h1, h2⟩ := key H hH
  have he : deriv (fun s => U_slab_3D T s u) =ᶠ[𝓝 H] dE := h1.mono fun K hK => hK.deriv
  have hd : HasDerivAt (fun s => U_slab_3D T s u) (deriv (fun s => U_slab_3D T s u) H) H := by
    rw [he.self_of_nhds]; exact h1.self_of_nhds
  refine ⟨hd, h2.congr he.symm, ?_⟩
  have hs := hd.hasDerivWithinAt (s := Ioi H)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hs
  refine le_of_tendsto hs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((U_slab_3D_scale_and_antitone T).2 hH (le_of_lt ht) ⟨F₀.fromUnit hH⟩))
    (sub_nonneg.mpr (le_of_lt ht))

/-! ## 7. The Korn inequality itself, with constant 1/2 -/

abbrev XX := R2 × ℝ
noncomputable abbrev nu : Measure XX := (volume : Measure R2).prod (volume : Measure ℝ)

lemma corr_continuous {φ ψ : XX → ℝ} (hφ : MemLp φ 2 nu) (hψ : MemLp ψ 2 nu) :
    Continuous (fun c : XX => ∫ p, φ (p + c) * ψ p ∂nu) := by
  let sh : C(XX, C(XX, XX)) :=
    (ContinuousMap.mk (fun a : XX × XX => a.2 + a.1) (by fun_prop)).curry
  have hmp : ∀ c : XX, MeasurePreserving (sh c) nu nu := fun c => measurePreserving_add_right nu c
  have h0 : Continuous (fun c : XX => Lp.compMeasurePreserving (sh c) (hmp c) (hφ.toLp φ)) :=
    continuous_const.compMeasurePreservingLp sh.continuous hmp
      (ENNReal.ofNat_ne_top : (2 : ENNReal) ≠ ⊤)
  have h1 : Continuous (fun c : XX =>
      (inner ℝ (hψ.toLp ψ) (Lp.compMeasurePreserving (sh c) (hmp c) (hφ.toLp φ)) : ℝ)) :=
    continuous_const.inner h0
  refine h1.congr fun c => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hφ.toLp φ) (hmp c),
    (hmp c).quasiMeasurePreserving.ae hφ.coeFn_toLp] with p h2 h3 h4
  rw [h2, h3, Function.comp_apply, h4]
  change φ (p + c) * ψ p = _
  rfl

lemma shift_int (φ ψ : XX → ℝ) (c : XX) (s : ℝ) :
    ∫ p, φ (p + s • c) * ψ p ∂nu = ∫ p, ψ (p + (-s) • c) * φ p ∂nu := by
  rw [← integral_add_right_eq_self (μ := nu) (fun p => ψ (p + (-s) • c) * φ p) (s • c)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [neg_smul, add_neg_cancel_right]
  ring

lemma shift_memLp {φ : XX → ℝ} (h : MemLp φ 2 nu) (c : XX) : MemLp (fun p => φ (p + c)) 2 nu :=
  h.comp_measurePreserving (measurePreserving_add_right nu c)

lemma diff_int {φ ψ : XX → ℝ} (hφ : MemLp φ 2 nu) (hψ : MemLp ψ 2 nu) (c : XX) :
    ∫ p, (φ (p + c) - φ p) * ψ p ∂nu = ∫ p, φ (p + c) * ψ p ∂nu - ∫ p, φ p * ψ p ∂nu := by
  have i1 : Integrable (fun p => φ (p + c) * ψ p) nu := (shift_memLp hφ c).integrable_mul hψ
  have i2 : Integrable (fun p => φ p * ψ p) nu := hφ.integrable_mul hψ
  rw [← integral_sub i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun p => sub_mul _ _ _)

lemma avg_tendsto {φ ψ : XX → ℝ} (hφ : MemLp φ 2 nu) (hψ : MemLp ψ 2 nu) (c : XX) :
    Tendsto (fun s : ℝ => ∫ p, (∫ t in (0 : ℝ)..1, φ (p + (t * s) • c)) * ψ p ∂nu)
      (𝓝 0) (𝓝 (∫ p, φ p * ψ p ∂nu)) := by
  have hC := corr_continuous hφ hψ
  have hswap : ∀ s : ℝ, ∫ p, (∫ t in (0 : ℝ)..1, φ (p + (t * s) • c)) * ψ p ∂nu =
      ∫ t in (0 : ℝ)..1, ∫ p, φ (p + (t * s) • c) * ψ p ∂nu := by
    intro s
    simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
    refine integral_integral_swap ?_
    have hmp : MeasurePreserving (fun q : ℝ × XX => (q.1, q.2 + (q.1 * s) • c))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod nu) ((volume.restrict (Ioc (0 : ℝ) 1)).prod nu) :=
      (MeasurePreserving.id _).skew_product (g := fun t p => p + (t * s) • c) (by fun_prop)
        (Eventually.of_forall fun t => (measurePreserving_add_right nu ((t * s) • c)).map_eq)
    have h1 : MemLp (fun q : ℝ × XX => φ q.2) 2 ((volume.restrict (Ioc (0 : ℝ) 1)).prod nu) :=
      hφ.comp_snd _
    have h3 : MemLp (fun q : ℝ × XX => ψ q.2) 2 ((volume.restrict (Ioc (0 : ℝ) 1)).prod nu) :=
      hψ.comp_snd _
    exact ((h1.comp_measurePreserving hmp).integrable_mul h3).swap
  simp_rw [hswap]
  have hcont : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..1, ∫ p, φ (p + (t * s) • c) * ψ p ∂nu) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => ∫ p, φ (p + (t * s) • c) * ψ p ∂nu)
      (hC.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2 * q.1) • c)) 0 1
  simpa using hcont.tendsto 0

/-- Horizontal derivative in the line-integral sense, on the full space. -/
def Hder (c : XX) (u u' : XX → ℝ) : Prop :=
  ∀ s : ℝ, ∀ᵐ p ∂nu, u (p + s • c) - u p = s * ∫ t in (0 : ℝ)..1, u' (p + (t * s) • c)

lemma key {c : XX} {u u' v a b b' : XX → ℝ} {σ : ℝ} (hu' : MemLp u' 2 nu) (hv : MemLp v 2 nu)
    (hb' : MemLp b' 2 nu) (ha : MemLp a 2 nu) (hu : Hder c u u') (hb : Hder c b b')
    (hid : ∀ s : ℝ, ∫ p, (u (p + s • c) - u p) * v p ∂nu =
      σ * ∫ p, (b (p + (-s) • c) - b p) * a p ∂nu) :
    ∫ p, u' p * v p ∂nu = -σ * ∫ p, b' p * a p ∂nu := by
  have h1 := avg_tendsto hu' hv c
  have h2 := (avg_tendsto hb' ha c).comp
    (show Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) by simpa using continuous_neg.tendsto (0 : ℝ))
  have h3 : ∀ s : ℝ, s ≠ 0 → -σ * (∫ p, (∫ t in (0 : ℝ)..1, b' (p + (t * -s) • c)) * a p ∂nu) =
      ∫ p, (∫ t in (0 : ℝ)..1, u' (p + (t * s) • c)) * v p ∂nu := by
    intro s hs
    have e1 : ∫ p, (u (p + s • c) - u p) * v p ∂nu =
        s * ∫ p, (∫ t in (0 : ℝ)..1, u' (p + (t * s) • c)) * v p ∂nu := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hu s] with p hp; rw [hp]; ring
    have e2 : ∫ p, (b (p + (-s) • c) - b p) * a p ∂nu =
        -s * ∫ p, (∫ t in (0 : ℝ)..1, b' (p + (t * -s) • c)) * a p ∂nu := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hb (-s)] with p hp; rw [hp]; ring
    have h := hid s
    rw [e1, e2] at h
    exact mul_left_cancel₀ hs (by linear_combination -h)
  have h4 := ((h2.const_mul (-σ)).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact h3 s hs)
  exact tendsto_nhds_unique (h1.mono_left nhdsWithin_le_nhds) h4

lemma ibp {c : XX} {u u' v v' : XX → ℝ} (hu0 : MemLp u 2 nu) (hu' : MemLp u' 2 nu)
    (hv0 : MemLp v 2 nu) (hv' : MemLp v' 2 nu) (hu : Hder c u u') (hv : Hder c v v') :
    ∫ p, u' p * v p ∂nu = -∫ p, v' p * u p ∂nu := by
  have h := key (σ := 1) hu' hv0 hv' hu0 hu hv (fun s => by
    rw [one_mul, diff_int hu0 hv0, diff_int hv0 hu0, shift_int]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _))
  simpa using h

/-- ∂₁f ∂₀g and ∂₀f ∂₁g have the same integral. -/
lemma cross_horizontal {c d : XX} {f fc fd g gc gd : XX → ℝ} (h0 : MemLp f 2 nu)
    (hc : MemLp fc 2 nu) (hd : MemLp fd 2 nu) (k0 : MemLp g 2 nu) (kc : MemLp gc 2 nu)
    (kd : MemLp gd 2 nu) (Hc : Hder c f fc) (Hd : Hder d f fd) (Kc : Hder c g gc)
    (Kd : Hder d g gd) : ∫ p, gd p * fc p ∂nu = ∫ p, fd p * gc p ∂nu := by
  have h := key (σ := -1) kd hc hd kc Kd Hd (fun s => by
    have hτ : Hder c (fun p => g (p + s • d)) (fun p => gc (p + s • d)) := fun r => by
      filter_upwards [(measurePreserving_add_right nu (s • d)).quasiMeasurePreserving.ae (Kc r)]
        with p hp
      simp only [add_right_comm p _ (s • d)]
      exact hp
    have e1 := ibp h0 hc k0 kc Hc Kc
    have e2 := ibp h0 hc (shift_memLp k0 (s • d)) (shift_memLp kc (s • d)) Hc hτ
    rw [diff_int k0 hc, diff_int h0 kc, ← shift_int gc f d s]
    have e3 : ∫ p, g (p + s • d) * fc p ∂nu = ∫ p, fc p * g (p + s • d) ∂nu :=
      integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
    have e4 : ∫ p, g p * fc p ∂nu = ∫ p, fc p * g p ∂nu :=
      integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
    have e5 : ∫ p, f p * gc p ∂nu = ∫ p, gc p * f p ∂nu :=
      integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
    rw [e3, e4, e5, e1, e2]; ring)
  simpa using h

/-- ∂_c f ∂_z g and ∂_z f ∂_c g have the same integral, given the vertical product rule. -/
lemma cross_vertical {c : XX} {f fc fz g gc gz : XX → ℝ} (h0 : MemLp f 2 nu)
    (hc : MemLp fc 2 nu) (hz : MemLp fz 2 nu) (k0 : MemLp g 2 nu) (kc : MemLp gc 2 nu)
    (kz : MemLp gz 2 nu) (Hc : Hder c f fc) (Kc : Hder c g gc)
    (V : ∀ s : ℝ, ∫ p, f (p + s • c) * gz p ∂nu = -∫ p, fz (p + s • c) * g p ∂nu) :
    ∫ p, fc p * gz p ∂nu = ∫ p, gc p * fz p ∂nu := by
  have h := key (σ := -1) hc kz kc hz Hc Kc (fun s => by
    have v0 := V 0
    simp only [zero_smul, add_zero] at v0
    rw [diff_int h0 kz, diff_int k0 hz, ← shift_int fz g c s, V s, v0]
    have e5 : ∫ p, g p * fz p ∂nu = ∫ p, fz p * g p ∂nu :=
      integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
    rw [e5]; ring)
  simpa using h

/-- Product rule on one vertical line, for primitives of integrable functions. -/
lemma ibp_line {f g f' g' : ℝ → ℝ} (hf' : IntervalIntegrable f' volume 0 1)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hf : ∀ z ∈ Ioo (0 : ℝ) 1, f z = ∫ y in (0 : ℝ)..z, f' y)
    (hg : ∀ z ∈ Ioo (0 : ℝ) 1, g z = -∫ y in z..1, g' y) :
    ∫ z in Ioo (0 : ℝ) 1, f z * g' z = -∫ z in Ioo (0 : ℝ) 1, f' z * g z := by
  have jf : Integrable f' (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf').mono_set Ioo_subset_Ioc_self
  have jg : Integrable g' (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg').mono_set Ioo_subset_Ioc_self
  have ef : ∀ z ∈ Ioo (0 : ℝ) 1, f z * g' z =
      ∫ y in Ioo (0 : ℝ) 1, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q => g' q.1 * f' q.2) (z, y) := by
    intro z hz
    have h1 : ∀ y, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q => g' q.1 * f' q.2) (z, y) =
        g' z * (Iio z).indicator f' y := fun y => by
      by_cases h : y < z <;> simp [h]
    simp only [h1]
    rw [integral_const_mul, setIntegral_indicator measurableSet_Iio, hf z hz,
      intervalIntegral.integral_of_le hz.1.le, integral_Ioc_eq_integral_Ioo, mul_comm]
    congr 3
    ext y; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
    constructor
    · rintro ⟨a, b⟩; exact ⟨⟨a, b.trans hz.2⟩, b⟩
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  have eg : ∀ y ∈ Ioo (0 : ℝ) 1, f' y * g y =
      -∫ z in Ioo (0 : ℝ) 1, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q => g' q.1 * f' q.2) (z, y) := by
    intro y hy
    have h1 : ∀ z, {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q => g' q.1 * f' q.2) (z, y) =
        f' y * (Ioi y).indicator g' z := fun z => by
      by_cases h : y < z <;> simp [h, mul_comm]
    simp only [h1]
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ioi, hg y hy,
      intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo, mul_neg]
    congr 4
    ext z; simp only [mem_Ioo, mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨a, b⟩; exact ⟨⟨hy.1.trans a, b⟩, a⟩
    · rintro ⟨⟨_, b⟩, a⟩; exact ⟨a, b⟩
  rw [setIntegral_congr_fun measurableSet_Ioo ef, setIntegral_congr_fun measurableSet_Ioo eg,
    integral_neg, neg_neg]
  refine integral_integral_swap ?_
  exact (jg.mul_prod jf).indicator (measurableSet_lt measurable_snd measurable_fst)

/-! ## 8. Korn for bonded slab fields with zero normal trace -/

noncomputable def ext0 (f : XX → ℝ) (p : XX) : ℝ := if p.2 ∈ Ioo (0 : ℝ) 1 then f p else 0

lemma ext0_eq (f : XX → ℝ) :
    ext0 f = (univ ×ˢ Ioo (0 : ℝ) 1 : Set XX).indicator f := by
  funext p; by_cases h : p.2 ∈ Ioo (0 : ℝ) 1 <;> simp [ext0, h, indicator]

lemma strip_meas : MeasurableSet (univ ×ˢ Ioo (0 : ℝ) 1 : Set XX) :=
  MeasurableSet.univ.prod measurableSet_Ioo

lemma nu_strip : nu.restrict (univ ×ˢ Ioo (0 : ℝ) 1) = mu1 := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

lemma ext0_meas {f : XX → ℝ} (hf : Measurable f) : Measurable (ext0 f) := by
  rw [ext0_eq]; exact hf.indicator strip_meas

lemma ext0_memLp {f : XX → ℝ} (hf : Measurable f) (h : Integrable (fun p => f p ^ 2) mu1) :
    MemLp (ext0 f) 2 nu := by
  rw [ext0_eq, memLp_indicator_iff_restrict strip_meas.nullMeasurableSet, nu_strip]
  exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h

lemma ext0_mul_int (f g : XX → ℝ) :
    ∫ p, ext0 f p * ext0 g p ∂nu = ∫ p, f p * g p ∂mu1 := by
  rw [← nu_strip, ← integral_indicator strip_meas]
  congr 1; funext p
  by_cases h : p.2 ∈ Ioo (0 : ℝ) 1 <;> simp [ext0, h, indicator]

section Fields
variable {T : ElasticTensor3D} {u : R2 → ℝ} (F : BondedSlabField T 1 u)

noncomputable def WW (i : Fin 3) : XX → ℝ := ext0 fun p => F.w p.1 p.2 i
noncomputable def DD (i j : Fin 3) : XX → ℝ := ext0 fun p => F.G p.1 p.2 i j
noncomputable def cc (k : Fin 2) : XX := (EuclideanSpace.single k (1 : ℝ), 0)

lemma WW_meas (i : Fin 3) : Measurable (WW F i) := ext0_meas (F.meas_w i)
lemma DD_meas (i j : Fin 3) : Measurable (DD F i j) := ext0_meas (F.meas_G i j)

lemma WW_memLp (i : Fin 3) : MemLp (WW F i) 2 nu := by
  refine ext0_memLp (F.meas_w i) ?_
  refine (integrable_prod_iff ((F.meas_w i).pow_const 2).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => (F.sq_w i).inner x, ?_⟩
  refine (F.sq_w i).outer.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_of_nonneg (sq_nonneg _)]

lemma DD_memLp (i j : Fin 3) : MemLp (DD F i j) 2 nu :=
  ext0_memLp (F.meas_G i j) (prod_integrable F.meas_G F.moments (P := fun M => M i j ^ 2)
    (by fun_prop) (fun c M => by ring))

lemma field_hder (k : Fin 2) (i : Fin 3) :
    Hder (cc k) (WW F i) (DD F i (Fin.castSucc k)) := by
  intro s
  have hM : Measurable (fun p : XX =>
      ∫ t in (0 : ℝ)..1, DD F i (Fin.castSucc k) (p + (t * s) • cc k)) := by
    have h2 : (fun p : XX => ∫ t in (0 : ℝ)..1, DD F i (Fin.castSucc k) (p + (t * s) • cc k)) =
        fun p : XX => ∫ t in Ioc (0 : ℝ) 1, DD F i (Fin.castSucc k) (p + (t * s) • cc k) :=
      funext fun p => intervalIntegral.integral_of_le zero_le_one
    rw [h2]
    have h1 : Measurable (fun q : XX × ℝ => DD F i (Fin.castSucc k) (q.1 + (q.2 * s) • cc k)) :=
      (DD_meas F i _).comp (by fun_prop)
    exact (h1.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  have hL : Measurable (fun p : XX => WW F i (p + s • cc k) - WW F i p) :=
    ((WW_meas F i).comp (by fun_prop : Measurable fun p : XX => p + s • cc k)).sub (WW_meas F i)
  have hm : MeasurableSet {p : XX | WW F i (p + s • cc k) - WW F i p =
      s * ∫ t in (0 : ℝ)..1, DD F i (Fin.castSucc k) (p + (t * s) • cc k)} :=
    measurableSet_eq_fun hL (hM.const_mul s)
  refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
  refine (Measure.ae_ae_comm (p := fun x z => WW F i ((x, z) + s • cc k) - WW F i (x, z) =
      s * ∫ t in (0 : ℝ)..1, DD F i (Fin.castSucc k) ((x, z) + (t * s) • cc k)) hm).mpr ?_
  have hsh : ∀ (x : R2) (z r : ℝ), ((x, z) : XX) + r • cc k =
      (x + r • EuclideanSpace.single k (1 : ℝ), z) := fun x z r => by simp [cc]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp F.horizontal_ftc] with z hz
  by_cases hm' : z ∈ Ioo (0 : ℝ) 1
  · filter_upwards [hz hm' (s • EuclideanSpace.single k (1 : ℝ)) i] with x hx
    simp only [hsh, WW, DD, ext0, hm', ↓reduceIte]
    rw [hx, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_smul]
    fin_cases k <;> simp <;> ring
  · exact Eventually.of_forall fun x => by simp [hsh, WW, DD, ext0, hm']

end Fields

lemma field_vertical {T : ElasticTensor3D} (F : BondedSlabField T 1 (fun _ => 0)) (k : Fin 2)
    (i : Fin 3) (s : ℝ) :
    ∫ p, WW F 2 (p + s • cc k) * DD F i 2 p ∂nu =
      -∫ p, DD F 2 2 (p + s • cc k) * WW F i p ∂nu := by
  have hsh : ∀ (x : R2) (z r : ℝ), ((x, z) : XX) + r • cc k =
      (x + r • EuclideanSpace.single k (1 : ℝ), z) := fun x z r => by simp [cc]
  have i1 : Integrable (fun p => WW F 2 (p + s • cc k) * DD F i 2 p) nu :=
    (shift_memLp (WW_memLp F 2) (s • cc k)).integrable_mul (DD_memLp F i 2)
  have i2 : Integrable (fun p => DD F 2 2 (p + s • cc k) * WW F i p) nu :=
    (shift_memLp (DD_memLp F 2 2) (s • cc k)).integrable_mul (WW_memLp F i)
  rw [integral_prod _ i1, integral_prod _ i2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  set y := x + s • EuclideanSpace.single k (1 : ℝ) with hy
  have a1 : ∀ z : ℝ, WW F 2 ((x, z) + s • cc k) * DD F i 2 (x, z) =
      (Ioo (0 : ℝ) 1).indicator (fun z => F.w y z 2 * F.G x z i 2) z := fun z => by
    by_cases h : z ∈ Ioo (0 : ℝ) 1 <;> simp [hsh, WW, DD, ext0, h, indicator, hy]
  have a2 : ∀ z : ℝ, DD F 2 2 ((x, z) + s • cc k) * WW F i (x, z) =
      (Ioo (0 : ℝ) 1).indicator (fun z => F.G y z 2 2 * F.w x z i) z := fun z => by
    by_cases h : z ∈ Ioo (0 : ℝ) 1 <;> simp [hsh, WW, DD, ext0, h, indicator, hy]
  change ∫ z, WW F 2 ((x, z) + s • cc k) * DD F i 2 (x, z) =
    -∫ z, DD F 2 2 ((x, z) + s • cc k) * WW F i (x, z)
  simp only [a1, a2]
  rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo]
  refine ibp_line (F.vert_int y 2) (F.vert_int x i) (fun z hz => ?_) (fun z hz => ?_)
  · have h := F.vertical_ftc y 2 0 z le_rfl hz.1.le hz.2.le
    rw [F.top_trace y, sub_zero] at h; exact h
  · have h := F.vertical_ftc x i z 1 hz.1.le hz.2.le le_rfl
    rw [F.bottom_bonded x 1 le_rfl i, zero_sub] at h; linarith

/-- Korn's inequality for this class holds with constant 1/2. It is an identity plus a square. -/
theorem unit_korn_half : UnitKorn (1 / 2) := by
  intro T F
  rw [← iter_eq F.meas_G F.moments continuous_sqN sqN_smul,
    ← iter_eq F.meas_G F.moments continuous_symSq symSq_smul]
  have n01 : ∫ p, F.G p.1 p.2 0 1 * F.G p.1 p.2 1 0 ∂mu1 =
      ∫ p, F.G p.1 p.2 0 0 * F.G p.1 p.2 1 1 ∂mu1 := by
    have h := cross_horizontal (WW_memLp F 0) (DD_memLp F 0 0) (DD_memLp F 0 1) (WW_memLp F 1)
      (DD_memLp F 1 0) (DD_memLp F 1 1) (field_hder F 0 0) (field_hder F 1 0) (field_hder F 0 1)
      (field_hder F 1 1)
    rw [DD, DD, DD, DD, ext0_mul_int, ext0_mul_int] at h
    rw [← h]; exact integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
  have nk2 : ∀ k : Fin 2, ∫ p, F.G p.1 p.2 (Fin.castSucc k) 2 * F.G p.1 p.2 2 (Fin.castSucc k) ∂mu1 =
      ∫ p, F.G p.1 p.2 (Fin.castSucc k) (Fin.castSucc k) * F.G p.1 p.2 2 2 ∂mu1 := by
    intro k
    have h := cross_vertical (WW_memLp F 2) (DD_memLp F 2 (Fin.castSucc k)) (DD_memLp F 2 2)
      (WW_memLp F (Fin.castSucc k)) (DD_memLp F (Fin.castSucc k) (Fin.castSucc k))
      (DD_memLp F (Fin.castSucc k) 2) (field_hder F k 2) (field_hder F k (Fin.castSucc k))
      (field_vertical F k (Fin.castSucc k))
    rw [DD, DD, DD, DD, ext0_mul_int, ext0_mul_int] at h
    rw [← h]; exact integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
  have n02 := nk2 0
  have n12 := nk2 1
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at n02 n12
  have hi : ∀ i j k l : Fin 3, Integrable (fun p : XX => F.G p.1 p.2 i j * F.G p.1 p.2 k l) mu1 :=
    fun i j k l => prod_integrable F.meas_G F.moments (P := fun M => M i j * M k l) (by fun_prop)
      (fun c M => by ring)
  have hpt : ∀ M : SlabMatrix, symSq M = 1 / 2 * sqN M + 1 / 2 * (M 0 0 + M 1 1 + M 2 2) ^ 2 +
      ((M 0 1 * M 1 0 - M 0 0 * M 1 1) + ((M 0 2 * M 2 0 - M 0 0 * M 2 2) +
        (M 1 2 * M 2 1 - M 1 1 * M 2 2))) := fun M => by
    simp only [symSq, sqN, Fin.sum_univ_three]; ring
  have j1 : Integrable (fun p : XX => 1 / 2 * sqN (F.G p.1 p.2)) mu1 :=
    (prod_integrable F.meas_G F.moments continuous_sqN sqN_smul).const_mul _
  have j2 : Integrable (fun p : XX =>
      1 / 2 * (F.G p.1 p.2 0 0 + F.G p.1 p.2 1 1 + F.G p.1 p.2 2 2) ^ 2) mu1 :=
    (prod_integrable F.meas_G F.moments (P := fun M => (M 0 0 + M 1 1 + M 2 2) ^ 2) (by fun_prop)
      (fun c M => by ring)).const_mul _
  have k1 : Integrable (fun p : XX => F.G p.1 p.2 0 1 * F.G p.1 p.2 1 0 -
      F.G p.1 p.2 0 0 * F.G p.1 p.2 1 1) mu1 := (hi 0 1 1 0).sub (hi 0 0 1 1)
  have k2 : Integrable (fun p : XX => F.G p.1 p.2 0 2 * F.G p.1 p.2 2 0 -
      F.G p.1 p.2 0 0 * F.G p.1 p.2 2 2) mu1 := (hi 0 2 2 0).sub (hi 0 0 2 2)
  have k3 : Integrable (fun p : XX => F.G p.1 p.2 1 2 * F.G p.1 p.2 2 1 -
      F.G p.1 p.2 1 1 * F.G p.1 p.2 2 2) mu1 := (hi 1 2 2 1).sub (hi 1 1 2 2)
  have k23 : Integrable (fun p : XX => (F.G p.1 p.2 0 2 * F.G p.1 p.2 2 0 -
      F.G p.1 p.2 0 0 * F.G p.1 p.2 2 2) + (F.G p.1 p.2 1 2 * F.G p.1 p.2 2 1 -
      F.G p.1 p.2 1 1 * F.G p.1 p.2 2 2)) mu1 := k2.add k3
  have k123 : Integrable (fun p : XX => (F.G p.1 p.2 0 1 * F.G p.1 p.2 1 0 -
      F.G p.1 p.2 0 0 * F.G p.1 p.2 1 1) + ((F.G p.1 p.2 0 2 * F.G p.1 p.2 2 0 -
      F.G p.1 p.2 0 0 * F.G p.1 p.2 2 2) + (F.G p.1 p.2 1 2 * F.G p.1 p.2 2 1 -
      F.G p.1 p.2 1 1 * F.G p.1 p.2 2 2))) mu1 := k1.add k23
  have j12 : Integrable (fun p : XX => 1 / 2 * sqN (F.G p.1 p.2) +
      1 / 2 * (F.G p.1 p.2 0 0 + F.G p.1 p.2 1 1 + F.G p.1 p.2 2 2) ^ 2) mu1 := j1.add j2
  simp only [hpt]
  rw [integral_add j12 k123, integral_add j1 j2, integral_add k1 k23, integral_add k2 k3,
    integral_sub (hi 0 1 1 0) (hi 0 0 1 1), integral_sub (hi 0 2 2 0) (hi 0 0 2 2),
    integral_sub (hi 1 2 2 1) (hi 1 1 2 2), n01, n02, n12, integral_const_mul]
  have hpos : 0 ≤ ∫ p : XX,
      1 / 2 * (F.G p.1 p.2 0 0 + F.G p.1 p.2 1 1 + F.G p.1 p.2 2 2) ^ 2 ∂mu1 :=
    integral_nonneg fun p => by positivity
  linarith

/-- For every positive-definite tensor and every trace with a finite-energy field:
the energy is C¹ and non-increasing in the thickness on (0, ∞). The proof uses the concrete Korn inequality above. -/
theorem slab_C1 (T : ElasticTensor3D) {u : R2 → ℝ} (hu : Nonempty (BondedSlabField T 1 u)) :
    ∃ dE : ℝ → ℝ, ∀ H : ℝ, 0 < H →
      HasDerivAt (fun s => U_slab_3D T s u) (dE H) H ∧ ContinuousAt dE H ∧ dE H ≤ 0 :=
  slab_C1_of_unit_korn (by norm_num) unit_korn_half T hu

/-! ## 9. Horizontal dilation is strongly continuous in the slab energy
The block `StripMotion` is the library's `SquareMotion` (Proofs/StrongPullback.lean) with
the plane pair replaced by plane times line. The proof text is otherwise unchanged. -/

/-- Pullbacks with a varying scalar factor, squared-norm multiplier
and continuous spatial motion. The hypotheses below concern only
the change of variables formula, not continuity in the energy norm. -/
structure StripMotion (T : ℝ → XX → XX) (a r : ℝ → ℝ) (b : ℝ) : Prop where
  scalar : Tendsto a (𝓝 b) (𝓝 1)
  factor : Tendsto r (𝓝 b) (𝓝 1)
  point : ∀ x, Tendsto (fun t => T t x) (𝓝 b) (𝓝 x)
  spatial : ∀ t, Continuous (T t)
  pull : ∀ᶠ t in 𝓝 b, ∀ f : XX → ℝ, Measurable f → MemLp f 2 volume →
    MemLp (fun x => a t * f (T t x)) 2 volume ∧
    (∫ x, (a t * f (T t x))^2) = r t * ∫ x, f x^2

namespace StripMotion
variable {T : ℝ → XX → XX} {a r : ℝ → ℝ} {b : ℝ}

theorem compact_limit (M : StripMotion T a r b) {g : XX → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hm : MemLp g 2 volume) :
    Tendsto (fun t => ∫ x, (a t * g (T t x) - g x)^2) (𝓝 b) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hg
  let G := fun t x => a t*g (T t x)
  have hlim : Tendsto (fun t => ∫ x, G t x*g x) (𝓝 b) (𝓝 (∫ x, g x^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (2*C)*‖g x‖)
      (Eventually.of_forall fun t => ((continuous_const.mul (hg.comp
        (M.spatial t))).mul hg).aestronglyMeasurable) ?_
      ((hg.integrable_of_hasCompactSupport hs).norm.const_mul _) ?_
    · filter_upwards [M.scalar.norm.eventually (gt_mem_nhds (by norm_num : ‖(1:ℝ)‖ < 2))]
        with t ht
      filter_upwards with x
      unfold G
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ht.le (hC _) (norm_nonneg _) (by norm_num)) (norm_nonneg _)
    · filter_upwards with x
      simpa [G,pow_two] using (M.scalar.mul (hg.continuousAt.tendsto.comp
        (M.point x))).mul_const (g x)
  have hlim' := ((M.factor.mul_const (∫ x, g x^2)).sub
    (hlim.const_mul 2)).add_const (∫ x, g x^2)
  rw [show 1*(∫ x, g x^2)-2*(∫ x, g x^2)+(∫ x, g x^2)=0 by ring] at hlim'
  apply hlim'.congr'
  filter_upwards [M.pull] with t ht
  obtain ⟨htg,he⟩ := ht g hg.measurable hm
  have hi : Integrable (fun x => G t x * g x) volume := htg.integrable_mul hm
  have hi' : Integrable (fun x => (G t x)^2) volume := htg.integrable_sq
  change r t * (∫ x, g x^2) - 2 * (∫ x, G t x*g x) + (∫ x, g x^2) = _
  rw [← he,← integral_const_mul]
  change (∫ x, G t x ^ 2) - (∫ x, 2*(G t x*g x)) + (∫ x, g x^2) = _
  have hj : Integrable (fun x => G t x^2 - 2*(G t x*g x)) volume := hi'.sub (hi.const_mul 2)
  rw [← integral_sub hi' (hi.const_mul 2),← integral_add hj hm.integrable_sq]
  apply integral_congr_ae
  filter_upwards with x
  unfold G
  ring

theorem strong (M : StripMotion T a r b) {f : XX → ℝ} (hf : Measurable f)
    (hm : MemLp f 2 volume) :
    Tendsto (fun t => ∫ x, (a t * f (T t x) - f x)^2) (𝓝 b) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hm
  obtain ⟨g,hs,he,hg,hgm⟩ := hm'.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num : (0:ℝ)<2) (by positivity : 0 < ε/20)
  norm_num [Real.norm_eq_abs] at he hgm
  have hl := M.compact_limit hg hs hgm
  filter_upwards [hl.eventually (gt_mem_nhds (by positivity : 0 < ε/20)),
    M.factor.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),M.pull] with t hlt hr ht
  let F := fun x => a t*f (T t x)
  let G := fun x => a t*g (T t x)
  let d := fun x => f x-g x
  have hF : MemLp F 2 volume := (ht f hf hm).1
  have hG : MemLp G 2 volume := (ht g hg.measurable hgm).1
  have hd : MemLp d 2 volume := hm.sub hgm
  have h₁ : Integrable (fun x => (F x-G x)^2) volume := (hF.sub hG).integrable_sq
  have h₂ : Integrable (fun x => (G x-g x)^2) volume := (hG.sub hgm).integrable_sq
  have h₃ : Integrable (fun x => (f x-g x)^2) volume := hd.integrable_sq
  have h₄ : Integrable (fun x => (F x-f x)^2) volume := (hF.sub hm).integrable_sq
  have hu : (∫ x, (F x-G x)^2) = r t * (∫ x, (f x-g x)^2) := by
    simp_rw [F,G,← mul_sub]
    exact (ht d (hf.sub hg.measurable) hd).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  have hb : (∫ x, (F x-f x)^2) ≤
      ∫ x, 4*((F x-G x)^2+(G x-g x)^2+(f x-g x)^2) := by
    apply integral_mono h₄ (((h₁.add h₂).add h₃).const_mul 4)
    intro x
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (F x-G x-(G x-g x)),sq_nonneg (F x-g x+(f x-g x)),sq_nonneg (f x-g x)]
  have h12 : Integrable (fun x => (F x-G x)^2+(G x-g x)^2) volume := h₁.add h₂
  rw [integral_const_mul,integral_add h12 h₃,integral_add h₁ h₂,hu] at hb
  change (∫ x, (G x-g x)^2) < ε/20 at hlt
  have hi : 0 ≤ ∫ x, (f x-g x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  change (∫ x, (F x-f x)^2) < ε
  linarith [mul_le_mul_of_nonneg_right hr.le hi]

end StripMotion

local instance : (volume : Measure XX).IsAddHaarMeasure := by
  change ((volume : Measure R2).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

lemma strip_int {t : ℝ} (ht : 0 < t) {f : XX → ℝ} (hf : Measurable f) (hi : Integrable f nu) :
    Integrable (fun p : XX => f (t • p.1, p.2)) nu ∧
      ∫ p, f (t • p.1, p.2) ∂nu = (t ^ 2)⁻¹ * ∫ p, f p ∂nu := by
  have hm : Measurable (fun p : XX => f (t • p.1, p.2)) := hf.comp (by fun_prop)
  have hsc : ∀ g : R2 → ℝ, ∫ x, g (t • x) = (t ^ 2)⁻¹ * ∫ x, g x := fun g => by
    rw [Measure.integral_comp_smul_of_nonneg volume g t (hR := ht.le), smul_eq_mul]
    simp
  have h1 := (integrable_prod_iff' hf.aestronglyMeasurable).mp hi
  have h2 : Integrable (fun p : XX => f (t • p.1, p.2)) nu := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [h1.1] with z hz using hz.comp_smul ht.ne'
    · simp only [fun z : ℝ => hsc (fun x => ‖f (x, z)‖)]
      exact h1.2.const_mul _
  refine ⟨h2, ?_⟩
  rw [integral_prod_symm _ h2, integral_prod_symm _ hi, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => hsc (fun x => f (x, z)))

lemma strip_motion (j : Fin 3) :
    StripMotion (fun t p => (t • p.1, p.2)) (fun t => slabFactor t 1 j)
      (fun t => slabFactor t 1 j ^ 2 * (t ^ 2)⁻¹) 1 := by
  have hs : Tendsto (fun t : ℝ => slabFactor t 1 j) (𝓝 1) (𝓝 1) := by
    by_cases hj : j = 2
    · simp only [slabFactor, hj, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [slabFactor, hj, ↓reduceIte]; exact tendsto_id
  refine ⟨hs, ?_, ?_, fun t => by fun_prop, ?_⟩
  · have h : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using ((continuous_pow 2).tendsto (1 : ℝ)).inv₀ (by norm_num)
    simpa using (hs.pow 2).mul h
  · intro p
    simpa using (show Continuous (fun t : ℝ => ((t • p.1, p.2) : XX)) by fun_prop).tendsto 1
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht f hf hm
    have h := strip_int ht (hf.pow_const 2) hm.integrable_sq
    refine ⟨((memLp_two_iff_integrable_sq
      (hf.comp (by fun_prop : Measurable fun p : XX => (t • p.1, p.2))).aestronglyMeasurable).mpr
        h.1).const_mul _, ?_⟩
    simp_rw [mul_pow, integral_const_mul]
    rw [show ∫ p : XX, f (t • p.1, p.2) ^ 2 = (t ^ 2)⁻¹ * ∫ p : XX, f p ^ 2 from h.2, mul_assoc]

lemma slab_dilate_small {T : ElasticTensor3D} {H : ℝ} (hH : 0 < H) {u : R2 → ℝ}
    (F : BondedSlabField T 1 u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 (1 : ℝ), U_slab_3D T H (fun x => dilate t u x - u x) < η := by
  have hq0 : qf T H 0 = 0 := by simp [qf]
  have hq := (continuous_qf T H).tendsto 0
  rw [hq0] at hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hq.eventually (gt_mem_nhds hη))
  have hsum : Tendsto (fun t : ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ p, (slabFactor t 1 j * DD F i j (t • p.1, p.2) - DD F i j p) ^ 2 ∂nu) (𝓝 1) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun j _ =>
        (strip_motion j).strong (DD_meas F i j) (DD_memLp F i j)))
    simp only [Finset.sum_const_zero] at h
    exact h
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1),
    hsum.eventually (gt_mem_nhds (sq_pos_of_pos hδ))] with t ht hlt
  let Ft : BondedSlabField T 1 (dilate t u) :=
    F.rescale zero_lt_one ht zero_lt_one (one_mul 1) (fun _ => rfl)
  let Dt : BondedSlabField T 1 (fun x => dilate t u x - u x) := lin Ft F (-1) (fun x => by ring)
  have hn : ‖gam Dt‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ p, (slabFactor t 1 j * DD F i j (t • p.1, p.2) - DD F i j p) ^ 2 ∂nu := by
    have hi : ∀ i j, Integrable (fun p : XX => Dt.G p.1 p.2 i j ^ 2) mu1 := fun i j =>
      prod_integrable Dt.meas_G Dt.moments (P := fun M => M i j ^ 2) (by fun_prop)
        (fun c M => by ring)
    rw [gam_norm_sq]
    simp only [sqN]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← nu_strip, ← integral_indicator strip_meas]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases h : p.2 ∈ Ioo (0 : ℝ) 1
    · simp only [indicator, mem_prod, mem_univ, h, and_self, ↓reduceIte, DD, ext0, Dt, Ft, lin,
        BondedSlabField.rescale, one_mul]
      ring
    · simp [indicator, h, DD, ext0]
  have hsmall : ‖gam Dt‖ < δ := by
    rw [← hn] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hlt
  have hle : U_slab_3D T H (fun x => dilate t u x - u x) ≤ qf T H (gam Dt) := by
    refine csInf_le (U_slab_3D_bddBelow T H _) ?_
    rw [energy_set T hH]
    exact ⟨Dt, rfl⟩
  exact hle.trans_lt (hball (by simpa [dist_eq_norm] using hsmall))

/-! ## 10. The printed slab law, from a genuine local minimizer -/

/-- Local minimum among admissible traces in a ball of the slab energy itself.
Same shape as the library's `Cohesive.EnergyMinimum`. -/
def SlabMinimum (T : ElasticTensor3D) (H d : ℝ) (A : Set ℝ) (φ : ℝ → ℝ) (u h : R2 → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ v : R2 → ℝ, Nonempty (BondedSlabField T H v) →
    (∀ᵐ x ∂volume, v x + h x - d ∈ A) → Integrable (fun x => φ (v x + h x - d)) volume →
    U_slab_3D T H (fun x => v x - u x) < η →
    U_slab_3D T H u + Phi_cohesive φ u h d ≤ U_slab_3D T H v + Phi_cohesive φ v h d

theorem slab_virial (T : ElasticTensor3D) {H d ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (he : ε < 1 / 2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hadm : Nonempty (BondedSlabField T H u)) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume) (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1 : ℝ) ε, u y + h (t⁻¹ • y) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (t⁻¹ • y) - d) * fderiv ℝ h (t⁻¹ • y) y‖ ≤ B y)
    (hs : SlabMinimum T H d A φ u h) :
    let p := fun x => -deriv φ (u x + h x - d)
    ∃ dE : ℝ → ℝ,
      (∀ K : ℝ, 0 < K → HasDerivAt (fun s => U_slab_3D T s u) (dE K) K ∧
        ContinuousAt dE K ∧ dE K ≤ 0) ∧
      Integrable (fun x => p x * fderiv ℝ h x x) volume ∧
      U_slab_3D T H u - ∫ x, p x * fderiv ℝ h x x = 2 * U_adh φ u h d + H * dE H ∧
      U_slab_3D T H u - ∫ x, p x * fderiv ℝ h x x ≤ 2 * U_adh φ u h d := by
  intro p
  obtain ⟨F⟩ := hadm
  let F₁ := F.toUnit hH
  obtain ⟨dE, hdE⟩ := slab_C1 T ⟨F₁⟩
  have hu : Measurable u := by
    have h1 := (F.meas_w 2).comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
    rw [← show (fun x : R2 => F.w x 0 2) = u from funext F.top_trace]; exact h1
  let Φ := fun t : ℝ => fun y : R2 => φ (u y + h (t⁻¹ • y) - d)
  let G := fun t : ℝ => fun y : R2 =>
    deriv φ (u y + h (t⁻¹ • y) - d) * (-(t⁻¹ ^ 2 * fderiv ℝ h (t⁻¹ • y) y))
  have hcd := hh.continuous_fderiv one_ne_zero
  have hgap : Measurable (fun x => u x + h x - d) :=
    (hu.add hh.continuous.measurable).sub measurable_const
  have hF (t : ℝ) : Measurable (Φ t) := hm.comp
    ((hu.add (hh.continuous.measurable.comp (by fun_prop))).sub measurable_const)
  have hG : AEStronglyMeasurable
      (fun x => deriv φ (u x + h x - d) * (-(fderiv ℝ h x x))) volume :=
    (((measurable_deriv φ).comp hgap).mul
      (hcd.clm_apply continuous_id).measurable.neg).aestronglyMeasurable
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s => Φ s y) (G t y) t := by
    filter_upwards [hwall] with y hy t ht
    exact Cohesive.radial_chain ((by norm_num : (0 : ℝ) < 1 / 2).trans
      (Cohesive.pos_near_one he ht)) hh y (hp _ (hy t ht))
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1 : ℝ) ε, ‖G t y‖ ≤ 4 * B y := by
    filter_upwards [hdom] with y hy t ht
    have ht' := Cohesive.pos_near_one he ht
    have hpos : 0 < t := by linarith
    have ht2 : t⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hpos]; linarith
    have ht4 : t⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_pos.mpr hpos]
    unfold G
    rw [norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_left_comm, ← norm_mul]
    exact mul_le_mul ht4 (hy t ht) (norm_nonneg _) (by norm_num)
  have hmb := hb.const_mul 4
  have hx : ∀ᶠ t in 𝓝 1, AEStronglyMeasurable (Φ t) volume :=
    Eventually.of_forall fun t => (hF t).aestronglyMeasurable
  have hpint : Integrable (fun x => p x * fderiv ℝ h x x) volume := by
    have htmp : Integrable (G 1) volume :=
      hmb.mono' (by simpa [G] using hG) (hbound.mono fun _ h => h 1 (Metric.mem_ball_self hε))
    simpa [p, G, neg_mul] using htmp
  have hall := Cohesive.near_integrable hε (by simpa [Φ] using hi : Integrable (Φ 1) volume)
    hmb hF hdiff hbound
  have hone : dilate 1 u = u := by ext x; simp [dilate]
  have hmin : IsLocalMin
      (fun t : ℝ => U_slab_3D T H (dilate t u) + Phi_cohesive φ (dilate t u) h d) 1 := by
    obtain ⟨η, hη, hloc⟩ := hs
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hε, slab_dilate_small hH F₁ hη] with t ht hnear
    have htp : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans (Cohesive.pos_near_one he ht)
    simp only [hone]
    refine hloc _ ⟨F.rescale hH htp zero_lt_one (one_mul H) (fun _ => rfl)⟩ ?_ ?_ hnear
    · filter_upwards [(Measure.quasiMeasurePreserving_smul volume htp.ne').ae hwall] with x hx
      simpa [dilate, inv_smul_smul₀ htp.ne'] using hx t ht
    · simpa [dilate, Φ, inv_smul_smul₀ htp.ne'] using (hall t ht).comp_smul htp.ne'
  have hPhi0 := hasDerivAt_Phi_dilate_integral hε hx hi hG hmb hbound hdiff
  have hPhi : HasDerivAt (fun t : ℝ => Phi_cohesive φ (dilate t u) h d)
      ((-2) * Phi_cohesive φ u h d + ∫ x, p x * fderiv ℝ h x x) 1 := by
    have hfac : HasDerivAt (fun t : ℝ => t⁻¹ ^ 2) (-2 : ℝ) 1 := by
      convert (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow 2 using 1; norm_num
    have hprod := hfac.mul hPhi0
    rw [show ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d by
      unfold Phi_cohesive; simp] at hprod
    have hpe : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y)) =
        ∫ x, p x * fderiv ℝ h x x :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only [p]; ring)
    rw [hpe] at hprod
    have hprod' : HasDerivAt (fun t : ℝ => t⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (t⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d + ∫ x, p x * fderiv ℝ h x x) 1 := by
      convert hprod using 1; ring
    refine hprod'.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
    exact Phi_cohesive_dilate φ u h d ht
  have hU : HasDerivAt (fun t : ℝ => U_slab_3D T H (dilate t u))
      (-U_slab_3D T H u + H * dE H) 1 := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hlin : HasDerivAt (fun t : ℝ => t * H) H 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const H
    have hcomp : HasDerivAt (fun t : ℝ => U_slab_3D T (t * H) u) (dE H * H) 1 :=
      HasDerivAt.comp (h₂ := fun s => U_slab_3D T s u) 1
        (by simpa only [one_mul] using (hdE H hH).1) hlin
    have hprod : HasDerivAt (fun t : ℝ => t⁻¹ * U_slab_3D T (t * H) u)
        (-U_slab_3D T H u + H * dE H) 1 := by
      convert hinv.mul hcomp using 1; simp only [one_mul, inv_one]; ring
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
    exact (U_slab_3D_scale_and_antitone T).1 hH ht ⟨F₁.fromUnit (mul_pos ht hH)⟩
  have h0 := hmin.hasDerivAt_eq_zero (hU.add hPhi)
  have heq : U_slab_3D T H u - ∫ x, p x * fderiv ℝ h x x = 2 * U_adh φ u h d + H * dE H := by
    unfold U_adh; linarith
  refine ⟨dE, hdE, hpint, heq, ?_⟩
  have := mul_nonpos_of_nonneg_of_nonpos hH.le (hdE H hH).2.2
  linarith

end AdhesionContactLaw.BondedSlab
