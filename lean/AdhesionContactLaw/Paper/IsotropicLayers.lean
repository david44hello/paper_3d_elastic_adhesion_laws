-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.Anisotropic
public import AdhesionContactLaw.Proofs.HydrostaticOffset
public import AdhesionContactLaw.Proofs.StrongMotion
@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw.Paper

/-! # Strong dilation continuity for isotropic layers

The additional norm is L² for m = 0 and homogeneous H⁻¹ for m = 1.
We split the Fourier coordinates into their real and imaginary parts
and use the strong pullback theorem on the plane. -/

private theorem spectral_motion (m : ℕ) :
    SquareMotion (X := R2) (fun t x => t⁻¹ • x) (fun t => (t ^ 2)⁻¹ * (t⁻¹)^m)
      (fun t => ((t ^ 2)⁻¹ * (t⁻¹)^m)^2 * t^2) 1 := by
  refine ⟨?_,?_,?_,fun t => by fun_prop,?_⟩
  · simpa using (show ContinuousAt (fun t : ℝ => (t ^ 2)⁻¹ * (t⁻¹)^m) 1 by fun_prop (disch := norm_num)).tendsto
  · simpa using (show ContinuousAt (fun t : ℝ => ((t ^ 2)⁻¹ * (t⁻¹)^m)^2 * t^2) 1 by fun_prop (disch := norm_num)).tendsto
  · intro x
    simpa using (show ContinuousAt (fun t : ℝ => t⁻¹ • x) 1 by fun_prop (disch := norm_num)).tendsto
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
  intro f hf hm
  have hcomp : MemLp (fun x => f (t⁻¹ • x)) 2 volume :=
    (memLp_two_iff_integrable_sq
      (hf.comp (by fun_prop : Measurable (fun x => t⁻¹ • x))).aestronglyMeasurable).mpr
      (hm.integrable_sq.comp_smul (inv_pos.mpr ht).ne')
  refine ⟨hcomp.const_mul _,?_⟩
  simp_rw [mul_pow, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => f x^2) t⁻¹
    (hR := (inv_pos.mpr ht).le), smul_eq_mul, finrank_euclideanSpace_fin]
  norm_num
  <;> ring

noncomputable def lowMode (m : ℕ) (F : R2 → ℂ) (q : R2) : ℂ :=
  (((‖q‖⁻¹ ^ m : ℝ) : ℂ)) * F q

noncomputable def lowDistanceSq (m : ℕ) (G F : R2 → ℂ) : ℝ :=
  ∫ q : R2, ‖lowMode m G q - lowMode m F q‖ ^ 2

private lemma lowMode_dilate (m : ℕ) (F : R2 → ℂ) {t : ℝ} (ht : 0 < t) (q : R2) :
    lowMode m (fourierDilate t F) q =
      ((((t ^ 2)⁻¹ * (t⁻¹)^m : ℝ) : ℂ)) * lowMode m F (t⁻¹ • q) := by
  unfold lowMode fourierDilate
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, mul_inv, inv_inv, mul_pow]
  push_cast
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [inv_pow, inv_pow]
  field_simp [ht']

theorem lowMode_strong {m : ℕ} {F : R2 → ℂ} (hf : Measurable F)
    (hi : Integrable (fun q => (‖q‖⁻¹ ^ m) ^ 2 * ‖F q‖ ^ 2) volume) :
    (∀ᶠ t in 𝓝 (1 : ℝ),
      Integrable (fun q => (‖q‖⁻¹ ^ m) ^ 2 * ‖fourierDilate t F q‖ ^ 2) volume) ∧
    Tendsto (fun t => lowDistanceSq m (fourierDilate t F) F) (𝓝 1) (𝓝 0) := by
  let R := fun q => (lowMode m F q).re
  let I := fun q => (lowMode m F q).im
  have he : ∀ (G : R2 → ℂ) q, (‖q‖⁻¹ ^ m) ^ 2 * ‖G q‖ ^ 2 = ‖lowMode m G q‖ ^ 2 := by
    intro G q
    rw [lowMode, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf' : Measurable (lowMode m F) := by unfold lowMode; fun_prop
  have hr : Measurable R := Complex.continuous_re.measurable.comp hf'
  have hh : Measurable I := Complex.continuous_im.measurable.comp hf'
  have hs : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hr' : MemLp R 2 volume := by
    refine (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr
      (hi.mono' (hr.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), he, hs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hh' : MemLp I 2 volume := by
    refine (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr
      (hi.mono' (hh.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), he, hs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have M := spectral_motion m
  constructor
  · filter_upwards [M.pull, eventually_gt_nhds zero_lt_one] with t ht ht'
    have htR := (ht _ hr hr').1.integrable_sq
    have htI := (ht _ hh hh').1.integrable_sq
    refine (htR.add htI).congr (Eventually.of_forall fun q => ?_)
    dsimp only [Pi.add_apply]
    rw [he, lowMode_dilate _ _ ht', hs]
    simp only [R, I, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  · have ht := (M.strong hr hr').add (M.strong hh hh')
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [M.pull, eventually_gt_nhds zero_lt_one] with t ht ht'
    have htR := ((ht _ hr hr').1.sub hr').integrable_sq
    have htI := ((ht _ hh hh').1.sub hh').integrable_sq
    unfold lowDistanceSq
    convert (integral_add htR htI).symm using 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [Pi.sub_apply]
    rw [hs, lowMode_dilate _ _ ht']
    simp only [R, I, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
/-- m = 0 for L² and m = 1 for the incompressible bonded low modes. -/
def LayerSymbol (Φ : ℝ → ℝ) (m : ℕ) : Prop :=
  (Φ = Phi_fric ∧ m = 0) ∨ (∃ κ > 1, Φ = Phi_bond κ ∧ m = 0) ∨ (Φ = Phi_bond 1 ∧ m = 1)

theorem layer_low_iff (FS : FourierScaling2D) {H : ℝ} (hH : 0 < H) {Φ : ℝ → ℝ} {m : ℕ}
    (hΦ : LayerSymbol Φ m) (u : R2 → ℝ) :
    FiniteLayerField FS Φ H u ↔ FiniteField u ∧
      AEStronglyMeasurable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume ∧
      Integrable (fun q => (‖q‖⁻¹ ^ m) ^ 2 * ‖FS.F u q‖ ^ 2) volume := by
  have hff : FiniteField u → Integrable (fun q : R2 => ‖q‖ * ‖FS.F u q‖ ^ 2) volume := by
    intro hu
    have hmul := (FS.plancherel_int u hu).const_mul ((2 * Real.pi) ^ 2)
    convert hmul using 1; ext q; field_simp [Real.pi_ne_zero]
  rcases hΦ with ⟨rfl,rfl⟩ | ⟨κ,hκ,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [finiteLayerField_fric_iff FS hH]
    simp only [pow_zero, one_pow, one_mul]
    exact ⟨fun ⟨h,m,_,i⟩ => ⟨h,m,i⟩, fun ⟨h,m,i⟩ => ⟨h,m,hff h,i⟩⟩
  · rw [finiteLayerField_bond_compressible_iff FS hκ hH]
    simp only [pow_zero, one_pow, one_mul]
    exact ⟨fun ⟨h,m,_,i⟩ => ⟨h,m,i⟩, fun ⟨h,m,i⟩ => ⟨h,m,hff h,i⟩⟩
  · rw [finiteLayerField_bond_incompressible_iff FS hH]
    simp only [pow_one]
    exact ⟨fun ⟨h,m,_,i⟩ => ⟨h,m,i⟩, fun ⟨h,m,i⟩ => ⟨h,m,hff h,i⟩⟩

/-- Squared distance in the intersection topology. -/
noncomputable def layerDistSq (FS : FourierScaling2D) (m : ℕ) (v u : R2 → ℝ) : ℝ :=
  U_el 1 (fun x => v x - u x) + lowDistanceSq m (FS.F v) (FS.F u)

theorem layer_dilation_strong (FS : FourierScaling2D) {H : ℝ} (hH : 0 < H) {Φ : ℝ → ℝ} {m : ℕ}
    (hΦ : LayerSymbol Φ m) {u : R2 → ℝ} (hu : FiniteLayerField FS Φ H u) (hf : Measurable (FS.F u)) :
    (∀ᶠ t in 𝓝 (1 : ℝ), FiniteLayerField FS Φ H (dilate t u)) ∧
    Tendsto (fun t => layerDistSq FS m (dilate t u) u) (𝓝 1) (𝓝 0) := by
  obtain ⟨hfield,_,hi⟩ := (layer_low_iff FS hH hΦ u).mp hu
  obtain ⟨ht,hlim⟩ := lowMode_strong hf hi
  constructor
  · filter_upwards [ht, eventually_gt_nhds zero_lt_one] with t ht' hp
    apply (layer_low_iff FS hH hΦ _).mpr
    rw [FS.dilate_eq _ _ hp]
    refine ⟨(dilation_motion hp).finite hfield, ?_, ht'⟩
    exact (show Measurable (fun q => ‖fourierDilate t (FS.F u) q‖ ^ 2) by
      unfold fourierDilate; fun_prop).aestronglyMeasurable
  · have hs := (strong_energy_dilate hfield 1).add hlim
    rw [zero_add] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_nhds zero_lt_one] with t hp
    unfold layerDistSq
    rw [FS.dilate_eq _ _ hp]

/-- Local minimality in the full intersection space of the layer. -/
def IsotropicLayerMinimum (FS : FourierScaling2D) (Φ : ℝ → ℝ) (m : ℕ)
    (E H d : ℝ) (A : Set ℝ) (φ : ℝ → ℝ) (u h : R2 → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ v, FiniteLayerField FS Φ H v →
    (∀ᵐ x ∂volume, v x + h x - d ∈ A) →
    Integrable (fun x => φ (v x + h x - d)) volume →
    layerDistSq FS m v u < η →
    U_el_layer E Φ H (FS.F u) + Phi_cohesive φ u h d ≤
      U_el_layer E Φ H (FS.F v) + Phi_cohesive φ v h d

open Cohesive in
/-- Theorem 6(b) for both isotropic boundary conditions, with the local
minimum taken over all admissible traces. In the incompressible case
the following lemma relates pressure work to mean-zero stationarity. -/
theorem thm_6b_isotropic_at_minimum (FS : FourierScaling2D) {Φ : ℝ → ℝ} {m : ℕ}
    (hΦ : LayerSymbol Φ m) {E H d ε : ℝ} (hE : 0 < E) (hH : 0 < H)
    (hε : 0 < ε) (he : ε < 1/2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hv : FiniteLayerField FS Φ H u) (hf : Measurable (FS.F u)) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, u y + h (t⁻¹ • y) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      ‖deriv φ (u y + h (t⁻¹ • y) - d) * fderiv ℝ h (t⁻¹ • y) y‖ ≤ B y)
    (hs : IsotropicLayerMinimum FS Φ m E H d A φ u h) :
    let p := fun x => -deriv φ (u x + h x - d)
    let dU := fun K => (E / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * K) * ‖FS.F u q‖ ^ 2
    HasDerivAt (fun K => U_el_layer E Φ K (FS.F u)) (dU H) H ∧
    ContinuousAt dU H ∧ dU H ≤ 0 ∧
    U_el_layer E Φ H (FS.F u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU H ∧
    U_el_layer E Φ H (FS.F u) - ∫ x : R2, p x * fderiv ℝ h x x ≤ 2 * U_adh φ u h d := by
  intro p dU
  have hu := hv.1
  let F := fun t : ℝ => fun y : R2 => φ (u y + h (t⁻¹ • y) - d)
  let G := fun t : ℝ => fun y : R2 =>
    deriv φ (u y + h (t⁻¹ • y) - d) * (-(t⁻¹^2*fderiv ℝ h (t⁻¹ • y) y))
  have hcd := hh.continuous_fderiv one_ne_zero
  have hgap : Measurable (fun x => u x+h x-d) :=
    (hu.1.add hh.continuous.measurable).sub measurable_const
  have hF (t : ℝ) : Measurable (F t) := hm.comp
    ((hu.1.add (hh.continuous.measurable.comp (by fun_prop))).sub measurable_const)
  have hG : AEStronglyMeasurable (fun x => deriv φ (u x+h x-d) * (-(fderiv ℝ h x x))) volume :=
    (((measurable_deriv φ).comp hgap).mul
      (hcd.clm_apply continuous_id).measurable.neg).aestronglyMeasurable
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      HasDerivAt (fun s => F s y) (G t y) t := by
    filter_upwards [hwall] with y hy t ht
    exact radial_chain ((by norm_num : (0:ℝ) < 1/2).trans (pos_near_one he ht)) hh y (hp _ (hy t ht))
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, ‖G t y‖ ≤ 4*B y := by
    filter_upwards [hdom] with y hy t ht
    have ht' := pos_near_one he ht
    have hpos : 0 < t := by linarith
    have ht2 : t⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hpos]; linarith
    have ht4 : t⁻¹^2 ≤ 4 := by nlinarith [inv_pos.mpr hpos]
    unfold G
    rw [norm_mul,norm_neg,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_left_comm,
      ← norm_mul]
    exact mul_le_mul ht4 (hy t ht) (norm_nonneg _) (by norm_num)
  have hmb := hb.const_mul 4
  have hx : ∀ᶠ t in 𝓝 1, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t => (hF t).aestronglyMeasurable
  obtain ⟨η,hη,hmin⟩ := hs
  obtain ⟨hadm,hstrong⟩ := layer_dilation_strong FS hH hΦ hv hf
  have hall := near_integrable hε (by simpa [F] using hi : Integrable (F 1) volume)
    hmb hF hdiff hbound
  have hloc : IsLocalMin (fun t : ℝ =>
      U_el_layer E Φ H (FS.F (dilate t u)) + Phi_cohesive φ (dilate t u) h d) 1 := by
    filter_upwards [Metric.ball_mem_nhds (1:ℝ) hε, hadm,
      hstrong.eventually (gt_mem_nhds hη)] with t ht ht' hnear
    have hpt : 0 < t := (by norm_num : (0:ℝ) < 1/2).trans (pos_near_one he ht)
    have hone : dilate 1 u = u := by ext x; simp [dilate]
    rw [hone]
    refine hmin _ ht' ?_ ?_ hnear
    · filter_upwards [(Measure.quasiMeasurePreserving_smul volume hpt.ne').ae hwall] with x hw
      simpa [dilate,inv_smul_smul₀ hpt.ne'] using hw t ht
    · simpa [F, dilate,inv_smul_smul₀ hpt.ne'] using (hall t ht).comp_smul hpt.ne'
  rcases hΦ with ⟨rfl,rfl⟩ | ⟨κ,hκ,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact thm_6b_plancherel_frictionless_layer_virial FS hE.le hH hε hv (p := p)
      (fun _ => rfl) hx hi hG hmb hbound hdiff hloc
  · exact thm_6b_plancherel_bonded_layer_virial FS hE.le hκ.le hH hε hv (p := p)
      (fun _ => rfl) hx hi hG hmb hbound hdiff hloc
  · exact thm_6b_plancherel_bonded_layer_virial FS hE.le le_rfl hH hε hv (p := p)
      (fun _ => rfl) hx hi hG hmb hbound hdiff hloc

/-- Mean-zero variations suffice to identify the pressure work used in
the preceding theorem. No integrability of the trace itself is required. -/
theorem pressure_work_of_mean_zero {p g : R2 → ℝ}
    (hl : LocallyIntegrable (fun x => p x + g x) volume)
    (h : ∀ η : R2 → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
      (∫ x, η x) = 0 → (∫ x, η x * (p x + g x)) = 0)
    (hp : Tendsto p (cocompact R2) (𝓝 0)) (hg : Tendsto g (cocompact R2) (𝓝 0))
    (w : R2 → ℝ) : (∫ x, p x * w x) = ∫ x, -g x * w x :=
  integral_congr_ae ((hydrostatic_offset_of_stationarity hl h hp hg).mono
    fun x hx => congrArg (fun r => r * w x) hx)

end AdhesionContactLaw.Paper
