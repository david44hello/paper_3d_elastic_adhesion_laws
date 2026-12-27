-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.SmoothTest
public import AdhesionContactLaw.Proofs.SharpCurve

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- Distributional derivative x · ∇h = q in two dimensions. The 2φ
term comes from the divergence of the vector field x. -/
def DistributionalRadial (U : Set R2) (h q : R2 → ℝ) : Prop :=
  ∀ φ : R2 → ℝ, SmoothPlane φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x in U, q x * φ x) = -(∫ x in U, h x * (2 * φ x + fderiv ℝ φ x x))

/-- Local graph approximation for a first-order differential operator.
This input specializes Friedrichs' extension lemma (Ruppenthal, Theorem
3.1) to x · ∇ on a relatively compact smooth neighborhood. A subsequence
with summable L² errors gives a common L¹ majorant there, extended by zero.
It contains no assertion on rays or differentiation of pullbacks. -/
def FriedrichsRadial : Prop :=
  ∀ (U K : Set R2), IsOpen U → IsCompact K → K ⊆ U →
  ∀ h q : R2 → ℝ, MemLp h 2 (volume.restrict U) → MemLp q 2 (volume.restrict U) →
    DistributionalRadial U h q →
    ∃ (V : Set R2) (a : ℕ → R2 → ℝ) (G : R2 → ℝ),
      IsOpen V ∧ K ⊆ V ∧ (∀ n, ContDiff ℝ 1 (a n)) ∧ Measurable G ∧ Integrable G volume ∧
      ∀ᵐ y ∂volume, y ∈ V →
        Tendsto (fun n => a n y) atTop (𝓝 (h y)) ∧
        Tendsto (fun n => fderiv ℝ (a n) y y) atTop (𝓝 (q y)) ∧
        ∀ n, ‖fderiv ℝ (a n) y y‖ ≤ G y

namespace Radial

/-- Transfer an exceptional null set to the two-parameter family of rays. -/
theorem ae_on_rays {P : R2 → Prop} (hP : ∀ᵐ y ∂volume, P y)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ y ∂volume, ∀ᵐ t ∂volume.restrict (uIoc 1 r), P (t⁻¹ • y) := by
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hp : ∀ᵐ z ∂(volume.restrict (uIoc 1 r)).prod (volume : Measure R2),
      z.1⁻¹ • z.2 ∉ N := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : 0 < t := (lt_min zero_lt_one hr).trans ht.1
      exact (dilation_motion (inv_pos.mpr ht')).nonsingular.ae
        (show ∀ᵐ y ∂volume, y ∉ N from ae_iff.mpr (by simpa using hn))
    · exact ((measurable_fst.inv.smul measurable_snd) hm).compl
  have hh := (Measure.measurePreserving_swap
    (μ := (volume : Measure R2)) (ν := volume.restrict (uIoc 1 r))).quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with y hy
  filter_upwards [hy] with t ht
  exact of_not_not (fun h => ht (hN h))

/-- The L¹ majorant remains integrable on almost every ray. The factor
from the planar Jacobian is t² and the time derivative costs 1/t. -/
theorem ray_integrable {G : R2 → ℝ} (hm : Measurable G) (hi : Integrable G volume)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ y ∂volume, Integrable (fun t : ℝ => t⁻¹ * G (t⁻¹ • y))
      (volume.restrict (uIoc 1 r)) := by
  let F := fun z : ℝ × R2 => z.1⁻¹ * G (z.1⁻¹ • z.2)
  have hmF : Measurable F := measurable_fst.inv.mul (hm.comp (measurable_fst.inv.smul measurable_snd))
  suffices Integrable F ((volume.restrict (uIoc 1 r)).prod volume) from this.prod_left_ae
  rw [integrable_prod_iff hmF.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : 0 < t := (lt_min zero_lt_one hr).trans ht.1
    exact (hi.comp_smul (inv_pos.mpr ht').ne').const_mul t⁻¹
  · have ht : IntegrableOn (fun t : ℝ => t * (∫ y, ‖G y‖)) (uIoc 1 r) :=
      (continuous_id.mul continuous_const).integrableOn_Ioc
    apply ht.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : 0 < t := (lt_min zero_lt_one hr).trans ht.1
    simp only [F,norm_mul,Real.norm_of_nonneg (inv_pos.mpr ht').le,integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => ‖G y‖) t⁻¹
      (hR := (inv_pos.mpr ht').le), smul_eq_mul,show Module.finrank ℝ R2 = 2 by simp [R2]]
    field_simp

theorem integral_limit {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {r : ℝ}
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hg : Integrable g (volume.restrict (uIoc 1 r)))
    (hl : ∀ᵐ t ∂volume.restrict (uIoc 1 r),
      Tendsto (fun n => F n t) atTop (𝓝 (f t)) ∧ ∀ n, ‖F n t‖ ≤ g t) :
    IntervalIntegrable f volume 1 r ∧
    Tendsto (fun n => ∫ t in (1:ℝ)..r, F n t) atTop (𝓝 (∫ t in (1:ℝ)..r, f t)) := by
  constructor
  · rw [intervalIntegrable_iff]
    refine hg.mono' hf.aestronglyMeasurable ?_
    filter_upwards [hl] with t ht
    exact le_of_tendsto ht.1.norm (Eventually.of_forall ht.2)
  have h := tendsto_integral_of_dominated_convergence (F := F) (f := f) g
    (fun n => (hF n).aestronglyMeasurable) hg (fun n => hl.mono fun _ h => h.2 n)
    (hl.mono fun _ h => h.1)
  rcases le_total 1 r with hle | hle
  · simpa only [uIoc_of_le hle, intervalIntegral.integral_of_le hle] using h
  · simpa only [uIoc_of_ge hle, intervalIntegral.integral_of_ge hle] using h.neg

/-- Weak radial derivatives give the exact ray formula, with the
exceptional set of points allowed to depend on the endpoint r. -/
theorem of_distributional (D : FriedrichsRadial)
    {U Ω : Set R2} (hu : IsOpen U) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : closure Ω ⊆ U) {h q : R2 → ℝ}
    (hh : MemLp h 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U))
    (hm : Measurable q) (hw : DistributionalRadial U h q) :
    ∃ δ > 0, ∀ r : ℝ, |r-1| < δ → ∀ᵐ y ∂volume.restrict Ω,
      IntervalIntegrable (fun t : ℝ => t⁻¹ * q (t⁻¹ • y)) volume 1 r ∧
      h y - h (r⁻¹ • y) = ∫ t in (1:ℝ)..r, t⁻¹ * q (t⁻¹ • y) := by
  obtain ⟨V,a,G,hV,hsub,ha,hG,hGi,hseq⟩ := D U (closure Ω) hu hb.isCompact_closure hs h q hh hq hw
  obtain ⟨δ,hδ,hsmall,hnear⟩ := exists_dilation_nhds_subset hb hV hsub
  refine ⟨δ,hδ,fun r hr => ?_⟩
  have hr' : 0 < r := by linarith [(abs_lt.mp hr).1]
  have h0 : ∀ᵐ y : R2 ∂volume, y ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae hseq,
    ae_restrict_of_ae ((dilation_motion (inv_pos.mpr hr')).nonsingular.ae hseq),
    ae_restrict_of_ae (ae_on_rays hseq hr'),ae_restrict_of_ae (ray_integrable hG hGi hr'),
    ae_restrict_of_ae h0] with y hy h₁ h₂ h₃ h₄ hy0
  let F := fun (n : ℕ) (t : ℝ) => t⁻¹ * fderiv ℝ (a n) (t⁻¹ • y) (t⁻¹ • y)
  have hF (n : ℕ) : Measurable (F n) := by
    have hd := (ha n).continuous_fderiv (by norm_num)
    unfold F
    fun_prop
  have htarget : Measurable (fun t : ℝ => t⁻¹ * q (t⁻¹ • y)) := by fun_prop
  have hlim : ∀ᵐ t ∂volume.restrict (uIoc 1 r),
      Tendsto (fun n => F n t) atTop (𝓝 (t⁻¹ * q (t⁻¹ • y))) ∧
      ∀ n, ‖F n t‖ ≤ t⁻¹ * G (t⁻¹ • y) := by
    filter_upwards [h₃,ae_restrict_mem measurableSet_Ioc] with t h ht
    have ht' : 0 < t := (lt_min zero_lt_one hr').trans ht.1
    have hc : |t-1| < δ := by
      rw [abs_lt]
      have low : 1-δ < min 1 r := lt_min (by linarith) (by linarith [(abs_lt.mp hr).1])
      have up : max 1 r < 1+δ := max_lt (by linarith) (by linarith [(abs_lt.mp hr).2])
      constructor <;> linarith [ht.1,ht.2]
    obtain ⟨_,hd,hbnd⟩ := h (hnear t hc y hy)
    refine ⟨hd.const_mul _,fun n => ?_⟩
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr ht').le]
    exact mul_le_mul_of_nonneg_left (hbnd n) (inv_pos.mpr ht').le
  obtain ⟨hint,hl⟩ := integral_limit hF htarget h₄ hlim
  refine ⟨hint,tendsto_nhds_unique
    (((h₁ (hsub (subset_closure hy))).1.sub (h₂ (hnear r hr y hy)).1).congr' ?_) hl⟩
  filter_upwards with n
  exact (ray_ftc_of_contDiffOffZero (U := univ)
    (fun z _ _ => (ha n).differentiable (by norm_num) z)
    ((ha n).continuous_fderiv (by norm_num)).continuousOn hy0 hr' (fun _ _ => mem_univ _)).2

end Radial

/-- Test the weak equation in coordinates centered at the requested origin. -/
def ShiftedRadial (U : Set R2) (x₀ : R2) (h q : R2 → ℝ) : Prop :=
  DistributionalRadial ((fun x : R2 => x - x₀) '' U) (fun y => h (y + x₀)) (fun y => q (y + x₀))

theorem shifted_ray_identity (D : FriedrichsRadial)
    {Ω U : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (x₀ : R2) (hU : IsOpen U) (hsub : closure Ω ⊆ U) {h q : R2 → ℝ}
    (hh : MemLp h 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U))
    (hm : Measurable q) (hw : ShiftedRadial U x₀ h q) : RayACProperty Ω x₀ h q := by
  let Ω₀ : Set R2 := (fun x : R2 => x - x₀) '' Ω
  let U₀ : Set R2 := (fun x : R2 => x - x₀) '' U
  have hΩ₀ : IsOpen Ω₀ := (Homeomorph.subRight x₀).isOpenMap Ω ho
  have hU₀ : IsOpen U₀ := (Homeomorph.subRight x₀).isOpenMap U hU
  have hcl : closure Ω₀ = (fun x : R2 => x - x₀) '' closure Ω :=
    (Homeomorph.subRight x₀).image_closure Ω |>.symm
  have hb : Bornology.IsBounded Ω₀ := by
    have hc : IsCompact (closure Ω₀) := by
      rw [hcl]
      exact hbdd.isCompact_closure.image (by fun_prop)
    exact hc.isBounded.subset subset_closure
  have hs : closure Ω₀ ⊆ U₀ := by rw [hcl]; exact Set.image_mono hsub
  have hmp : MeasurePreserving (fun y : R2 => y + x₀) (volume.restrict U₀) (volume.restrict U) := by
    have he : U₀ = (fun y : R2 => y + x₀) ⁻¹' U := by
      ext y
      exact ⟨fun ⟨x,hx,hxy⟩ => by change y + x₀ ∈ U; rwa [← hxy,sub_add_cancel],
        fun hy => ⟨y+x₀,hy,add_sub_cancel_right _ _⟩⟩
    rw [he]
    exact (measurePreserving_add_right volume x₀).restrict_preimage hU.measurableSet
  exact Radial.of_distributional D hU₀ hΩ₀ hb hs (hh.comp_measurePreserving hmp)
    (hq.comp_measurePreserving hmp) (hm.comp hmp.measurable) hw

end AdhesionContactLaw
