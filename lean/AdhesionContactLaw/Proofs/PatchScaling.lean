-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Paper.PatchDecomposition
public import AdhesionContactLaw.Proofs.QuasiMotion

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

namespace AdhesionContactLaw

theorem field_rescale {E : ℝ} (hE : 0 < E) {f : R2 → ℝ} (hf : FiniteField f) (c : ℝ) :
    FiniteField (fun x => c*f x) ∧ U_el E (fun x => c*f x) = c^2*U_el E f := by
  have he : (fun x => c*f x) = (fun x => f x + (c-1)*f x) := by funext x; ring
  rw [he,hf.expand hE hf,Galin.B_self hE hf]
  exact ⟨hf.shift hf _,by ring⟩

theorem scaled_least {E α t d U : ℝ} (hE : 0 < E) (ht : 0 < t)
    {h : R2 → ℝ} (hom : ∀ s : ℝ, 0 < s → ∀ x, h (s • x) = s^α*h x)
    {Ω : Set R2} (ho : IsOpen Ω)
    (hm : IsLeast (traceValues E Ω h (t^(-α)*d)) U) :
    IsLeast (traceValues E (t • Ω) h d) (t^(1+2*α)*U) := by
  have hr := Real.rpow_pos_of_pos ht α
  have hsc : t^(1+2*α) = t*(t^α)^2 := by
    rw [Real.rpow_add ht,Real.rpow_one,mul_comm (2:ℝ),Real.rpow_mul ht.le,Real.rpow_two]
  have hto : IsOpen (t • Ω) := (Homeomorph.smulOfNeZero t ht.ne').isOpenMap Ω ho
  rw [hsc]
  constructor
  · obtain ⟨v,hv,htv,hU⟩ := hm.1
    have hv' : FiniteField (dilate t⁻¹ v) := (dilation_motion (inv_pos.mpr ht)).finite hv
    obtain ⟨hf,he⟩ := field_rescale hE hv' (t^α)
    refine ⟨_,hf,?_,?_⟩
    · apply (ae_restrict_iff' hto.measurableSet).mpr
      filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr ht).ne').ae
        ((ae_restrict_iff' ho.measurableSet).mp htv)] with x hx hmem
      obtain ⟨y,hy,rfl⟩ := hmem
      simp only [dilate,inv_smul_smul₀ ht.ne'] at hx ⊢
      rw [hx hy,hom t ht y,Real.rpow_neg ht.le]
      field_simp
    · rw [he,U_el_dilate _ _ (inv_pos.mpr ht),inv_inv,hU]
      ring
  · rintro _ ⟨v,hv,htv,rfl⟩
    have hv' : FiniteField (dilate t v) := (dilation_motion ht).finite hv
    obtain ⟨hf,he⟩ := field_rescale hE hv' (t^(-α))
    have ht' : ∀ᵐ x ∂volume.restrict Ω, t^(-α)*dilate t v x = t^(-α)*d-h x := by
      apply (ae_restrict_iff' ho.measurableSet).mpr
      filter_upwards [(Measure.quasiMeasurePreserving_smul volume ht.ne').ae
        ((ae_restrict_iff' hto.measurableSet).mp htv)] with x hx hmem
      rw [dilate,hx (show t • x ∈ t • Ω from ⟨x,hmem,rfl⟩),hom t ht x,Real.rpow_neg ht.le]
      field_simp
    have hle := hm.2 ⟨_,hf,ht',he⟩
    rw [Real.rpow_neg ht.le,U_el_dilate _ _ ht] at hle
    field_simp at hle ⊢
    linarith

theorem dilation_derivative {E α K U d₀ : ℝ} (hE : 0 < E) (_hK : 0 < K)
    {h : R2 → ℝ} (hom : ∀ s : ℝ, 0 < s → ∀ x, h (s • x) = s^α*h x)
    {Ω : Set R2} (ho : IsOpen Ω)
    (hm : ∀ d, IsLeast (traceValues E Ω h d) (U+K/2*(d-d₀)^2))
    (w d : ℝ) :
    let F := K*(d₀-d)
    HasDerivAt (fun t : ℝ => patchPotential E w (t • Ω) h d)
      ((1+2*α)*U + α*F*d₀ + F^2/(2*K) - 2*w*volume.real Ω) 1 := by
  intro F
  have h1 := Real.hasDerivAt_rpow_const (x := 1) (p := 1+2*α) (Or.inl one_ne_zero)
  have h2 := Real.hasDerivAt_rpow_const (x := 1) (p := -α) (Or.inl one_ne_zero)
  have hinner := ((((h2.mul_const d).sub_const d₀).pow 2).const_mul (K/2)).const_add U
  have hd := (h1.mul hinner).sub (((hasDerivAt_pow 2 (1:ℝ)).mul_const (volume.real Ω)).const_mul w)
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => t^(1+2*α) *
    (U+K/2*(t^(-α)*d-d₀)^2)-w*(t^2*volume.real Ω)) ?_ ?_
  · convert hd using 1
    simp only [Pi.pow_apply,Real.one_rpow]
    unfold F
    field_simp
    ring
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
    rw [patchPotential,(scaled_least (d := d) hE ht hom ho (hm _)).csInf_eq,
      measureReal_def,Measure.addHaar_smul_of_nonneg volume ht.le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),show Module.finrank ℝ R2 = 2 by simp [R2]]
    rfl

end AdhesionContactLaw
