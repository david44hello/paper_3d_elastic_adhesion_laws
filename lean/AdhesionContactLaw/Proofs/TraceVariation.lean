-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.PatchField

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

open HdotHalf

theorem FiniteField.difference {u v : R2 → ℝ} (hu : FiniteField u) (hv : FiniteField v) :
    FiniteField (fun x => u x - v x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hu.shift hv (-1)

theorem pairing_difference {E : ℝ} (hE : 0 < E) {u f g : R2 → ℝ}
    (hu : FiniteField u) (hf : FiniteField f) (hg : FiniteField g) :
    B_el E u (fun x => f x - g x) = B_el E u f - B_el E u g := by
  obtain ⟨U,hU⟩ := exists_HdotHalf_of_func hu.1 hu.2.1 hu.2.2
  obtain ⟨F,hF⟩ := exists_HdotHalf_of_func hf.1 hf.2.1 hf.2.2
  obtain ⟨G,hG⟩ := exists_HdotHalf_of_func hg.1 hg.2.1 hg.2.2
  have hfg : (fun x => f x - g x) =ᵐ[volume] ((toLp4 (F-G)) : R2 → ℝ) := by
    rw [toLp4_sub]
    filter_upwards [hF,hG,Lp.coeFn_sub (toLp4 F) (toLp4 G)] with x h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₁,h₂]
  rw [B_el_eq_inner_of_ae_toLp4 hE hu.1 (hf.difference hg).1 hU.symm hfg,
    B_el_eq_inner_of_ae_toLp4 hE hu.1 hf.1 hU.symm hF.symm,
    B_el_eq_inner_of_ae_toLp4 hE hu.1 hg.1 hU.symm hG.symm,inner_sub_right,mul_sub]

theorem orthogonal_of_line_min {E : ℝ} (hE : 0 < E) {u z : R2 → ℝ}
    (hu : FiniteField u) (hz : FiniteField z)
    (hm : ∀ t : ℝ, U_el E u ≤ U_el E (fun x => u x + t*z x)) :
    B_el E u z = 0 := by
  have hmin : IsLocalMin (fun t : ℝ => t*B_el E u z + t^2*U_el E z) 0 := by
    refine Eventually.of_forall fun t => ?_
    have he := hm t
    rw [hu.expand hE hz t] at he
    linarith
  have hd : HasDerivAt (fun t : ℝ => t*B_el E u z + t^2*U_el E z) (B_el E u z) 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).mul_const (B_el E u z)).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const (U_el E z)) using 1
    norm_num
  exact hmin.hasDerivAt_eq_zero hd

theorem trace_orthogonal {E d : ℝ} (hE : 0 < E) {Ω : Set R2} {h u z : R2 → ℝ}
    (hu : FiniteField u) (ht : ∀ᵐ x ∂volume.restrict Ω, u x = d-h x)
    (hm : IsLeast (traceValues E Ω h d) (U_el E u))
    (hz : FiniteField z) (htz : ∀ᵐ x ∂volume.restrict Ω, z x = 0) :
    B_el E u z = 0 := by
  apply orthogonal_of_line_min hE hu hz
  intro t
  refine hm.2 ⟨_,hu.shift hz t,?_,rfl⟩
  filter_upwards [ht,htz] with x hx hz'
  rw [hx,hz',mul_zero,add_zero]

theorem trace_unique {E d : ℝ} (hE : 0 < E) {Ω : Set R2} {h u v : R2 → ℝ}
    (hu : FiniteField u) (ht : ∀ᵐ x ∂volume.restrict Ω, u x = d-h x)
    (hm : IsLeast (traceValues E Ω h d) (U_el E u))
    (hv : FiniteField v) (htv : ∀ᵐ x ∂volume.restrict Ω, v x = d-h x)
    (hle : U_el E v ≤ U_el E u) : v =ᵐ[volume] u := by
  let z := fun x => v x-u x
  have hz : FiniteField z := hv.difference hu
  have htz : ∀ᵐ x ∂volume.restrict Ω, z x = 0 := by
    filter_upwards [ht,htv] with x hx hy
    simp [z,hx,hy]
  have horth := trace_orthogonal hE hu ht hm hz htz
  have hx := hu.expand hE hz 1
  rw [show (fun x => u x + 1*z x) = v by funext x; unfold z; ring,horth] at hx
  have he : z =ᵐ[volume] 0 := by
    by_contra hne
    linarith [finiteField_positive hE hz hne]
  filter_upwards [he] with x heq
  exact sub_eq_zero.mp heq

theorem traction_independent {E d : ℝ} (hE : 0 < E) {Ω : Set R2} {h u f g : R2 → ℝ}
    (hu : FiniteField u) (ht : ∀ᵐ x ∂volume.restrict Ω, u x = d-h x)
    (hm : IsLeast (traceValues E Ω h d) (U_el E u))
    (hf : FiniteField f) (hg : FiniteField g) (he : f =ᵐ[volume.restrict Ω] g) :
    B_el E u f = B_el E u g := by
  rw [← sub_eq_zero,← pairing_difference hE hu hf hg]
  apply trace_orthogonal hE hu ht hm (hf.difference hg)
  filter_upwards [he] with x hx
  exact sub_eq_zero.mpr hx

end AdhesionContactLaw
