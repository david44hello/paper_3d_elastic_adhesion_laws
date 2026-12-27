-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.TraceEnergy
public import AdhesionContactLaw.Proofs.GalinFlat

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

open HdotHalf

theorem FiniteField.shift {f v : R2 → ℝ} (hf : FiniteField f) (hv : FiniteField v) (t : ℝ) :
    FiniteField (fun x => f x + t * v x) := by
  obtain ⟨F,hF⟩ := exists_HdotHalf_of_func hf.1 hf.2.1 hf.2.2
  obtain ⟨V,hV⟩ := exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
  have hm := hf.1.add (measurable_const.mul hv.1 : Measurable (fun x => t * v x))
  refine ⟨hm,hf.2.1.add (hv.2.1.const_mul t),?_⟩
  apply gagliardoEnergyENN_lt_top_of_ae_toLp4 (u := F + t • V) hm
  rw [toLp4_add,toLp4_smul]
  filter_upwards [hF,hV,Lp.coeFn_add (toLp4 F) (t • toLp4 V), Lp.coeFn_smul t (toLp4 V)]
    with x h₁ h₂ h₃ h₄
  simp only [h₃, Pi.add_apply,Pi.mul_apply,h₄,Pi.smul_apply,smul_eq_mul,h₁,h₂]

theorem FiniteField.expand {E : ℝ} (hE : 0 < E) {f v : R2 → ℝ}
    (hf : FiniteField f) (hv : FiniteField v) (t : ℝ) :
    U_el E (fun x => f x + t * v x) =
      U_el E f + t * B_el E f v + t ^ 2 * U_el E v := by
  obtain ⟨F,hF⟩ := exists_HdotHalf_of_func hf.1 hf.2.1 hf.2.2
  obtain ⟨V,hV⟩ := exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
  exact U_el_add_smul hE hf.1 hv.1 (gagliardo_integrable_of_ae_toLp4 hf.1 hF.symm)
    (gagliardo_integrable_of_ae_toLp4 hv.1 hV.symm) t

theorem pairing_comm (E : ℝ) (u v : R2 → ℝ) : B_el E u v = B_el E v u := by
  unfold B_el
  simp_rw [mul_comm (u _ - u _) (v _ - v _)]

/-- Shift an arbitrary competitor back to the zero-load trace.
Its cross term vanishes because unit loading sees only the trace.
This gives the minimum at every offset, including negative ones. -/
theorem trace_minimum {E d₀ : ℝ} (hE : 0 < E) {h u v : R2 → ℝ} {Ω : Set R2}
    (hu : FiniteField u) (hv : FiniteField v)
    (htu : ∀ᵐ x ∂volume.restrict Ω, u x = d₀-h x)
    (htv : ∀ᵐ x ∂volume.restrict Ω, v x = 1)
    (hmin : U_elENN E u = unrestrictedEnergy E Ω h)
    (horth : B_el E u v = 0)
    (hmono : ∀ f g : R2 → ℝ, FiniteField f → FiniteField g → f ≤ᵐ[volume.restrict Ω] g →
        B_el E v f ≤ B_el E v g)
    (d : ℝ) :
    IsLeast (traceValues E Ω h d) (U_el E u + B_el E v v / 2 * (d-d₀)^2) := by
  let t := d-d₀
  rw [Galin.B_self hE hv]
  constructor
  · refine ⟨_,hu.shift hv t,?_,?_⟩
    · filter_upwards [htu,htv] with x hx hy
      rw [hx,hy]
      unfold t
      ring
    · rw [hu.expand hE hv t,horth]
      unfold t
      ring
  · rintro _ ⟨f,hf,htf,rfl⟩
    let z := fun x => f x + (-t)*v x
    have hz : FiniteField z := hf.shift hv (-t)
    have htz : ∀ᵐ x ∂volume.restrict Ω, z x = d₀-h x := by
      filter_upwards [htf,htv] with x hx hy
      unfold z t
      rw [hx,hy]
      ring
    have hzu : z =ᵐ[volume.restrict Ω] u := EventuallyEq.trans htz (EventuallyEq.symm htu)
    have hzv : B_el E z v = 0 := by
      rw [pairing_comm,← horth,pairing_comm E u v]
      exact le_antisymm (hmono z u hz hu hzu.le) (hmono u z hu hz hzu.symm.le)
    have hle : U_el E u ≤ U_el E z := by
      apply ENNReal.toReal_mono (Galin.finite_elastic hz E)
      change U_elENN E u ≤ U_elENN E z
      rw [hmin,unrestrictedEnergy]
      exact iInf_le_of_le d₀ (iInf_le_of_le z (iInf_le_of_le hz (iInf_le _ htz)))
    have he : U_el E f = U_el E z + t^2 * U_el E v := by
      have heq : (fun x => z x + t * v x) = f := by funext x; unfold z; ring
      simpa only [heq,hzv,mul_zero,add_zero] using hz.expand hE hv t
    rw [he]
    unfold t
    linarith

end AdhesionContactLaw
