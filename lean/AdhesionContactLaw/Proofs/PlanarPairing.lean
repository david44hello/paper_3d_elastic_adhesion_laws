-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.PlanarTrace
public import AdhesionContactLaw.Proofs.TraceMinimum
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- The Coulomb inequality is sharp at the normalized potential.
Taking the first variation identifies its weak traction on the entire
finite-energy space, including non-smooth test fields. -/
theorem planar_pairing {E K : ℝ} (hE : 0 < E) (C : CoulombDualEstimate)
    {μ : Measure R2} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hfin : planarEnergy μ < ⊤) (hI : 0 < (planarEnergy μ).toReal)
    (hK : K = Real.pi * E / (planarEnergy μ).toReal)
    {v : R2 → ℝ} (hv : FiniteField v) (ht : ∀ᵐ x ∂μ, v x = 1)
    (hvK : 2 * U_el E v = K) {f : R2 → ℝ} (hf : FiniteField f) :
    B_el E v f = K * ∫ x, f x ∂μ := by
  have bound (g : R2 → ℝ) (hg : FiniteField g) :
      Integrable g μ ∧ K * (∫ x, g x ∂μ)^2 ≤ 2 * U_el E g := by
    obtain ⟨hi,hle⟩ := C μ hac hfin g hg.1 hg.2.1 hg.2.2
    refine ⟨hi,?_⟩
    rw [hK,U_el,U_gag,U_gagENN,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.pi*E/(planarEnergy μ).toReal)).trans ?_
    field_simp
    linarith
  have hi : (∫ x, v x ∂μ) = 1 := by
    rw [integral_congr_ae (g := fun _ => (1:ℝ)) ht]
    simp
  let J := ∫ x, f x ∂μ
  let A := 2*B_el E v f - 2*K*J
  let B := 2*U_el E f - K*J^2
  have hm : IsLocalMin (fun t : ℝ => t*A + t^2*B) 0 := by
    refine Eventually.of_forall fun t => ?_
    have hh := (bound _ (hv.shift hf t)).2
    rw [integral_add (bound _ hv).1 ((bound _ hf).1.const_mul t),integral_const_mul,
      hi,hv.expand hE hf t] at hh
    dsimp only [A,B,J]
    linarith
  have hd : HasDerivAt (fun t : ℝ => t*A + t^2*B) A 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).mul_const A).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const B) using 1
    norm_num
  have he := hm.hasDerivAt_eq_zero hd
  unfold A J at he
  linarith

theorem planar_unit_norm {E : ℝ} (hE : 0 < E) {Ω : Set R2} {v : R2 → ℝ}
    (hv : ENNReal.ofReal (1/(4*Real.pi)) * gagliardoEnergyENN univ v = planarCap Ω) :
    2*U_el E v = E/2 * (planarCap Ω).toReal := by
  rw [← hv, U_el,U_gag,U_gagENN, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The unit potential minimizes the trace problem at unit displacement.
Multiplication by d gives its exact energy and the entire load curve. -/
theorem flat_displacement {E K : ℝ} (hE : 0 < E)
    {Ω : Set R2} {μ : Measure R2} [IsProbabilityMeasure μ] (hac : μ ≪ volume.restrict Ω)
    {v : R2 → ℝ} (hv : FiniteField v) (ht : ∀ᵐ x ∂volume.restrict Ω, v x = 1)
    (hw : ∀ f : R2 → ℝ, FiniteField f → B_el E v f = K * ∫ x, f x ∂μ)
    (d : ℝ) :
    FiniteField (fun x => d*v x) ∧
    (∀ᵐ x ∂volume.restrict Ω, d*v x = d) ∧
    (∀ f : R2 → ℝ, FiniteField f → B_el E (fun x => d*v x) f = d*K * ∫ x, f x ∂μ) ∧
    IsLeast (traceValues E Ω 0 d) (K/2*d^2) := by
  let u := fun x => d*v x
  have hu : FiniteField u := by
    have he : (fun x => v x + (d-1)*v x) = u := by funext x; unfold u; ring
    rw [← he]
    exact hv.shift hv _
  have htu : ∀ᵐ x ∂volume.restrict Ω, u x = d := by
    filter_upwards [ht] with x hx
    simp [u,hx]
  have hweak (f : R2 → ℝ) (hf : FiniteField f) : B_el E u f = d*K * ∫ x, f x ∂μ := by
    rw [mul_assoc,← hw f hf]
    unfold B_el u
    simp_rw [← mul_sub, mul_assoc d, mul_div_assoc d, integral_const_mul]
    ring
  have hconst (f : R2 → ℝ) (hf : FiniteField f) (htf : ∀ᵐ x ∂volume.restrict Ω, f x = d) :
      B_el E u f = d*K*d := by
    rw [hweak f hf,integral_congr_ae (g := fun _ => d) (htf.filter_mono hac.ae_le)]
    simp
  have hval : U_el E u = K/2*d^2 := by
    linarith [Galin.B_self hE hu,hconst u hu htu]
  refine ⟨hu,htu,hweak,⟨u,hu,by simpa using htu,hval⟩,?_⟩
  rintro _ ⟨f,hf,htf,rfl⟩
  rw [← hval]
  apply ENNReal.toReal_mono (Galin.finite_elastic hf E)
  apply Galin.energy_ge_of_pairing hE hu hf
  rw [hconst u hu htu,hconst f hf (by simpa using htf)]

end AdhesionContactLaw
