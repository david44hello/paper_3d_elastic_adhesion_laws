-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.PlanarPairing
public import AdhesionContactLaw.Proofs.AnnularHadamard

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

theorem openRing_meas (b a : ℝ) : MeasurableSet (openRing b a) :=
  measurable_norm measurableSet_Ioo

theorem open_subset (b a : ℝ) : openRing b a ⊆ planarRing b a :=
  fun _ hx => ⟨hx.1.le,hx.2.le⟩

theorem ae_open {μ : Measure R2} {b a : ℝ}
    (hac : μ ≪ volume) (hs : μ (planarRing b a)ᶜ = 0) : μ ≪ volume.restrict (openRing b a) := by
  have hcircle (r : ℝ) : ∀ᵐ x ∂μ, ‖x‖ ≠ r := by
    rw [ae_iff]
    refine hac (measure_mono_null ?_ (Measure.addHaar_sphere volume (0:R2) r))
    intro x hx
    simpa [Metric.mem_sphere,dist_eq_norm] using not_not.mp hx
  have hm : ∀ᵐ x ∂μ, x ∈ openRing b a := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ planarRing b a from ae_iff.mpr hs,
      hcircle b,hcircle a] with x hx hxb hxa
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxb),lt_of_le_of_ne hx.2 hxa⟩
  have h := hac.restrict (openRing b a)
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at h

theorem unit_reaction {E b a : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a)
    (D : PlanarCapacityInput b a) (C : CoulombDualEstimate)
    (T : PlanarTraceInput (planarRing b a))
    {μ : Measure R2} [hμ : IsProbabilityMeasure μ] (hs : μ (planarRing b a)ᶜ = 0)
    (he : planarEnergy μ = planarInf (planarRing b a)) :
    let v := normalizedPotential μ
    μ ≪ volume.restrict (openRing b a) ∧
    FiniteField v ∧ (∀ᵐ x ∂volume.restrict (openRing b a), v x = 1) ∧
      ∀ f : R2 → ℝ, FiniteField f → B_el E v f = K_ring E b a * ∫ x, f x ∂μ := by
  intro v
  obtain ⟨hv,ht,hn⟩ := T μ hμ hs he
  have hac := D.density μ hμ hs he
  have habs := ae_open hac hs
  have ht' : ∀ᵐ x ∂volume.restrict (openRing b a), v x = 1 :=
    ae_restrict_of_ae_restrict_of_subset (open_subset b a) ht
  have hI : 0 < (planarEnergy μ).toReal := by
    rw [he,(planar_stiffness hb D E).1, ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
    exact mul_pos Real.pi_pos (K_ringInvENN_toReal_pos hb hba)
  have hK : K_ring E b a = Real.pi*E / (planarEnergy μ).toReal := by
    rw [he,stiffness_from_plane E hb hba D]
  have hval := (planar_unit_norm hE hn).trans (planar_stiffness hb D E).2
  exact ⟨habs,hv,ht',fun _ hf => planar_pairing hE C hac
    (ENNReal.toReal_pos_iff.mp hI).2 hI hK hv (ht'.filter_mono habs.ae_le) hval hf⟩

theorem gap_scale {E K r s : ℝ} {μ : Measure R2} (θ d : ℝ)
    (ht : Tendsto (fun t => -normalQuotient μ r s θ t / (planarEnergy μ).toReal)
      (𝓝[>] 0) (𝓝 (4*K/(E*√(2*Real.pi))))) :
    Tendsto (openingQuotient (fun x => -d * normalizedPotential μ x) r s θ)
      (𝓝[>] 0) (𝓝 (4*(d*K)/(E*√(2*Real.pi)))) := by
  rw [show 4*(d*K)/(E*√(2*Real.pi)) = d*(4*K/(E*√(2*Real.pi))) by ring]
  apply (ht.const_mul d).congr'
  filter_upwards with t
  unfold openingQuotient normalizedPotential normalQuotient
  ring

/-- The equilibrium measure gives both the reaction of the unrestricted
displacement minimizer and its two opening coefficients. The partial
derivatives of stiffness recover the release rates of this same field. -/
theorem annular_field {E b a : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a)
    (D : ∀ x y : ℝ, 0 < x → x < y → PlanarCapacityInput x y)
    (C : CoulombDualEstimate) (T : PlanarTraceInput (planarRing b a))
    (H : PlanarShapeInput b a) :
    let K := K_ring E b a
    K_varENN E (openRing b a) = ENNReal.ofReal K ∧
    ∃ (μ : Measure R2) (Ko Ki : ℝ), IsProbabilityMeasure μ ∧ μ (planarRing b a)ᶜ = 0 ∧
      planarEnergy μ = planarInf (planarRing b a) ∧
      ∀ d : ℝ, let u := fun x => -d * normalizedPotential μ x
               FiniteField u ∧ (∀ᵐ x ∂volume.restrict (openRing b a), u x = -d) ∧
               IsLeast (traceValues E (openRing b a) 0 (-d)) (K/2*d^2) ∧
               (∀ f : R2 → ℝ, FiniteField f → B_el E u f = -(d*K) * ∫ x, f x ∂μ) ∧
               (∀ θ, Tendsto (openingQuotient u a 1 θ)
                 (𝓝[>] 0) (𝓝 (4*(d*Ko)/(E*√(2*Real.pi))))) ∧
               (∀ θ, Tendsto (openingQuotient u b (-1) θ)
                 (𝓝[>] 0) (𝓝 (4*(d*Ki)/(E*√(2*Real.pi))))) ∧
               (d*Ko)^2/(2*E) = d^2 * outerRate E b a ∧
               (d*Ki)^2/(2*E) = d^2 * innerRate E b a := by
  intro K
  obtain ⟨μ,Ko,Ki,hμ,hs,he,ho,hi,hao,hai⟩ := gap_intensities hE hb hba D H
  obtain ⟨habs,hv,ht,hw⟩ := unit_reaction hE hb hba (D b a hb hba) C T hs he
  refine ⟨obstacle_identity hE hb hba (D b a hb hba) C (openRing_meas b a) (Subset.refl _)
    (open_subset b a),μ,Ko,Ki,hμ,hs,he,fun d => ?_⟩
  obtain ⟨hu,htu,hweak,hleast⟩ := flat_displacement hE habs hv ht hw (-d)
  rw [neg_sq] at hleast
  refine ⟨hu,htu,hleast,?_,fun θ => gap_scale θ d (ho θ),fun θ => gap_scale θ d (hi θ),?_,?_⟩
  · intro f hf
    rw [hweak f hf,neg_mul]
  · have ha := hb.trans hba
    rw [outerRate,hao.deriv,mul_div_cancel_left₀ _ (by positivity)]
    ring
  · rw [innerRate,hai.deriv,neg_neg,mul_div_cancel_left₀ _ (by positivity)]
    ring

end AdhesionContactLaw.Radial
