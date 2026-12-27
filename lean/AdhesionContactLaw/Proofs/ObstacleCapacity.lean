-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.PlanarReduction
public import AdhesionContactLaw.Proofs.RadialDerivative

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! Compare the obstacle infimum with the compact test capacity. An
absolutely continuous equilibrium tests even an almost-everywhere
constraint. The two boundary circles carry zero mass. -/

theorem compact_upper {E : ℝ} (hE : 0 < E) {Ω S : Set R2} (hS : MeasurableSet S)
    (hsub : S ⊆ Ω) :
    K_varENN E S ≤ ENNReal.ofReal (E/2) * planarCap Ω := by
  have he : 0 < E/2 := by positivity
  rw [← ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hs => le_iInf fun hge => ?_
  rw [ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top]
  have hfeas : ∀ᵐ x ∂volume.restrict S, 1 ≤ f x := by
    filter_upwards [ae_restrict_mem hS] with x hx
    simpa only [Set.indicator_of_mem (hsub hx)] using hge x
  have hle : K_varENN E S ≤ 2 * U_elENN E f := by
    unfold K_varENN
    apply mul_le_mul_right
    exact iInf_le_of_le f (iInf_le_of_le hf.continuous.measurable
      (iInf_le_of_le (hf.continuous.memLp_of_hasCompactSupport hs) (iInf_le _ hfeas)))
  refine hle.trans_eq ?_
  unfold U_elENN U_gagENN
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul he.le,
    show (2:ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  ring

theorem obstacle_lower {E b a : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a)
    (D : PlanarCapacityInput b a) (C : CoulombDualEstimate)
    {S : Set R2} (hs : {x : R2 | b < ‖x‖ ∧ ‖x‖ < a} ⊆ S) :
    ENNReal.ofReal (K_ring E b a) ≤ K_varENN E S := by
  obtain ⟨μ,⟨hprob,hμ,he⟩,_⟩ := D.equilibrium
  have hac := D.density μ hprob hμ he
  have hmass : ∀ᵐ x ∂μ, x ∈ planarRing b a := ae_iff.mpr hμ
  have hcircle (r : ℝ) : ∀ᵐ x ∂μ, ‖x‖ ≠ r := by
    rw [ae_iff]
    refine hac (measure_mono_null ?_ (Measure.addHaar_sphere volume (0:R2) r))
    intro x hx
    simpa [Metric.mem_sphere,dist_eq_norm] using not_not.mp hx
  have hm : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [hmass,hcircle b,hcircle a] with x hx hxb hxa
    exact hs ⟨lt_of_le_of_ne hx.1 (Ne.symm hxb),lt_of_le_of_ne hx.2 hxa⟩
  have hres : μ ≪ volume.restrict S := by
    have h := hac.restrict S
    rwa [Measure.restrict_eq_self_of_ae_mem hm] at h
  have henergy := he.trans (planar_stiffness hb D E).1
  have hfin : planarEnergy μ < ⊤ := by
    rw [henergy]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (K_ringInvENN_lt_top hb hba)
  have hJ := K_ringInvENN_toReal_pos hb hba
  have hsc : ENNReal.ofReal (K_ring E b a) = 2 * ENNReal.ofReal (K_ring E b a / 2) := by
    rw [show (2:ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [hsc,K_varENN]
  apply mul_le_mul_right
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hl => le_iInf fun hge => ?_
  by_cases htop : gagliardoEnergyENN univ f = ⊤
  · rw [U_elENN, U_gagENN, htop, ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  obtain ⟨hint,hdual⟩ := C μ hac hfin f hf hl (lt_top_iff_ne_top.mpr htop)
  have hone : 1 ≤ ∫ x, f x ∂μ := by
    have hge' : (fun _ : R2 => (1:ℝ)) ≤ᵐ[μ] f := hge.filter_mono hres.ae_le
    simpa using integral_mono_ae (integrable_const (1:ℝ)) hint hge'
  have hπ := Real.pi_pos
  rw [henergy, ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le] at hdual
  have he' : 1 ≤ (Real.pi*(K_ringInvENN b a).toReal / (2*Real.pi)) *
        ((gagliardoEnergyENN univ f).toReal / (4*Real.pi)) :=
    le_trans (by nlinarith : 1 ≤ (∫ x, f x ∂μ)^2) hdual
  unfold U_elENN U_gagENN K_ring
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp at he' ⊢
  nlinarith [mul_le_mul_of_nonneg_left he' hE.le]

/-- Exact radial stiffness of the open or closed planar annulus under
the planar capacity and general Coulomb duality inputs. -/
theorem obstacle_identity {E b a : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a)
    (D : PlanarCapacityInput b a) (C : CoulombDualEstimate)
    {S : Set R2} (hS : MeasurableSet S)
    (hs : {x : R2 | b < ‖x‖ ∧ ‖x‖ < a} ⊆ S) (hsub : S ⊆ planarRing b a) :
    K_varENN E S = ENNReal.ofReal (K_ring E b a) := by
  refine le_antisymm ((compact_upper hE hS hsub).trans_eq ?_) (obstacle_lower hE hb hba D C hs)
  have hp := (planar_stiffness hb D E).1
  have hI : 0 < K_ringInvENN b a := by
    have ha := hb.trans hba
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (K_ringInvENN_lower_bound hb hba)
  have hfin : planarCap (planarRing b a) ≠ ⊤ := by
    rw [D.capacity,hp]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top
      (mul_ne_zero (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' hI.ne')
  rw [← (planar_stiffness hb D E).2, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hfin]

end AdhesionContactLaw.Radial
