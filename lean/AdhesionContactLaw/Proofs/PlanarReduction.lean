-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.RadialAverage

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! The upper bound uses arbitrary probability measures, including
those with atoms. For the reverse inequality the unique equilibrium
is rotation invariant. Absolute continuity removes each fixed circle
when computing its angular mean. -/

theorem kernel_meas : Measurable (Function.uncurry planarKernel) :=
  (ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).norm)).inv

theorem kernel_at (x : R2) : Measurable (planarKernel x) :=
  (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).norm)).inv

theorem potential_meas (μ : Measure R2) [IsFiniteMeasure μ] :
    Measurable (fun x => ∫⁻ y, planarKernel x y ∂μ) :=
  kernel_meas.lintegral_prod_right'

theorem rotate_cont : Continuous (fun p : R2 × ℝ => rot2Equiv p.2 p.1) := by
  simp_rw [rot2Equiv_apply]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem rotating_charge {μ : Measure R2} [IsProbabilityMeasure μ] (θ : ℝ) :
    planarEnergy (μ.map (rot2Equiv θ)) = planarEnergy μ := by
  have hm := (rot2Equiv θ).continuous.measurable
  unfold planarEnergy
  rw [lintegral_map (potential_meas _) hm]
  refine lintegral_congr fun x => ?_
  rw [lintegral_map (kernel_at _) hm]
  exact lintegral_congr fun y => by
    simp only [planarKernel, ← map_sub, LinearIsometryEquiv.norm_map]

theorem planar_ring_meas (b a : ℝ) : MeasurableSet (planarRing b a) :=
  measurableSet_Icc.preimage (continuous_norm.measurable : Measurable (fun x : R2 => ‖x‖))

theorem equilibrium_invariance {μ : Measure R2} [IsProbabilityMeasure μ] {b a : ℝ}
    (hs : μ (planarRing b a)ᶜ = 0) (he : planarEnergy μ = planarInf (planarRing b a))
    (hu : ∀ ν : Measure R2, IsProbabilityMeasure ν ∧ ν (planarRing b a)ᶜ = 0 ∧
      planarEnergy ν = planarInf (planarRing b a) → ν = μ) (θ : ℝ) :
    μ.map (rot2Equiv θ) = μ := by
  have hm := (rot2Equiv θ).continuous.measurable
  refine hu _ ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩,
    ?_, (rotating_charge θ).trans he⟩
  have hpre : (rot2Equiv θ) ⁻¹' (planarRing b a)ᶜ = (planarRing b a)ᶜ := by
    ext x
    simp [planarRing]
  rw [Measure.map_apply hm (planar_ring_meas b a).compl,hpre,hs]

theorem radial_potential {μ : Measure R2} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 < ‖x‖) (hac : μ ≪ volume)
    (hinv : ∀ θ, μ.map (rot2Equiv θ) = μ) {x : R2} (hx : 0 < ‖x‖) :
    (∫⁻ y, planarKernel x y ∂μ) =
      ENNReal.ofReal Real.pi * ∫⁻ r, G_axiENN ‖x‖ r ∂(μ.map (fun y => ‖y‖)) := by
  have hmeas : Measurable (fun p : R2 × ℝ => planarKernel x (rot2Equiv p.2 p.1)) :=
    (kernel_at x).comp rotate_cont.measurable
  have hrad : Measurable (fun r => G_axiENN ‖x‖ r) :=
    measurable_G_axiENN.comp (measurable_const.prodMk measurable_id)
  have hne : ∀ᵐ y ∂μ, ‖x‖ ≠ ‖y‖ := by
    rw [ae_iff]
    refine hac (measure_mono_null ?_ (Measure.addHaar_sphere volume (0:R2) ‖x‖))
    intro y hy
    simpa [Metric.mem_sphere,dist_eq_norm] using (not_not.mp hy).symm
  have ha (θ : ℝ) :
      (∫⁻ y, planarKernel x (rot2Equiv θ y) ∂μ) = ∫⁻ y, planarKernel x y ∂μ := by
    rw [← lintegral_map (kernel_at x) (rot2Equiv θ).continuous.measurable,hinv]
  calc
    _ = ∫⁻ θ, ∫⁻ y, planarKernel x (rot2Equiv θ y) ∂μ ∂angles := by
      simp_rw [ha]
      rw [lintegral_const,measure_univ,mul_one]
    _ = ∫⁻ y, ∫⁻ θ, planarKernel x (rot2Equiv θ y) ∂angles ∂μ :=
      (lintegral_lintegral_swap (f := fun y θ => planarKernel x (rot2Equiv θ y))
        hmeas.aemeasurable).symm
    _ = _ := by
      rw [lintegral_map hrad continuous_norm.measurable,
        ← lintegral_const_mul _ (show Measurable (fun y : R2 => G_axiENN ‖x‖ ‖y‖) from
          hrad.comp continuous_norm.measurable)]
      refine lintegral_congr_ae ?_
      filter_upwards [hμ,hne] with y hy hxy
      exact angular_mean hx hy hxy

theorem lower_bound {b a : ℝ} (hb : 0 < b) (D : PlanarCapacityInput b a) :
    ENNReal.ofReal Real.pi * K_ringInvENN b a ≤ planarInf (planarRing b a) := by
  obtain ⟨μ,⟨hprob,hs,he⟩,hu⟩ := D.equilibrium
  let ν := μ.map (fun x => ‖x‖)
  have hnorm : Measurable (fun x : R2 => ‖x‖) := continuous_norm.measurable
  have hν : IsProbabilityMeasure ν :=
    ⟨by unfold ν; rw [Measure.map_apply hnorm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hνs : ν (Icc b a)ᶜ = 0 := by
    unfold ν
    rw [Measure.map_apply hnorm measurableSet_Icc.compl]
    exact hs
  have ht : K_ringInvENN b a ≤ ringEnergyENN ν :=
    iInf_le_of_le ν (iInf_le_of_le hν (iInf_le _ hνs))
  have hμ : ∀ᵐ x ∂μ, 0 < ‖x‖ :=
    (show ∀ᵐ x ∂μ, x ∈ planarRing b a from ae_iff.mpr hs).mono (fun _ hx => hb.trans_le hx.1)
  have hpot : Measurable (fun r => ∫⁻ s, G_axiENN r s ∂ν) :=
    measurable_G_axiENN.lintegral_prod_right'
  rw [← he]
  refine (mul_le_mul_right ht _).trans_eq ?_
  unfold ringEnergyENN planarEnergy
  rw [← lintegral_const_mul _ hpot]
  have hm : Measurable (fun r => ENNReal.ofReal Real.pi * ∫⁻ s, G_axiENN r s ∂ν) :=
    measurable_const.mul hpot
  rw [lintegral_map hm hnorm]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with x hx
  exact (radial_potential hμ (D.density μ hprob hs he) (equilibrium_invariance hs he hu) hx).symm

noncomputable def axisPoint (r : ℝ) : R2 := WithLp.toLp 2 ![r,0]

noncomputable def liftPoint (p : ℝ × ℝ) : R2 := rot2Equiv p.2 (axisPoint p.1)

theorem lift_meas : Measurable liftPoint := by
  have h : Continuous axisPoint := by
    unfold axisPoint
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi ?_)
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (rotate_cont.comp ((h.comp continuous_fst).prodMk continuous_snd)).measurable

theorem axis_norm {r : ℝ} (hr : 0 < r) : ‖axisPoint r‖ = r := by
  have h : ‖axisPoint r‖^2 = r^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [axisPoint,Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp h

theorem lift_norm {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖liftPoint (r,θ)‖ = r := by
  unfold liftPoint
  rw [LinearIsometryEquiv.norm_map]
  exact axis_norm hr

theorem angular_majorant {x : R2} {r : ℝ} (hx : 0 < ‖x‖) (hr : 0 < r) :
    (∫⁻ θ, planarKernel x (liftPoint (r,θ)) ∂angles) ≤ ENNReal.ofReal Real.pi * G_axiENN ‖x‖ r := by
  by_cases he : ‖x‖ = r
  · rw [he,G_axiENN,ite_eq_left rfl,ENNReal.mul_top (ENNReal.ofReal_pos.mpr Real.pi_pos).ne']
    exact le_top
  have h := angular_mean hx (show 0 < ‖axisPoint r‖ by rwa [axis_norm hr])
    (by rwa [axis_norm hr])
  rw [axis_norm hr] at h
  exact h.le

theorem lift_energy {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ r ∂ν, 0 < r) :
    planarEnergy ((ν.prod angles).map liftPoint) ≤ ENNReal.ofReal Real.pi * ringEnergyENN ν := by
  let μ := (ν.prod angles).map liftPoint
  have hμ : IsProbabilityMeasure μ :=
    ⟨by unfold μ; rw [Measure.map_apply lift_meas MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hpot := potential_meas μ
  have hbound {x : R2} (hx : 0 < ‖x‖) :
      (∫⁻ y, planarKernel x y ∂μ) ≤ ENNReal.ofReal Real.pi * ∫⁻ s, G_axiENN ‖x‖ s ∂ν := by
    have hrad : Measurable (fun s => G_axiENN ‖x‖ s) :=
      measurable_G_axiENN.comp (measurable_const.prodMk measurable_id)
    unfold μ
    rw [lintegral_map (kernel_at x) lift_meas, lintegral_prod (fun z => planarKernel x (liftPoint z))
      ((kernel_at x).comp lift_meas).aemeasurable,
      ← lintegral_const_mul _ hrad]
    refine lintegral_mono_ae ?_
    filter_upwards [hν] with s hs
    exact angular_majorant hx hs
  have hmeas : Measurable (fun r => ∫⁻ s, G_axiENN r s ∂ν) :=
    measurable_G_axiENN.lintegral_prod_right'
  unfold planarEnergy ringEnergyENN
  rw [lintegral_map hpot lift_meas,lintegral_prod (fun z => ∫⁻ y, planarKernel (liftPoint z) y ∂μ) (hpot.comp lift_meas).aemeasurable,
    ← lintegral_const_mul _ hmeas]
  refine lintegral_mono_ae ?_
  filter_upwards [hν] with r hr
  let C := ENNReal.ofReal Real.pi * ∫⁻ s, G_axiENN r s ∂ν
  have hc : C = ∫⁻ _θ, C ∂angles := by rw [lintegral_const,measure_univ,mul_one]
  change (∫⁻ θ, ∫⁻ y, planarKernel (liftPoint (r,θ)) y ∂μ ∂angles) ≤ C
  rw [hc]
  refine lintegral_mono fun θ => ?_
  have hi := hbound (x := liftPoint (r,θ)) (by rwa [lift_norm hr])
  rw [lift_norm hr] at hi
  exact hi

theorem upper_bound {b a : ℝ} (hb : 0 < b) :
    planarInf (planarRing b a) ≤ ENNReal.ofReal Real.pi * K_ringInvENN b a := by
  have hp := (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  rw [← ENNReal.div_le_iff' hp ENNReal.ofReal_ne_top]
  unfold K_ringInvENN
  refine le_iInf fun ν => le_iInf fun hν => le_iInf fun hs => ?_
  rw [ENNReal.div_le_iff' hp ENNReal.ofReal_ne_top]
  have hr : ∀ᵐ r ∂ν, r ∈ Icc b a := ae_iff.mpr hs
  let μ := (ν.prod angles).map liftPoint
  have hμ : IsProbabilityMeasure μ :=
    ⟨by unfold μ; rw [Measure.map_apply lift_meas MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hμs : μ (planarRing b a)ᶜ = 0 := by
    have h : ∀ᵐ x ∂μ, x ∈ planarRing b a := by
      refine (ae_map_iff (p := fun x => x ∈ planarRing b a)
        lift_meas.aemeasurable (planar_ring_meas b a)).mpr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with p hp'
      change b ≤ ‖liftPoint (p.1,p.2)‖ ∧ ‖liftPoint (p.1,p.2)‖ ≤ a
      rw [lift_norm (hb.trans_le hp'.1)]
      exact hp'
    exact ae_iff.mp h
  exact (iInf_le_of_le μ (iInf_le_of_le hμ (iInf_le _ hμs))).trans
    (lift_energy (hr.mono fun _ h => hb.trans_le h.1))

/-- The radial variational formula follows from planar equilibrium and
capacity duality. It is not part of the input data. -/
theorem planar_stiffness {b a : ℝ} (hb : 0 < b) (D : PlanarCapacityInput b a) (E : ℝ) :
    planarInf (planarRing b a) = ENNReal.ofReal Real.pi * K_ringInvENN b a ∧
    E/2 * (planarCap (planarRing b a)).toReal = K_ring E b a := by
  have he := le_antisymm (upper_bound hb) (lower_bound hb D)
  refine ⟨he, ?_⟩
  rw [D.capacity, he, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le]
  unfold K_ring
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

end AdhesionContactLaw.Radial
