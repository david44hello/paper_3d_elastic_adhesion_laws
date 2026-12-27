-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.ShapeInput
public import AdhesionContactLaw.Proofs.ObstacleCapacity
public import AdhesionContactLaw.Proofs.ThinAnnulus

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

theorem radial_potential_const {μ : Measure R2} (hinv : ∀ θ, μ.map (rot2Equiv θ) = μ)
    (r θ : ℝ) : planarPotential μ (rimPoint r θ) = planarPotential μ (rimPoint r 0) := by
  have hr : rimPoint r θ = rot2Equiv θ (rimPoint r 0) := by
    rw [rot2Equiv_apply]
    simp [rimPoint,mul_comm]
  unfold planarPotential
  rw [hr]
  have hmp : MeasurePreserving (rot2Equiv θ).toHomeomorph.toMeasurableEquiv μ μ :=
    ⟨(rot2Equiv θ).continuous.measurable,hinv θ⟩
  rw [← hmp.integral_comp' (g := fun y => ‖rot2Equiv θ (rimPoint r 0) - y‖⁻¹)]
  apply integral_congr_ae
  filter_upwards with x
  change ‖rot2Equiv θ (rimPoint r 0) - rot2Equiv θ x‖⁻¹ = _
  rw [← map_sub,LinearIsometryEquiv.norm_map]

theorem trace_constant {μ : Measure R2} {r s : ℝ} {τ : ℝ → ℝ}
    (hinv : ∀ θ, μ.map (rot2Equiv θ) = μ)
    (ht : ∀ θ, Tendsto (normalQuotient μ r s θ) (𝓝[>] 0) (𝓝 (τ θ))) :
    ∀ θ, τ θ = τ 0 := by
  intro θ
  have h : normalQuotient μ r s θ = normalQuotient μ r s 0 := by
    funext t
    unfold normalQuotient
    rw [radial_potential_const hinv _ θ, radial_potential_const hinv _ θ]
  exact tendsto_nhds_unique (ht θ) (h.symm ▸ ht 0)

theorem trace_integral {μ : Measure R2} {r s : ℝ} {τ : ℝ → ℝ}
    (hinv : ∀ θ, μ.map (rot2Equiv θ) = μ)
    (ht : ∀ θ, Tendsto (normalQuotient μ r s θ) (𝓝[>] 0) (𝓝 (τ θ))) :
    (∫ θ in (0:ℝ)..2*Real.pi, τ θ ^ 2) = 2*Real.pi * τ 0 ^ 2 := by
  rw [show (fun θ => τ θ ^ 2) = (fun _ : ℝ => τ 0 ^ 2) from
        funext fun θ => congrArg (fun z : ℝ => z^2) (trace_constant hinv ht θ),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem stiffness_from_plane {b a : ℝ} (E : ℝ) (hb : 0 < b) (_hba : b < a)
    (D : PlanarCapacityInput b a) :
    K_ring E b a = Real.pi*E/(planarInf (planarRing b a)).toReal := by
  rw [(planar_stiffness hb D E).1, ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le,
    mul_div_mul_left _ _ Real.pi_ne_zero]
  rfl

/-- The opening coefficient is obtained as the outer normal half-trace
of the displacement normalized to one on the punch. The rate equals
πE/16 times its square at either rim. -/
theorem annular_trace_rates {E b a : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a)
    (D : ∀ x y : ℝ, 0 < x → x < y → PlanarCapacityInput x y)
    (H : PlanarShapeInput b a) :
    ∃ (μ : Measure R2) (co ci : ℝ), IsProbabilityMeasure μ ∧ μ (planarRing b a)ᶜ = 0 ∧
      planarEnergy μ = planarInf (planarRing b a) ∧
      (∀ θ, Tendsto (fun t => normalQuotient μ a 1 θ t / (planarEnergy μ).toReal)
        (𝓝[>] 0) (𝓝 co)) ∧
      (∀ θ, Tendsto (fun t => normalQuotient μ b (-1) θ t / (planarEnergy μ).toReal)
        (𝓝[>] 0) (𝓝 ci)) ∧
      outerRate E b a = Real.pi*E/16 * co^2 ∧ innerRate E b a = Real.pi*E/16 * ci^2 := by
  have ha := hb.trans hba
  obtain ⟨μ,⟨hμ,hs,he⟩,hu⟩ := (D b a hb hba).equilibrium
  have hinv := equilibrium_invariance hs he hu
  obtain ⟨τo,τi,ho,hi,hdA,hdB⟩ := H μ hμ hs he
  let I := (planarInf (planarRing b a)).toReal
  have hI : 0 < I := by
    unfold I
    rw [(planar_stiffness hb (D b a hb hba) E).1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    exact mul_pos Real.pi_pos (K_ringInvENN_toReal_pos hb hba)
  refine ⟨μ,τo 0/I,τi 0/I,hμ,hs,he,?_,?_,?_,?_⟩
  · intro θ
    rw [he,← trace_constant hinv ho θ]
    exact (ho θ).div_const _
  · intro θ
    rw [he,← trace_constant hinv hi θ]
    exact (hi θ).div_const _
  · rw [trace_integral hinv ho] at hdA
    have hk : HasDerivAt (fun A => K_ring E b A)
        (Real.pi*E * (-(-(1/8) * (a * (2*Real.pi * τo 0 ^ 2))) / I^2)) a := by
      apply ((hdA.inv hI.ne').const_mul (Real.pi*E)).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hba] with A hA
      rw [stiffness_from_plane E hb hA (D b A hb hA),div_eq_mul_inv]
      rfl
    rw [outerRate,hk.deriv]
    field_simp
    ring
  · rw [trace_integral hinv hi] at hdB
    have hk : HasDerivAt (fun B => K_ring E B a)
        (Real.pi*E * (-((1/8) * (b * (2*Real.pi * τi 0 ^ 2))) / I^2)) b := by
      apply ((hdB.inv hI.ne').const_mul (Real.pi*E)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hb hba] with B hB
      rw [stiffness_from_plane E hB.1 hB.2 (D B a hB.1 hB.2),div_eq_mul_inv]
      rfl
    rw [innerRate,hk.deriv]
    field_simp
    ring

/-- Use the displacement convention for the stress intensity. Its
normalization means that the outward opening divided by sqrt(distance)
tends to 4 K_I / (E sqrt(2π)). The assertion here concerns that trace,
without identifying it with a one-sided pressure-density limit. -/
theorem gap_intensities {E b a : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a)
    (D : ∀ x y : ℝ, 0 < x → x < y → PlanarCapacityInput x y)
    (H : PlanarShapeInput b a) :
    ∃ (μ : Measure R2) (Ko Ki : ℝ), IsProbabilityMeasure μ ∧ μ (planarRing b a)ᶜ = 0 ∧
      planarEnergy μ = planarInf (planarRing b a) ∧
      (∀ θ, Tendsto (fun t => -normalQuotient μ a 1 θ t / (planarEnergy μ).toReal)
        (𝓝[>] 0) (𝓝 (4*Ko/(E*√(2*Real.pi))))) ∧
      (∀ θ, Tendsto (fun t => -normalQuotient μ b (-1) θ t / (planarEnergy μ).toReal)
        (𝓝[>] 0) (𝓝 (4*Ki/(E*√(2*Real.pi))))) ∧
      HasDerivAt (fun A => K_ring E b A) (4*Real.pi*a*(Ko^2/(2*E))) a ∧
      HasDerivAt (fun B => K_ring E B a) (-(4*Real.pi*b*(Ki^2/(2*E)))) b := by
  obtain ⟨μ,co,ci,hμ,hs,he,ho,hi,hao,hai⟩ := annular_trace_rates hE hb hba D H
  let I := fun c : ℝ => -c * E * √(2*Real.pi)/4
  have hid (c : ℝ) : 4*I c/(E*√(2*Real.pi)) = -c := by
    unfold I
    field_simp
  have hr (c : ℝ) : I c ^ 2 / (2*E) = Real.pi*E/16*c^2 := by
    unfold I
    rw [div_pow,mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  refine ⟨μ,I co,I ci,hμ,hs,he,?_,?_,?_,?_⟩
  · intro θ
    rw [hid]
    simpa only [neg_div] using (ho θ).neg
  · intro θ
    rw [hid]
    simpa only [neg_div] using (hi θ).neg
  · rw [hr,← hao]
    exact outer_hasDeriv hE b a hb hba
  · have ha := hb.trans hba
    have hd := differentiable_kappa E (div_pos hb ha) ((div_lt_one ha).mpr hba)
    rw [hr,← hai,(rates_eq hE hb hba).1]
    exact (annulus_rim_response hE hb hba hd).2.1

end AdhesionContactLaw.Radial
