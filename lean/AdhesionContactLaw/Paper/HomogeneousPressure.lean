-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.ObstacleBall
public import AdhesionContactLaw.Paper.Signorini
@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw.Paper
namespace Obstacle

open HdotHalf

/-- Descend the projection in the Hilbert space to a measured
quasi-continuous representative of its minimizer. -/
theorem realize (D : Background)
    {U : Field → ℝ} {H : HdotHalf → ℝ}
    (hH : ∀ u : HdotHalf, ∀ f, FiniteField f → f =ᵐ[volume] (toLp4 u : Field) → U f = H u)
    {Ω : Set R2} {v : Field} {u : HdotHalf}
    (hge : ∀ᵐ x ∂volume.restrict Ω, v x ≤ (toLp4 u) x)
    (hmin : ∀ w : HdotHalf, (∀ᵐ x ∂volume.restrict Ω, v x ≤ (toLp4 w) x) → H u ≤ H w) :
    ∃ f, FiniteField f ∧ HalfQuasiContinuous f ∧ v ≤ᵐ[volume.restrict Ω] f ∧
      ∀ g, FiniteField g → v ≤ᵐ[volume.restrict Ω] g → U f ≤ U g := by
  have hr : FiniteField (reprFunc u) := ⟨reprFunc_measurable u,reprFunc_memLp u,
    gagliardoEnergyENN_lt_top_of_ae_toLp4 (reprFunc_measurable u) (reprFunc_ae_eq u)⟩
  obtain ⟨f,hf,hq,he⟩ := D.lift _ hr
  have he' := he.trans (reprFunc_ae_eq u)
  refine ⟨f,hf,hq,?_,?_⟩
  · filter_upwards [hge,ae_restrict_of_ae he'] with x hx hx'
    exact hx.trans_eq hx'.symm
  · intro g hg hvg
    obtain ⟨w,hw⟩ := exists_HdotHalf_of_func hg.1 hg.2.1 hg.2.2
    rw [hH u _ hf he',hH w _ hg hw.symm]
    apply hmin
    filter_upwards [hvg,ae_restrict_of_ae hw] with x hx hx'
    exact hx.trans_eq hx'.symm

theorem isotropic (D : Background) {E : ℝ} {hE : 0 < E}
    (S : FractionalSobolevData E hE) (R : RieszHalfSpace) :
    Form (U_el E) (B_el E) := by
  refine ⟨fun _ _ hu hv => hu.expand hE hv,?_,?_,?_,?_⟩
  · intro u f g hu hf hg t
    obtain ⟨a,ha⟩ := exists_HdotHalf_of_func hu.1 hu.2.1 hu.2.2
    obtain ⟨b,hb⟩ := exists_HdotHalf_of_func hf.1 hf.2.1 hf.2.2
    obtain ⟨c,hc⟩ := exists_HdotHalf_of_func hg.1 hg.2.1 hg.2.2
    have he : (fun x => f x + t*g x) =ᵐ[volume] (toLp4 (b + t • c) : Field) := by
      rw [toLp4_add,toLp4_smul]
      filter_upwards [hb,hc,Lp.coeFn_add (toLp4 b) (t • toLp4 c),Lp.coeFn_smul t (toLp4 c)]
        with x h₁ h₂ h₃ h₄
      rw [h₃,Pi.add_apply,h₄,Pi.smul_apply,smul_eq_mul,h₁,h₂]
    rw [B_el_eq_inner_of_ae_toLp4 hE hu.1 (hf.shift hg t).1 ha.symm he,
      B_el_eq_inner_of_ae_toLp4 hE hu.1 hf.1 ha.symm hb.symm,
      B_el_eq_inner_of_ae_toLp4 hE hu.1 hg.1 ha.symm hc.symm,inner_add_right,inner_smul_right_H]
    ring
  · intro u hu
    refine ⟨E,4*U_el E u,hE,fun f hf => ?_⟩
    obtain ⟨a,ha⟩ := exists_HdotHalf_of_func hu.1 hu.2.1 hu.2.2
    obtain ⟨b,hb⟩ := exists_HdotHalf_of_func hf.1 hf.2.1 hf.2.2
    rw [B_el_eq_inner_of_ae_toLp4 hE hu.1 hf.1 ha.symm hb.symm,
      U_el_eq_of_ae_toLp4 hE.le ha.symm,U_el_eq_of_ae_toLp4 hE.le hb.symm,mul_pow]
    calc _ ≤ (E / 2)^2 * (‖a‖ * ‖b‖)^2 :=
            mul_le_mul_of_nonneg_left
              (sq_le_sq.mpr ((abs_real_inner_le_norm a b).trans (le_abs_self _))) (sq_nonneg _)
         _ = _ := by ring
  · intro Ω v hv
    obtain ⟨V,hV⟩ := exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
    obtain ⟨u,⟨hge,hmin⟩,_⟩ := exists_unique_obstacle_minimizer S Ω v
      ⟨V,ae_restrict_of_ae hV.symm.le⟩
    apply realize D (H := fun w => U_el E (toLp4 w)) _ hge hmin
    intro w f _ he
    rw [U_el_eq_of_ae_toLp4 hE.le he,U_el_eq_norm_sq hE.le]
  · intro p hm hp hpos
    obtain ⟨v,hv,hformula,hw⟩ := R E hE p hm hp
    refine ⟨v,hv,?_,fun u hu => ?_⟩
    · filter_upwards [hformula] with x hx
      rw [hx]
      exact mul_nonneg (by positivity)
        (integral_nonneg fun y => div_nonneg (hpos y) (norm_nonneg _))
    · rw [pairing_comm,hw _ hu]

theorem radial_continuous {h : Field} {α : ℝ} (hh : Continuous h)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ h x)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α * h x) :
    Continuous (fun x => fderiv ℝ h x x) := by
  have he (x : R2) : fderiv ℝ h x x = α*h x := by
    have hvar := ContactPressure.radial_deriv zero_lt_one x hd
    simp only [one_smul,div_one] at hvar
    have htrial := (Real.hasDerivAt_rpow_const (x := 1) (p := α) (Or.inl one_ne_zero)).mul_const (h x)
    simp only [Real.one_rpow,mul_one] at htrial
    exact hvar.unique (htrial.congr_of_eventuallyEq
      ((eventually_gt_nhds zero_lt_one).mono fun t ht => hom t ht x))
  simp_rw [he]
  exact continuous_const.mul hh
end Obstacle

/-- The homogeneous force law at every positive indentation. Both contact
states are obtained by projection and the positive functional theorem. -/
theorem thm_1b_homogeneous_exists (D : Obstacle.Background) (R : RieszHalfSpace)
    {E α : ℝ} {hE : 0 < E} (S : FractionalSobolevData E hE) (hα : 0 < α)
    {h : R2 → ℝ} (hh : Continuous h) (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ h x)
    (hf : ContinuousOn (fderiv ℝ h) {(0:R2)}ᶜ)
    (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α * h x) :
    ∃ (v : R2 → ℝ) (q : Measure R2), IsFiniteMeasure q ∧ ContactPressure E 1 h v q ∧
      0 < q.real univ ∧ ∀ d : ℝ, 0 < d →
      ∃ (u : R2 → ℝ) (p : Measure R2), IsFiniteMeasure p ∧ ContactPressure E d h u p ∧
        U_el E u = α/(2*α+1) * p.real univ * d ∧ p.real univ = d^(1+1/α) * q.real univ := by
  have ex (d : ℝ) : ∃ (u : R2 → ℝ) (p : Measure R2), IsFiniteMeasure p ∧ ContactPressure E d h u p := by
    obtain ⟨u,p,hp,hu,hq,ho,hs,hc,hw⟩ :=
      Obstacle.solve D (Obstacle.isotropic D S R) hα hh hd hf hpos hom d
    exact ⟨u,p,hp,hu,hq,ho,hs,hc,hw⟩
  obtain ⟨v,q,hq,Q⟩ := ex 1
  have hg := Obstacle.radial_continuous hh hd hom
  have h1 := (thm_1b_signorini_complete S hh hd hg (fun _ _ => rfl) Q).2.2.2.2 α hα hom
  refine ⟨v,q,hq,Q,(h1.2.1 zero_lt_one).2,fun d hd' => ?_⟩
  obtain ⟨u,p,hp,P⟩ := ex d
  exact ⟨u,p,hp,P,(thm_1b_signorini_pressure S hh hd hg P).2.2.2 α hα hom,
    (thm_1b_force_scaling S hh hd' hα hd hg hom P Q).2⟩

end AdhesionContactLaw.Paper
