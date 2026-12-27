-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.HomogeneousPressure
public import AdhesionContactLaw.Paper.Anisotropic
@[expose] public section
open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper
namespace Obstacle
open HdotHalf

theorem anisotropic (D : Background) (FS : FourierScaling2D)
    {γ : R2 → ℝ} {E m M : ℝ} {hE : 0 < E} (S : FractionalSobolevData E hE)
    (hm : 0 < m) (hγ : Measurable γ) (hb : ∀ q, m ≤ γ q) (ht : ∀ q, γ q ≤ M)
    (I : PositiveInverse (fun u v => B_el_aniso γ (FS.F u) (FS.F v))) :
    Form (fun u => U_el_aniso γ (FS.F u)) (fun u v => B_el_aniso γ (FS.F u) (FS.F v)) := by
  have hpos : ∀ q, 0 < γ q := fun q => hm.trans_le (hb q)
  refine ⟨?_,fun _ _ _ hu => green_linear FS hm hγ hb hu _ _,?_,?_,I.nonnegative⟩
  · intro u v hu hv t
    exact U_el_aniso_add_smul FS hpos hu hv t
      (integrable_aniso_of_finiteField FS hm hγ hb hu)
      (integrable_aniso_of_finiteField FS hm hγ hb hv)
      (integrable_aniso_cross_of_finiteField FS hm hγ hb hu hv)
  · intro u hu
    exact ⟨2/m,4*U_el_aniso γ (FS.F u),by positivity,green_bound FS hm hγ hb ht hu⟩
  · intro Ω v hv
    let K := {u : HdotHalf | ∀ᵐ x ∂volume.restrict Ω, v x ≤ toLp4 u x}
    have hclosed : IsClosed K :=
      isClosed_of_ae_closed S Ω (fun x t => v x ≤ t) (fun _ => isClosed_Ici)
    have hconv : Convex ℝ K := by
      intro a ha b hbb c d hc hd hcd
      change ∀ᵐ x ∂volume.restrict Ω, v x ≤ toLp4 (c • a + d • b) x
      rw [toLp4_add,toLp4_smul,toLp4_smul]
      filter_upwards [ha,hbb,ae_restrict_of_ae (Lp.coeFn_add (c • toLp4 a) (d • toLp4 b)),
        ae_restrict_of_ae (Lp.coeFn_smul c (toLp4 a)),ae_restrict_of_ae (Lp.coeFn_smul d (toLp4 b))]
        with x hx hy hsum hca hdb
      rw [hsum,Pi.add_apply,hca,hdb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      exact le_trans (by rw [← add_mul,hcd,one_mul]) (add_le_add
        (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd))
    obtain ⟨V,hV⟩ := exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
    have hne : K.Nonempty := ⟨V,ae_restrict_of_ae hV.symm.le⟩
    obtain ⟨u,⟨hge,hmin⟩,_⟩ := exists_unique_aniso_minimizer_H FS hm hγ hb ht S hclosed hconv hne
    apply realize D (H := fun w => U_el_aniso γ (FS.F (reprFunc w))) _ hge hmin
    intro w f hf he
    exact U_el_aniso_congr_ae FS γ hf (reprFunc_finiteField w) (he.trans (reprFunc_ae_eq w).symm)

end Obstacle

/-- Homogeneous pressure and load scaling for arbitrary positive even
directional compliance. No Markov kernel condition is imposed. -/
theorem thm_6a_homogeneous_pressure (D : Obstacle.Background) (FS : FourierScaling2D)
    (P : AbelConvolution FS) {γ : R2 → ℝ} {E m M α : ℝ} {hE : 0 < E}
    (S : FractionalSobolevData E hE)
    (hm : 0 < m) (hγ : Measurable γ) (hb : ∀ q, m ≤ γ q) (ht : ∀ q, γ q ≤ M)
    (hγ_hom : ∀ s : ℝ, 0 < s → ∀ q : R2, γ (s • q) = γ q)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hπ : Function.Periodic ρ Real.pi)
    (he : ∀ q, q ≠ 0 → γ q = ρ (planeAngle q))
    (hdir : ∀ θ : ℝ, ρ θ = γ (WithLp.toLp 2 ![Real.cos θ,Real.sin θ]))
    (hα : 0 < α) {h : R2 → ℝ} (hh : Continuous h)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ h x)
    (hf : ContinuousOn (fderiv ℝ h) {(0:R2)}ᶜ)
    (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α * h x) :
    ∃ (v : R2 → ℝ) (q : Measure R2), IsFiniteMeasure q ∧ AnisoContactPressure FS γ 1 h v q ∧
      0 < q.real univ ∧ ∀ d : ℝ, 0 < d →
      ∃ (u : R2 → ℝ) (p : Measure R2), IsFiniteMeasure p ∧ AnisoContactPressure FS γ d h u p ∧
        U_el_aniso γ (FS.F u) = α/(2*α+1) * p.real univ * d ∧
        p.real univ = d^(1+1/α) * q.real univ := by
  have hl : ∀ θ, m ≤ ρ θ := fun θ => by rw [hdir]; exact hb _
  let I := green_inverse FS P hm hγ ρ hc hπ he hl
  have A := Obstacle.anisotropic D FS S hm hγ hb ht I
  have ex (d : ℝ) : ∃ (u : R2 → ℝ) (p : Measure R2), IsFiniteMeasure p ∧
      AnisoContactPressure FS γ d h u p := by
    obtain ⟨u,p,hp,hu,hq,ho,hs,hc',hw⟩ := Obstacle.solve D A hα hh hd hf hpos hom d
    exact ⟨u,p,hp,hu,hq,ho,hs,hc',hw⟩
  obtain ⟨v,q,hq,Q⟩ := ex 1
  have hg := Obstacle.radial_continuous hh hd hom
  have hzero : h 0 = 0 := by
    have h2 := hom 2 (by norm_num) 0
    rw [smul_zero] at h2
    have hn : (2:ℝ)^α ≠ 1 := ne_of_gt (Real.one_lt_rpow (by norm_num) hα)
    exact (mul_eq_zero.mp (show ((2:ℝ)^α-1)*h 0 = 0 by linarith)).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨v,q,hq,Q,?_,fun d hd' => ?_⟩
  · have hQ := thm_6a_signorini_complete FS hm hγ hb hγ_hom S hh hd hg Q
    have H := hQ.2.2.2.1 α hα hom
    have hne : ¬ v =ᵐ[volume] (0:R2 → ℝ) := by
      intro hn
      have hh0 : ∀ᶠ x in 𝓝 (0:R2), h x < 1 :=
        (hh.continuousAt.eventually (gt_mem_nhds (by rw [hzero]; norm_num)))
      have hfull : ∀ᵐ x ∂volume, ¬v x < 1-h x :=
        ae_iff.mpr (by simpa only [not_not] using volume_zero_of_polar Q.obstacle)
      have hO : IsOpen {x | h x < 1} := isOpen_lt hh continuous_const
      have hμ := hO.measure_pos volume ⟨0,hh0.self_of_nhds⟩
      have hm0 : ∀ᵐ _x ∂volume.restrict {x | h x < 1}, False := by
        filter_upwards [ae_restrict_mem hO.measurableSet,ae_restrict_of_ae hn,
          ae_restrict_of_ae hfull] with x hx hv hx'
        change h x < 1 at hx
        change v x = 0 at hv
        linarith
      have := ae_iff.mp hm0
      simp [hμ.ne'] at this
    have hM := hm.trans_le ((hb 0).trans (ht 0))
    have hU := (finiteField_positive (show 0 < 2/M by positivity) Q.field hne).trans_le
      (U_el_aniso_two_sided_bounds FS hm hγ hb ht Q.field).1
    rw [H,mul_one] at hU
    exact pos_of_mul_pos_right hU (by positivity)
  · obtain ⟨u,p,hp,Pu⟩ := ex d
    have H := (thm_6a_signorini_complete FS hm hγ hb hγ_hom S hh hd hg Pu).2.2.2
    exact ⟨u,p,hp,Pu,H.1 α hα hom,(H.2 α v q hd' hα hom Q).2⟩

end AdhesionContactLaw.Paper
