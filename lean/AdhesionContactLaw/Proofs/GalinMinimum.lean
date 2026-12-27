-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinPotential
public import AdhesionContactLaw.Proofs.EllipseCeiling
public import AdhesionContactLaw.Proofs.HdotHalf
public import AdhesionContactLaw.Defs.HalfSpace

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

namespace Galin

open HdotHalf

theorem ellipse_meas (a b : ℝ) : MeasurableSet (openEllipse a b) :=
  measurableSet_lt (by fun_prop : Measurable (fun x : R2 => (x 0/a)^2+(x 1/b)^2)) measurable_const

theorem finite_elastic {f : R2 → ℝ} (hf : FiniteField f) (E : ℝ) :
    U_elENN E f ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.2.ne

theorem B_self {E : ℝ} (hE : 0 < E) {u : R2 → ℝ} (hu : FiniteField u) :
    B_el E u u = 2*U_el E u := by
  obtain ⟨v,hv⟩ := exists_HdotHalf_of_func hu.1 hu.2.1 hu.2.2
  rw [B_el_eq_inner_of_ae_toLp4 hE hu.1 hu.1 hv.symm hv.symm,
    U_el_eq_of_ae_toLp4 hE.le hv.symm, real_inner_self_eq_norm_sq]
  ring

theorem energy_ge_of_pairing {E : ℝ} (hE : 0 < E) {u v : R2 → ℝ}
    (hu : FiniteField u) (hv : FiniteField v) (hpair : B_el E u u ≤ B_el E u v) :
    U_elENN E u ≤ U_elENN E v := by
  obtain ⟨U,hU⟩ := exists_HdotHalf_of_func hu.1 hu.2.1 hu.2.2
  obtain ⟨V,hV⟩ := exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
  rw [B_el_eq_inner_of_ae_toLp4 hE hu.1 hu.1 hU.symm hU.symm,
    B_el_eq_inner_of_ae_toLp4 hE hu.1 hv.1 hU.symm hV.symm,real_inner_self_eq_norm_sq] at hpair
  have hUV := le_of_mul_le_mul_left hpair (by positivity)
  have hdiff := sq_nonneg ‖U - V‖
  rw [norm_sub_sq_real] at hdiff
  apply (ENNReal.toReal_le_toReal (finite_elastic hu E) (finite_elastic hv E)).mp
  change U_el E u ≤ U_el E v
  rw [U_el_eq_of_ae_toLp4 hE.le hU.symm,U_el_eq_of_ae_toLp4 hE.le hV.symm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem trace_pairing {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    (r1 r2 c d t : ℝ) {v : R2 → ℝ}
    (hv : ∀ᵐ x ∂volume.restrict (openEllipse a (g*a)), v x = t-ellipsoidProfile r1 r2 x) :
    (∫ x, load a (g*a) 0 c d x * v x) =
      -(4 * Real.pi * a ^ 2 / 15) *
      (c * ((1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)) + d * ((1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹))) := by
  rw [← galin_work ha hg r1 r2 c d t,← load_zero]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' (ellipse_meas a (g*a))).mp hv] with x hx
  by_cases h : x ∈ openEllipse a (g*a)
  · rw [hx h]
  · change ¬ ((x 0/a)^2 + (x 1/(g*a))^2 < 1) at h
    simp [load,disk,h]

theorem unrestricted_galin {E a g r1 r2 : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) :
    let Ω := openEllipse a (g*a)
    let h := ellipsoidProfile r1 r2
    let d0 := a^2/6*(r1⁻¹+g^2*r2⁻¹)
    ∃ u : R2 → ℝ, FiniteField u ∧
      (∀ᵐ x ∂volume.restrict Ω, u x = d0-h x) ∧
      U_elENN E u = unrestrictedEnergy E Ω h ∧
      IsGreatest (galinValues E r1 r2 a g) (U_el E u) ∧
      (∀ v : R2 → ℝ, FiniteField v → (∀ᵐ x ∂volume.restrict Ω, v x = 1) →
        B_el E u v = 0) := by
  intro Ω h d0
  let m := 1-g^2
  let k := 1/2*(r1⁻¹+g^2*r2⁻¹)
  let j := 1/2*(r1⁻¹-g^2*r2⁻¹)
  let A := M0_closed m
  let B := M1_closed m
  let C := M2_closed m
  let det := A*C-B^2
  have hd : 0 < det := M_det_pos (by unfold m; nlinarith) (by unfold m; nlinarith)
  let s := -(4*E*a^3/3)
  let c := s*((C*k-B*j)/det)
  let d := s*((A*j-B*k)/det)
  have hc : A*c+B*d=s*k := by
    unfold c d
    field_simp [hd.ne']
    unfold det
    ring
  have hd' : B*c+C*d=s*j := by
    unfold c d
    field_simp [hd.ne']
    unfold det
    ring
  have hdot : c*k+d*j=s*ellipQuadForm m k j := by
    change c*k+d*j=s*((C*k^2-2*B*k*j+A*j^2)/det)
    unfold c d
    ring
  obtain ⟨u,hu,hpot,hweak⟩ := D E hE _ (load_meas a (g*a) 0 c d)
    (load_four_thirds ha (mul_pos hg ha) 0 c d)
  have htrace : ∀ᵐ x ∂volume.restrict Ω, u x = d0-h x := by
    filter_upwards [ae_restrict_mem (ellipse_meas a (g*a)),ae_restrict_of_ae hpot] with x hx he
    rw [he, evaluate ha hg hg1 0 c d x hx]
    unfold tracePoly
    dsimp only
    rw [hc,hd']
    unfold d0 h ellipsoidProfile s k j
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
    ring
  have hp : 2*U_el E u = -(4*Real.pi*a^2/15)*(c*k+d*j) := by
    rw [← B_self hE hu, hweak u hu]
    exact trace_pairing ha hg r1 r2 c d d0 htrace
  refine ⟨u,hu,htrace,?_,?_,?_⟩
  · unfold unrestrictedEnergy
    refine le_antisymm ?_ (iInf_le_of_le d0 (iInf_le_of_le u (iInf_le_of_le hu (iInf_le _ htrace))))
    refine le_iInf fun t => le_iInf fun v => le_iInf fun hv => le_iInf fun htr => ?_
    apply energy_ge_of_pairing hE hu hv
    rw [B_self hE hu,hp,hweak v hv,trace_pairing ha hg r1 r2 c d t htr]
  · have hvalue : U_el E u = (8*Real.pi*E*a^5/45)*ellipQuadForm m k j := by
      rw [hdot] at hp
      unfold s at hp
      linarith
    rw [hvalue]
    exact galin_maximum hE ha hg hg1 r1 r2
  · intro v hv ht
    rw [hweak v hv]
    conv_rhs => rw [← galin_zero_load ha hg c d, ← load_zero]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (ellipse_meas a (g*a))).mp ht] with x hx
    by_cases hmem : x ∈ openEllipse a (g*a)
    · rw [hx hmem, mul_one]
    · change ¬ ((x 0/a)^2 + (x 1/(g*a))^2 < 1) at hmem
      simp [load, disk, hmem]

end Galin
end AdhesionContactLaw
