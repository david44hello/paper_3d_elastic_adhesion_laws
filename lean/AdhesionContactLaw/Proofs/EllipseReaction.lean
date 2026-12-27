-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.EllipsePressure
public import AdhesionContactLaw.Proofs.EllipseLimit

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Galin

/-- For every maximizing pair the total pressure realizes the unconstrained
field minimum at prescribed displacement. Its integral and edge coefficients
come from the same pressure as the weak reaction. -/
theorem elastic_pressure {E a g r1 r2 : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) {c : ℝ × ℝ}
    (hopt : galinValue E r1 r2 a g c = sSup (galinValues E r1 r2 a g)) (d : ℝ) :
    let Ω := closedEllipse a (g*a)
    let h := ellipsoidProfile r1 r2
    let K := Real.pi*E*a/ellipticK (1-g^2)
    let d₀ := a^2/6*(r1⁻¹+g^2*r2⁻¹)
    let F := K*(d₀-d)
    let p := load a (g*a) (-F/(2*Real.pi)) c.1 c.2
    (∫ x, p x) = -F ∧
    (∀ θ, Tendsto (fun t => -√(2*Real.pi*t)*p (inwardPoint a g θ t))
      (𝓝[>] (0:ℝ)) (𝓝 (edgeIntensity a g F c (cos θ^2)))) ∧
    ∃ u : R2 → ℝ, FiniteField u ∧ (∀ᵐ x ∂volume.restrict Ω, u x = d-h x) ∧
      IsLeast (traceValues E Ω h d) (U_el E u) ∧
      ∀ v : R2 → ℝ, FiniteField v → B_el E u v = ∫ y, p y * v y := by
  intro Ω h K d₀ F p
  obtain ⟨u,hu,hpot,hweak⟩ := D E hE p (load_meas ..)
    (load_four_thirds ha (mul_pos hg ha) _ _ _)
  have ht : ∀ᵐ x ∂volume.restrict Ω, u x = d-h x := by
    unfold Ω
    rw [same_trace ha (mul_pos hg ha)]
    filter_upwards [ae_restrict_mem (ellipse_meas a (g*a)),ae_restrict_of_ae hpot] with x hx he
    exact he.trans (optimal_trace hE ha hg hg1 hopt d x hx)
  refine ⟨?_,inward_intensity ha hg F c,u,hu,ht,⟨⟨u,hu,ht,rfl⟩,?_⟩,hweak⟩
  · unfold p
    rw [load_mass ha hg]
    field_simp
  · rintro _ ⟨v,hv,htv,rfl⟩
    apply ENNReal.toReal_mono (finite_elastic hv E)
    apply energy_ge_of_pairing hE hu hv
    rw [hweak v hv,hweak u hu]
    apply le_of_eq
    apply integral_congr_ae
    have he : u =ᵐ[volume.restrict Ω] v := EventuallyEq.trans ht (EventuallyEq.symm htv)
    unfold Ω at he
    rw [same_trace ha (mul_pos hg ha)] at he
    filter_upwards [(ae_restrict_iff' (ellipse_meas a (g*a))).mp he] with x hx
    by_cases hmem : x ∈ openEllipse a (g*a)
    · rw [hx hmem]
    · change ¬ ((x 0/a)^2 + (x 1/(g*a))^2 < 1) at hmem
      simp [p,load,disk,hmem]

end AdhesionContactLaw.Galin
