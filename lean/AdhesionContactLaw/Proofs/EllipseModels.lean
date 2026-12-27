-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.EllipseEdge

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-! The two model hypotheses in Theorem 3(b), Step 0 are distinct.
Scale minimization implies stationarity by Fermat. Equal signed intensities
on the two axes give a bound on the whole rim. The link to the derivative
comes from variation of the maximizing pressure, not from a flux hypothesis. -/

private theorem first_order {A B : ℝ} (h : ∀ t : ℝ, t*A - t^2*B ≤ 0) : A = 0 := by
  have hm : IsLocalMax (fun t : ℝ => t*A - t^2*B) 0 :=
    Eventually.of_forall fun t => by simpa using h t
  have hd : HasDerivAt (fun t : ℝ => t*A - t^2*B) A 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).mul_const A).sub ((hasDerivAt_pow 2 (0:ℝ)).mul_const B) using 1
    norm_num
  exact hm.hasDerivAt_eq_zero hd

theorem galin_first_variations {E a g r1 r2 : ℝ} (hE : 0 < E)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) {c : ℝ × ℝ}
    (hopt : galinValue E r1 r2 a g c = sSup (galinValues E r1 r2 a g)) :
    let m := 1-g^2
    let B := Real.pi / (10*E*a)
    sSup (galinValues E r1 r2 a g) =
      B * (M0_closed m * c.1^2 + 2*M1_closed m*c.1*c.2 + M2_closed m*c.2^2) ∧
    2*B*(M0_closed m*c.1 + M1_closed m*c.2) =
      -(4*Real.pi*a^2/15)*((1/2)*(r1⁻¹ + g^2*r2⁻¹)) ∧
    2*B*(M1_closed m*c.1 + M2_closed m*c.2) =
      -(4*Real.pi*a^2/15)*((1/2)*(r1⁻¹ - g^2*r2⁻¹)) := by
  intro m B
  let L := -(4*Real.pi*a^2/15)*((1/2)*(r1⁻¹ + g^2*r2⁻¹))
  let M := -(4*Real.pi*a^2/15)*((1/2)*(r1⁻¹ - g^2*r2⁻¹))
  let Q := fun z : ℝ × ℝ =>
    B * (M0_closed m * z.1^2 + 2*M1_closed m*z.1*z.2 + M2_closed m*z.2^2)
  have hev (z : ℝ × ℝ) : galinValue E r1 r2 a g z = L*z.1 + M*z.2 - Q z := by
    unfold galinValue
    dsimp only
    rw [galin_work ha hg, theorem_3b_galin_fourier_energy hE ha hg hg1]
    dsimp only [L,M,Q,m,B]
    ring
  have hmax := galin_maximum hE ha hg hg1 r1 r2
  have htest (z : ℝ × ℝ) :
      (L*z.1 + M*z.2 - Q z) - (L*c.1 + M*c.2 - Q c) ≤ 0 := by
    rw [← hev, ← hev, hopt, hmax.csSup_eq]
    exact sub_nonpos.mpr (hmax.2 ⟨z,rfl⟩)
  constructor
  · have hscale : L*c.1 + M*c.2 - 2*Q c = 0 := by
      refine first_order (B := Q c) fun t => ?_
      refine le_trans (le_of_eq ?_) (htest ((1+t)*c.1, (1+t)*c.2))
      dsimp only [Q]
      ring
    rw [← hopt, hev]
    change L*c.1 + M*c.2 - Q c = Q c
    linarith
  constructor
  · apply Eq.symm
    apply sub_eq_zero.mp
    refine first_order (B := B*M0_closed m) fun t => ?_
    refine le_trans (le_of_eq ?_) (htest (c.1+t,c.2))
    dsimp only [Q,L]
    ring
  · apply Eq.symm
    apply sub_eq_zero.mp
    refine first_order (B := B*M2_closed m) fun t => ?_
    refine le_trans (le_of_eq ?_) (htest (c.1,c.2+t))
    dsimp only [Q,M]
    ring

theorem ellipse_edge_identity {E w a g r1 r2 : ℝ} (hE : 0 < E)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1)
    {c : ℝ × ℝ} (hopt : galinValue E r1 r2 a g c = sSup (galinValues E r1 r2 a g)) (d : ℝ) :
    let K := Real.pi * E * a / ellipticK (1-g^2)
    let d0 := (a^2/6) * (r1⁻¹ + g^2*r2⁻¹)
    let F := K*(d0-d)
    deriv (ellipsePotential E w r1 r2 a g d) 1 =
      g*a^2 * ((∫ θ in (0 : ℝ)..2*Real.pi, edgeRate E a g F c θ) - 2*Real.pi*w) := by
  intro K d0 F
  let m := 1-g^2
  let B := Real.pi / (10*E*a)
  let U := sSup (galinValues E r1 r2 a g)
  have hπ := Real.pi_pos
  have hK := ellipticK_pos (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith)
  obtain ⟨hcost,hgrad,_⟩ := galin_first_variations hE ha hg hg1 hopt
  have hd := ((ellipse_stationary_bound (w := w) hE hr1 hr2 ha hg hg1).2.2.2.2 d).1.deriv
  rw [hd, integral_edgeRate ha hg hg1]
  change 5*U + 2*F*d0 + F^2/(2*K) - 2*w*(Real.pi*g*a^2) = _
  have hforce : F^2/(2*K) = (5*B)*M0_closed m*(F/(2*Real.pi))^2 := by
    unfold K B M0_closed m
    field_simp
    ring
  have hlin : 2*F*d0 = -(5*F/(2*Real.pi)) *
      (2*B*(M0_closed m*c.1 + M1_closed m*c.2)) := by
    rw [hgrad]
    unfold d0
    field_simp
    ring
  have hfac : g*a^2*(Real.pi/(2*E*a^2*(g*a))) = 5*B := by
    unfold B
    field_simp
    ring
  rw [hforce, hlin, mul_sub (g*a^2), ← mul_assoc (g*a^2) (Real.pi/(2*E*a^2*(g*a))), hfac]
  unfold U
  rw [hcost]
  dsimp only [B,m]
  ring

/-- Two alternatives for a reduced ellipse. The scale-minimizing case
uses Fermat. In the equal-axis case, the two prescribed tensile coefficients
give a pointwise edge bound, and strictness away from a circle. -/
theorem ellipse_models {E_star w a g r1 r2 : ℝ} (hE : 0 < E_star) (hw : 0 < w)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) (d : ℝ) :
    let K := Real.pi * E_star * a / ellipticK (1-g^2)
    let d0 := (a^2/6) * (r1⁻¹ + g^2*r2⁻¹)
    let F := K*(d0-d)
    let P := ellipsePotential E_star w r1 r2 a g d
    (IsLocalMin P 1 → deriv P 1 = 0 ∧ F ≤ B2_ellipsoid w r1 r2 g) ∧
    (∀ c : ℝ × ℝ, galinValue E_star r1 r2 a g c = sSup (galinValues E_star r1 r2 a g) →
      deriv P 1 = g*a^2 * ((∫ θ in (0 : ℝ)..2*Real.pi,
        edgeRate E_star a g F c θ) - 2*Real.pi*w) ∧
      (edgeIntensity a g F c 0 = √(2*E_star*w) →
       edgeIntensity a g F c 1 = √(2*E_star*w) →
        (∀ θ : ℝ, edgeRate E_star a g F c θ ≤ w) ∧
        deriv P 1 ≤ 0 ∧ F ≤ B2_ellipsoid w r1 r2 g ∧
        (g < 1 → deriv P 1 < 0 ∧ F < B2_ellipsoid w r1 r2 g))) := by
  intro K d0 F P
  obtain ⟨hd,hsub⟩ := (ellipse_stationary_bound (w := w) hE hr1 hr2 ha hg hg1).2.2.2.2 d
  constructor
  · intro hm
    have hzero : deriv P 1 = 0 := hd.deriv.trans (hm.hasDerivAt_eq_zero hd)
    exact ⟨hzero, (hsub hzero.le).1⟩
  · intro c hopt
    have hid := ellipse_edge_identity (w := w) hE hr1 hr2 ha hg hg1 hopt d
    refine ⟨hid, fun h0 h1 => ?_⟩
    obtain ⟨hle,hlt⟩ := equal_axis_integral hE hw ha hg hg1 h0 h1
    have hn : deriv P 1 ≤ 0 := by
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
    have hbound := hsub hn
    refine ⟨fun θ => (equal_axis_rate hE hw hg hg1 h0 h1 θ).1, hn, hbound.1, fun hgc => ?_⟩
    have hneg : deriv P 1 < 0 := by
      rw [hid]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hlt hgc))
    exact ⟨hneg, lt_of_le_of_ne hbound.1 fun heq => hneg.ne (hbound.2.mp heq).2⟩

end AdhesionContactLaw
