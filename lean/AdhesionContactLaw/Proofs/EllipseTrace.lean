-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Ellipse
public import AdhesionContactLaw.Proofs.EllipticIntegrals

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-! A direct check of the edge coefficient from the two Galin pressure
modes and a unit-load elliptical flat-punch density. We approach along a
homothetic ray and use the projection of the inward displacement on the
unit normal to the rim. This is a calculation in the pressure model. -/

noncomputable def ellipseTension (a b F : ℝ) (c : ℝ × ℝ) (x : R2) : ℝ :=
  let r2 := (x 0/a)^2 + (x 1/b)^2
  (if r2 < 1 then F/(2*Real.pi*a*b*√(1-r2)) else 0) -
    galinPressure a b c.1 c.2 x

noncomputable def ellipseRay (a b θ t : ℝ) : R2 :=
  WithLp.toLp 2 ![a*((1-t)*cos θ), b*((1-t)*sin θ)]

/-- Normal projection of a homothetic inward step from the rim. -/
theorem ellipse_normal_step {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hg1 : g ≤ 1) (θ t : ℝ) :
    let b := g*a
    let n : R2 := WithLp.toLp 2 ![g*cos θ, sin θ]
    ‖n‖ = √(1-(1-g^2)*cos θ^2) ∧
      inner ℝ (ellipseRay a b θ 0 - ellipseRay a b θ t) (‖n‖⁻¹ • n) =
        t*b / √(1-(1-g^2)*cos θ^2) := by
  intro b n
  have hsq : ‖n‖^2 = 1-(1-g^2)*cos θ^2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [n, dotProduct, Fin.sum_univ_two, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.sin_sq_add_cos_sq θ
  have he : ‖n‖ = √(1-(1-g^2)*cos θ^2) := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨he, ?_⟩
  rw [real_inner_smul_right, he, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [ellipseRay,n,b, dotProduct,Fin.sum_univ_two,star_trivial,
    PiLp.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hden := Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos
    (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith) θ)
  field_simp
  linear_combination t * Real.sin_sq_add_cos_sq θ

/-- The tensile edge coefficient of the pressure family is exactly
edgeIntensity. Here t is a fractional radial decrement and δ its normal
projection, as computed above. -/
theorem edgeIntensity_trace {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hg1 : g ≤ 1) (θ F : ℝ) (c : ℝ × ℝ) :
    let b := g*a
    let δ := fun t : ℝ => t*b / √(1-(1-g^2)*cos θ^2)
    Tendsto (fun t => √(2*Real.pi*δ t) * ellipseTension a b F c (ellipseRay a b θ t))
      (𝓝[>] (0:ℝ)) (𝓝 (edgeIntensity a g F c (cos θ^2))) := by
  intro b δ
  let D := √(1-(1-g^2)*cos θ^2)
  have hD : 0 < D := Real.sqrt_pos.mpr (one_sub_m_cos_sq_pos
    (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith) θ)
  have hb := mul_pos hg ha
  let N := fun t : ℝ => F/(2*Real.pi) - 3*c.1*((1-t)^2-2/3) -
    c.2*((1-t)^2*(2*cos θ^2-1))
  let f := fun t : ℝ => √(2*Real.pi*b/D) * N t / (a*b*√(2-t))
  have hcont : ContinuousAt f 0 := by
    have hn : Continuous N := by unfold N; fun_prop
    exact ContinuousAt.div (continuousAt_const.mul hn.continuousAt)
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id).sqrt)
      (by simp only [sub_zero]; unfold b; positivity)
  have heq : f 0 = edgeIntensity a g F c (cos θ^2) := by
    have hnum : N 0 = F/(2*Real.pi) - c.1 - c.2*(2*cos θ^2-1) := by unfold N; ring
    have hs : √(2*Real.pi*b/D) / (a*b*√2) = √(Real.pi/(a^2*b)) / √D := by
      have hs' : (√(2*Real.pi*b/D) / (a*b*√2))^2 = (√(Real.pi/(a^2*b)) / √D)^2 := by
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by unfold b; positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by unfold b; positivity), Real.sq_sqrt hD.le]
        unfold b
        field_simp
      exact (sq_eq_sq₀ (by unfold b; positivity) (by unfold b; positivity)).mp hs'
    unfold f edgeIntensity
    rw [hnum, sub_zero, mul_div_right_comm, hs]
    unfold D b
    ring
  rw [← heq]
  apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have hrad : ((1-t)*cos θ)^2 + ((1-t)*sin θ)^2 = (1-t)^2 := by
    linear_combination (1-t)^2 * Real.cos_sq_add_sin_sq θ
  have hdif : ((1-t)*cos θ)^2 - ((1-t)*sin θ)^2 = (1-t)^2*(2*cos θ^2-1) := by
    linear_combination -(1-t)^2 * Real.cos_sq_add_sin_sq θ
  have hlt : (1-t)^2 < 1 := by nlinarith
  have h2 : 0 < 2-t := by linarith
  have hbb : 0 < b := hb
  have hten : ellipseTension a b F c (ellipseRay a b θ t) =
      N t / (a*b*(√t*√(2-t))) := by
    simp only [ellipseTension, ellipseRay, galinPressure, galinMuPlus, galinMuMinus,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel_left₀ _ ha.ne',
      mul_div_cancel_left₀ _ hbb.ne', hrad, hdif, ite_eq_left hlt]
    rw [show 1-(1-t)^2 = t*(2-t) by ring, Real.sqrt_mul ht0.le]
    unfold N
    field_simp
    ring
  rw [hten, show 2*Real.pi*δ t = t*(2*Real.pi*b/D) by dsimp only [δ,D]; ring, Real.sqrt_mul ht0.le]
  unfold f
  field_simp

end AdhesionContactLaw
