-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.EllipseLoad
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Galin

private theorem pressure_limit {X Y u v δ : ℝ}
    (hcircle : X^2+Y^2=1) (hδ : 0 < δ) (hdir : 2*(X*u+Y*v)=δ)
    (a b l c d : ℝ) :
    Tendsto (fun t => -√(2*Real.pi*t)*((1/(a*b))*disk l c d (X-t*u) (Y-t*v)))
      (𝓝[>] (0:ℝ)) (𝓝 (√(2*Real.pi)*((1/(a*b))*((-l-c-d*(X^2-Y^2))/√δ)))) := by
  let q := fun t : ℝ => (X-t*u)^2+(Y-t*v)^2
  let r := fun t : ℝ => δ-t*(u^2+v^2)
  let n := fun t : ℝ => l+3*c*(q t-2/3)+d*((X-t*u)^2-(Y-t*v)^2)
  let f := fun t : ℝ => -√(2*Real.pi)*((1/(a*b))*(n t/√(r t)))
  have hr : ContinuousAt r 0 := by unfold r; fun_prop
  have hr0 : 0 < r 0 := by simpa [r] using hδ
  have hn : ContinuousAt n 0 := by unfold n q; fun_prop
  have hf : ContinuousAt f 0 := by
    exact continuousAt_const.mul (continuousAt_const.mul
      (hn.div hr.sqrt (Real.sqrt_pos.mpr hr0).ne'))
  have h0 : f 0 = √(2*Real.pi)*((1/(a*b))*((-l-c-d*(X^2-Y^2))/√δ)) := by
    simp only [f,n,r,q,zero_mul,sub_zero,hcircle]
    ring
  rw [← h0]
  apply (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).congr'
  filter_upwards [self_mem_nhdsWithin, (hr.eventually (lt_mem_nhds hr0)).filter_mono
    nhdsWithin_le_nhds] with t ht hrt
  have hpos : 0 < t := ht
  have he : 1-q t = t*r t := by
    unfold q r
    rw [← hdir]
    linear_combination -hcircle
  have hlt : q t < 1 := sub_pos.mp (he.symm ▸ mul_pos hpos hrt)
  change f t = -√(2*Real.pi*t)*((1/(a*b))*disk l c d (X-t*u) (Y-t*v))
  rw [disk,ite_eq_left hlt,he,Real.sqrt_mul (by positivity),Real.sqrt_mul hpos.le]
  have ht' := (Real.sqrt_pos.mpr hpos).ne'
  unfold f n q
  field_simp

private theorem sqrt_factor {a b N : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < N) (P : ℝ) :
    √(2*Real.pi)*((1/(a*b))*(P/√(2*N/b))) =
      √(Real.pi/(a^2*b))*P/√N := by
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_div Real.pi_pos.le,Real.sqrt_mul (by positivity),Real.sqrt_sq ha.le]
  field_simp
  linear_combination P * Real.sq_sqrt hb.le

/-- Actual tensile pressure limit along the inward unit normal, including
the square-root conversion from elliptical coordinates to Euclidean distance. -/
theorem inward_intensity {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    (F : ℝ) (c : ℝ × ℝ) (θ : ℝ) :
    Tendsto (fun t => -√(2*Real.pi*t) *
      load a (g*a) (-F/(2*Real.pi)) c.1 c.2 (inwardPoint a g θ t))
      (𝓝[>] (0:ℝ)) (𝓝 (edgeIntensity a g F c (cos θ^2))) := by
  let N := √(1-(1-g^2)*cos θ^2)
  have hcircle := Real.cos_sq_add_sin_sq θ
  have hsq : 0 < 1-(1-g^2)*cos θ^2 := by
    by_cases hc : cos θ = 0
    · simp [hc]
    · nlinarith [mul_pos (sq_pos_of_pos hg) (sq_pos_of_ne_zero hc),sq_nonneg (sin θ)]
  have hn : 0 < N := Real.sqrt_pos.mpr hsq
  let u := g*cos θ/N/a
  let v := sin θ/N/(g*a)
  have hdir : 2*(cos θ*u+sin θ*v) = 2*N/(g*a) := by
    unfold u v
    have hN : N^2 = 1-(1-g^2)*cos θ^2 := Real.sq_sqrt hsq.le
    field_simp
    nlinarith
  have hl := pressure_limit hcircle (by positivity) hdir a (g*a) (-F/(2*Real.pi)) c.1 c.2
  rw [sqrt_factor ha (mul_pos hg ha) hn, show cos θ^2 - sin θ^2 = 2*cos θ^2-1 by linarith,
      neg_div, neg_neg] at hl
  apply hl.congr'
  filter_upwards with t
  simp only [load,inwardPoint,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one]
  change _ = -√(2*Real.pi*t)*((1/(a*(g*a)))*disk _ _ _
    ((a*cos θ-t*(g*cos θ/N))/a) ((g*a*sin θ-t*(sin θ/N))/(g*a)))
  rw [show (a*cos θ-t*(g*cos θ/N))/a = cos θ-t*u by unfold u; field_simp,
    show (g*a*sin θ-t*(sin θ/N))/(g*a) = sin θ-t*v by unfold v; field_simp, neg_div]

end AdhesionContactLaw.Galin
