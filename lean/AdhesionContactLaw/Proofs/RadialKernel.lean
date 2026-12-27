-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.AnnulusCapacity

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! The angular integrand is the reciprocal geometric mean of two
positive affine forms. Its convexity and its centered shift estimate
will give opposite inequalities on the one-sided derivatives of the infimum. -/

noncomputable def rgm (p q : ℝ) := (√p * √q)⁻¹

theorem rgm_convex {p q r s u v : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    rgm (u*p+v*r) (u*q+v*s) ≤ u * rgm p q + v * rgm r s := by
  have hm : u * (√p * √q) + v * (√r * √s) ≤ √(u*p+v*r) * √(u*q+v*s) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ u*p+v*r)]
    apply Real.le_sqrt_of_sq_le
    have hid : (u*p+v*r)*(u*q+v*s) - (u * (√p * √q) + v * (√r * √s)) ^ 2 =
        u*v*(√p * √s - √q * √r)^2 := by
      ring_nf
      simp only [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le, Real.sq_sqrt hr.le, Real.sq_sqrt hs.le]
      ring
    exact sub_nonneg.mp (hid.symm ▸ (by positivity : 0 ≤ u*v*(√p * √s - √q * √r)^2))
  unfold rgm
  refine (inv_anti₀ (by positivity) hm).trans ?_
  have hrec (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (u*a+v*b)⁻¹ ≤ u*a⁻¹ + v*b⁻¹ := by
    have hpos : 0 < u*a+v*b := by positivity
    field_simp
    have hid : (u*b+v*a)*(u*a+v*b) - a*b = u*v*(a-b)^2 := by
      linear_combination a*b*(u+v+1)*huv
    nlinarith [mul_nonneg (mul_pos hu hv).le (sq_nonneg (a-b))]
  exact hrec _ _ (by positivity) (by positivity)

private lemma rgm_shift_one {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < p+x) (hy : 0 < q+y) :
    rgm (p+x) (q+y) ≤ ((p/(p+x) + q/(q+y)) / 2) * rgm p q := by
  have hr : √(p/(p+x)) * √(q/(q+y)) ≤ (p/(p+x) + q/(q+y)) / 2 := by
    nlinarith [sq_nonneg (√(p/(p+x)) - √(q/(q+y))),
      Real.sq_sqrt (show 0 ≤ p/(p+x) by positivity),
      Real.sq_sqrt (show 0 ≤ q/(q+y) by positivity)]
  have heq : rgm (p+x) (q+y) = √(p/(p+x)) * √(q/(q+y)) * rgm p q := by
    rw [Real.sqrt_div hp.le, Real.sqrt_div hq.le]
    unfold rgm
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right hr (by unfold rgm; positivity)

private lemma shift_sum {p x z : ℝ} (hp : 0 < p) (hz : z < 1) (hx : x^2 ≤ z^2*p^2)
    (hz0 : 0 ≤ z) :
    p/(p+x) + p/(p-x) ≤ 2/(1-z^2) := by
  have h1 : 0 < 1-z^2 := by nlinarith
  have h2 : 0 < p^2-x^2 := by nlinarith [mul_pos h1 (sq_pos_of_pos hp)]
  have h3 : p/(p+x) + p/(p-x) = 2*p^2/(p^2-x^2) := by
    have hpx : 0 < p+x := by nlinarith
    have hmx : 0 < p-x := by nlinarith
    field_simp
    ring
  rw [h3, div_le_div_iff₀ h2 h1]
  linarith

theorem rgm_shift {p q x y z : ℝ} (hp : 0 < p) (hq : 0 < q) (hz : z < 1) (hz0 : 0 ≤ z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxp : x ≤ z*p) (hyq : y ≤ z*q) :
    rgm (p+x) (q+y) + rgm (p-x) (q-y) ≤ 2/(1-z^2) * rgm p q := by
  have hmx : 0 < p-x := by nlinarith
  have hmy : 0 < q-y := by nlinarith
  have h₁ := rgm_shift_one (x := x) (y := y) hp hq (by positivity) (by positivity)
  have h₂ := rgm_shift_one (x := -x) (y := -y) hp hq (by linarith) (by linarith)
  simp only [← sub_eq_add_neg] at h₂
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold rgm; positivity)
  have hp' := shift_sum hp hz (x := x) (by rw [← mul_pow]; gcongr) hz0
  have hq' := shift_sum hq hz (x := y) (by rw [← mul_pow]; gcongr) hz0
  linarith

noncomputable def angular (r R θ : ℝ) := rgm (R - r * sin θ) (R + r * sin θ)

theorem angular_pos {r R : ℝ} (hr : 0 < r) (hlt : r < R) (θ : ℝ) :
    0 < R - r * sin θ ∧ 0 < R + r * sin θ := by
  constructor <;> nlinarith [Real.sin_le_one θ, Real.neg_one_le_sin θ]

theorem angular_int {r R : ℝ} (hr : 0 < r) (hlt : r < R) :
    IntervalIntegrable (angular r R) volume 0 (Real.pi / 2) := by
  have hc : Continuous (angular r R) := by
    unfold angular rgm
    exact ((continuous_const.sub (continuous_const.mul Real.continuous_sin)).sqrt.mul
      (continuous_const.add (continuous_const.mul Real.continuous_sin)).sqrt).inv₀
        (fun θ => (mul_pos (Real.sqrt_pos.mpr (angular_pos hr hlt θ).1)
          (Real.sqrt_pos.mpr (angular_pos hr hlt θ).2)).ne')
  exact hc.intervalIntegrable _ _

theorem kernel_eq {r R : ℝ} (hr : 0 < r) (hlt : r < R) :
    G_axi r R = (2 / Real.pi^2) * ∫ θ in (0 : ℝ)..(Real.pi/2), angular r R θ := by
  have hR := hr.trans hlt
  have heq (θ : ℝ) : angular r R θ =
      R⁻¹ * (√(1 - r^2 / R^2 * sin θ ^ 2))⁻¹ := by
    unfold angular rgm
    rw [← Real.sqrt_mul (angular_pos hr hlt θ).1.le,
      show (R-r*sin θ)*(R+r*sin θ) = R^2 * (1 - r^2/R^2 * sin θ^2) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le, mul_inv]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, G_axi, ellipticK]
  ring

theorem kernel_convex {r R s S u v : ℝ}
    (hr : 0 < r) (hR : r < R) (hs : 0 < s) (hS : s < S)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    G_axi (u*r+v*s) (u*R+v*S) ≤ u * G_axi r R + v * G_axi s S := by
  have hpos : 0 < u*r+v*s := by positivity
  have hlt := add_lt_add (mul_lt_mul_of_pos_left hR hu) (mul_lt_mul_of_pos_left hS hv)
  rw [kernel_eq hpos hlt, kernel_eq hr hR, kernel_eq hs hS,
    mul_left_comm u, mul_left_comm v, ← mul_add, ← intervalIntegral.integral_const_mul u,
    ← intervalIntegral.integral_const_mul v,
    ← intervalIntegral.integral_add ((angular_int hr hR).const_mul u) ((angular_int hs hS).const_mul v)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply intervalIntegral.integral_mono_on (by positivity) (angular_int hpos hlt)
    (((angular_int hr hR).const_mul u).add ((angular_int hs hS).const_mul v))
  intro θ _
  obtain ⟨h1,h2⟩ := angular_pos hr hR θ
  obtain ⟨h3,h4⟩ := angular_pos hs hS θ
  unfold angular
  rw [show u*R+v*S - (u*r+v*s)*sin θ = u*(R-r*sin θ)+v*(S-s*sin θ) by ring,
      show u*R+v*S + (u*r+v*s)*sin θ = u*(R+r*sin θ)+v*(S+s*sin θ) by ring]
  exact rgm_convex h1 h2 h3 h4 hu hv huv

theorem kernel_shift {r R b t : ℝ} (ht : 0 < t) (htb : t < b) (hbr : b ≤ r) (hR : r < R) :
    G_axi (r+t) (R+t) + G_axi (r-t) (R-t) ≤
      2 / (1 - (t/b)^2) * G_axi r R := by
  have hb := ht.trans htb
  have hr := hb.trans_le hbr
  have hp : 0 < r+t := by positivity
  have hp' : r+t < R+t := by linarith
  have hm : 0 < r-t := by linarith
  have hm' : r-t < R-t := by linarith
  rw [kernel_eq hp hp', kernel_eq hm hm', kernel_eq hr hR,
    ← mul_add, mul_left_comm (2 / (1 - (t/b)^2)),
    ← intervalIntegral.integral_add (angular_int hp hp') (angular_int hm hm'),
    ← intervalIntegral.integral_const_mul (2 / (1 - (t/b)^2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply intervalIntegral.integral_mono_on (by positivity)
    ((angular_int hp hp').add (angular_int hm hm')) ((angular_int hr hR).const_mul _)
  intro θ _
  obtain ⟨h1,h2⟩ := angular_pos hr hR θ
  have hneg : 0 ≤ 1 - sin θ := sub_nonneg.mpr (Real.sin_le_one _)
  have hpos : 0 ≤ 1 + sin θ := by linarith [Real.neg_one_le_sin θ]
  have hbound (p z : ℝ) (h : b*z ≤ p) : t*z ≤ t/b*p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  unfold angular
  rw [show R+t-(r+t)*sin θ = (R-r*sin θ)+t*(1-sin θ) by ring,
      show R+t+(r+t)*sin θ = (R+r*sin θ)+t*(1+sin θ) by ring,
      show R-t-(r-t)*sin θ = (R-r*sin θ)-t*(1-sin θ) by ring,
      show R-t+(r-t)*sin θ = (R+r*sin θ)-t*(1+sin θ) by ring]
  apply rgm_shift h1 h2 ((div_lt_one hb).mpr htb) (by positivity)
    (mul_nonneg ht.le hneg) (mul_nonneg ht.le hpos)
  · exact hbound _ _ ((mul_le_mul_of_nonneg_right hbr hneg).trans (by linarith))
  · exact hbound _ _ ((mul_le_mul_of_nonneg_right hbr hpos).trans (by linarith))

theorem kernelENN_symm (r R : ℝ) : G_axiENN r R = G_axiENN R r := by
  unfold G_axiENN
  by_cases h : r = R
  · subst R; rfl
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), min_comm r R, max_comm r R]

theorem kernelENN_eq {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    G_axiENN r R = ENNReal.ofReal (G_axi r R) := by
  simp only [G_axiENN, ite_eq_right hR.ne, min_eq_left hR.le, max_eq_right hR.le, ite_eq_left hr]

theorem kernel_pos {r R : ℝ} (hr : 0 < r) (hlt : r < R) : 0 < G_axi r R := by
  have hR := hr.trans hlt
  exact mul_pos (by positivity) (ellipticK_pos (by positivity)
    ((div_lt_one (by positivity : 0 < R^2)).mpr (by nlinarith)))

theorem kernelENN_convex {r R s S u v : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hs : 0 < s) (hS : s ≤ S)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    G_axiENN (u*r+v*s) (u*R+v*S) ≤
      ENNReal.ofReal u * G_axiENN r R + ENNReal.ofReal v * G_axiENN s S := by
  rcases hR.eq_or_lt with e|hlt
  · subst R
    simp [G_axiENN, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hu).ne']
  rcases hS.eq_or_lt with e|hlt'
  · subst S
    simp [G_axiENN, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hv).ne']
  have hpos : 0 < u*r+v*s := by positivity
  have hlt'' := add_lt_add (mul_lt_mul_of_pos_left hlt hu) (mul_lt_mul_of_pos_left hlt' hv)
  rw [kernelENN_eq hpos hlt'', kernelENN_eq hr hlt, kernelENN_eq hs hlt',
    ← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul hv.le,
    ← ENNReal.ofReal_add (mul_pos hu (kernel_pos hr hlt)).le (mul_pos hv (kernel_pos hs hlt')).le]
  exact ENNReal.ofReal_le_ofReal (kernel_convex hr hlt hs hlt' hu hv huv)

theorem kernelENN_shift {r R b t : ℝ} (ht : 0 < t) (htb : t < b) (hbr : b ≤ r) (hR : r ≤ R) :
    G_axiENN (r+t) (R+t) + G_axiENN (r-t) (R-t) ≤
      ENNReal.ofReal (2 / (1 - (t/b)^2)) * G_axiENN r R := by
  have hb := ht.trans htb
  have htb' := (div_lt_one hb).mpr htb
  have hz : 0 < 1-(t/b)^2 := by nlinarith [div_pos ht hb]
  have hc : 0 < 2/(1-(t/b)^2) := by positivity
  rcases hR.eq_or_lt with e|hlt
  · subst R
    simp [G_axiENN, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  have hr := hb.trans_le hbr
  have hp : 0 < r+t := by positivity
  have hp' : r+t < R+t := by linarith
  have hm : 0 < r-t := by linarith
  have hm' : r-t < R-t := by linarith
  rw [kernelENN_eq hp hp', kernelENN_eq hm hm', kernelENN_eq hr hlt,
    ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_add (kernel_pos hp hp').le (kernel_pos hm hm').le]
  exact ENNReal.ofReal_le_ofReal (kernel_shift ht htb hbr hlt)

end AdhesionContactLaw.Radial
