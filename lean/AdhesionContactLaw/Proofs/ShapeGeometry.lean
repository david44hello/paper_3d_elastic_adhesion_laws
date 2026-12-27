-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.PlanarTrace
public import AdhesionContactLaw.Proofs.Theorem4
public import AdhesionContactLaw.Proofs.EllipticIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

theorem ring_area {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    volume.real (openRing b a) = Real.pi * (a^2-b^2) := by
  have he : openRing b a = Metric.ball (0:R2) a \ Metric.closedBall 0 b := by
    ext x
    simp [openRing,Metric.mem_ball,Metric.mem_closedBall,and_comm]
  rw [he,measureReal_sdiff (Metric.closedBall_subset_ball hba) measurableSet_closedBall,
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball,measureReal_def,measureReal_def,
    volume_ball_R2 _ (hb.trans hba).le,volume_ball_R2 _ hb.le,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  ring

theorem ring_positive_projection {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (1/2) * ((∫ θ in (0:ℝ)..2*Real.pi,
        a * max (inner ℝ (rimPoint a θ) (rimPoint 1 θ)) 0) +
      (∫ θ in (0:ℝ)..2*Real.pi, b * max (inner ℝ (rimPoint b θ) (-rimPoint 1 θ)) 0)) =
      Real.pi*a^2 := by
  have h (r θ : ℝ) : inner ℝ (rimPoint r θ) (rimPoint 1 θ) = r := by
    simp [rimPoint,PiLp.inner_apply,Fin.sum_univ_two]
    linear_combination r * Real.cos_sq_add_sin_sq θ
  simp_rw [inner_neg_right,h,max_eq_left (hb.trans hba).le,max_eq_right (neg_nonpos.mpr hb.le)]
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

/-- Smooth dependence of all angular moments across the circular limit.
The parameter domain also includes negative m. -/
theorem smooth_moment (j n : ℕ) : ContDiffOn ℝ n (M_int j) (Iio 1) := by
  let k := Icc (0:ℝ) (2*Real.pi)
  let s := Ioc (0:ℝ) (2*Real.pi)
  let f := fun m θ : ℝ => cos (2*θ)^j / √(1-m*cos θ^2)
  have hd (p : ℝ × ℝ) (hp : p ∈ Iio 1 ×ˢ k) : 0 < 1-p.1*cos p.2^2 := by
    have hl : p.1 < 1 := hp.1
    by_cases hm : 0 ≤ p.1
    · exact one_sub_m_cos_sq_pos hm hl p.2
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_le.mp hm).le (sq_nonneg (cos p.2))]
  have hf : ContDiffOn ℝ n f.uncurry (Iio 1 ×ˢ k) := by
    change ContDiffOn ℝ n (fun p : ℝ × ℝ => cos (2*p.2)^j / √(1-p.1*cos p.2^2)) _
    exact ContDiffOn.div (by fun_prop)
      (ContDiffOn.sqrt (by fun_prop) (fun p hp => (hd p hp).ne'))
      (fun p hp => (Real.sqrt_pos.mpr (hd p hp)).ne')
  have hi : ContDiffOn ℝ n (fun m => ∫ θ in s, f m θ) (Iio 1) :=
    ContDiffOn.parametric_integral (f := f) (n := n) isOpen_Iio isCompact_Icc Ioc_subset_Icc_self
      hf (by unfold s; finiteness)
  refine hi.congr fun m _ => ?_
  rw [M_int,intervalIntegral.integral_of_le (by positivity)]

end AdhesionContactLaw
