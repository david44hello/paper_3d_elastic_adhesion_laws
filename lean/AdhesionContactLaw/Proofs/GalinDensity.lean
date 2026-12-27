-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinChord
public import AdhesionContactLaw.Proofs.Theorem5

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

namespace Galin

noncomputable def baseDensity (z : ℝ) : ℝ := if z < 1 then (√(1-z))⁻¹ else 0

noncomputable def coords (a b : ℝ) (x : R2) : R2 :=
  WithLp.toLp 2 ![x 0/a,x 1/b]

theorem coords_sq (a b : ℝ) (x : R2) :
    ‖coords a b x‖^2 = (x 0/a)^2+(x 1/b)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two,coords,Real.norm_eq_abs]

theorem base_moment {p : ℝ} (hp : 0 < p) (hp' : p < 2) :
    (∫ z in Ioi (0:ℝ), ‖baseDensity z‖^p) = 1/(1-p/2) := by
  let r := -(p/2)
  have hr : -1 < r := by unfold r; linarith
  have he (z : ℝ) : ‖baseDensity z‖ ^ p =
      (Iio (1:ℝ)).indicator (fun s => (1-s)^r) z := by
    by_cases hz : z < 1
    · have h := sub_pos.mpr hz
      rw [Set.indicator_of_mem (show z ∈ Iio (1:ℝ) from hz),baseDensity,ite_eq_left hz,
        Real.norm_of_nonneg (by positivity),Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul h.le]
      rw [show r = -((1/2:ℝ)*p) by unfold r;ring,Real.rpow_neg h.le]
    · simp [baseDensity,hz,Real.zero_rpow hp.ne']
  simp_rw [he]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left (fun z => z^r) 1, sub_self,sub_zero,
    integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith : r + 1 ≠ 0)]
  unfold r
  ring

theorem base_memLp {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : ENNReal} (hp : 0 < p.toReal) (hp' : p.toReal < 2) :
    MemLp (fun x : R2 => baseDensity (‖coords a b x‖^2)) p volume := by
  have hm : Measurable (fun x : R2 => baseDensity (‖coords a b x‖^2)) := by
    simp_rw [coords_sq]
    unfold baseDensity
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have h0 : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have h1 : p ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hp).2.ne
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable h0 h1]
  by_contra h
  have hz := integral_undef h
  have hi := integral_comp_diag_div_R2 ha hb (fun X : R2 => ‖baseDensity (‖X‖^2)‖^p.toReal)
  rw [integral_radial_sq_R2 (fun s => ‖baseDensity s‖^p.toReal),base_moment hp hp', smul_eq_mul] at hi
  have hpos : 0 < 1-p.toReal/2 := by linarith
  exact (ne_of_gt (by positivity : 0 < a*b*(Real.pi*(1/(1-p.toReal/2))))) (hi.symm.trans hz)

theorem load_meas (a b l c d : ℝ) : Measurable (load a b l c d) := by
  unfold load disk
  refine measurable_const.mul ?_
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

theorem load_memLp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l c d : ℝ)
    {p : ENNReal} (hp : 0 < p.toReal) (hp' : p.toReal < 2) :
    MemLp (load a b l c d) p volume := by
  let C := |l|+3*|c|+|d|
  refine ((base_memLp ha hb hp hp').const_mul (1/(a*b)*C)).mono'
    (load_meas a b l c d).aestronglyMeasurable ?_
  filter_upwards with x
  rw [coords_sq,load,disk,baseDensity]
  set X := x 0/a
  set Y := x 1/b
  by_cases h : X^2+Y^2 < 1
  · rw [ite_eq_left h,ite_eq_left h,norm_mul,Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_assoc (1/(a*b)) C]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₁ : |X^2+Y^2-2/3| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg X,sq_nonneg Y]
    have h₂ : |X^2-Y^2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg X,sq_nonneg Y]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add le_rfl ?_)) ?_)
    · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      exact mul_le_of_le_one_right (by positivity) h₁
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h₂
  · simp [h]

theorem load_four_thirds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l c d : ℝ) :
    MemLp (load a b l c d) (4/3) volume :=
  load_memLp ha hb l c d (by norm_num) (by norm_num)

end Galin
end AdhesionContactLaw
