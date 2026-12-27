-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.SonineWeber
public import AdhesionContactLaw.Proofs.Theorem3

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-! Evaluate the work of the actual pressure against a quadratic displacement.
The two coordinate moments come from one slice calculation and a reflection. -/

private noncomputable def modeSlice (c d : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 < 1 then
    ((3 * c + d) * p.1 ^ 2 - 2 * c + (3 * c - d) * p.2 ^ 2) /
      Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2))
  else 0

private lemma weightedSlice_integrable (c d l q : ℝ) :
    Integrable (fun p : ℝ × ℝ => (l + q * p.1 ^ 2) * modeSlice c d p)
      (volume.prod volume) := by
  let C := |3 * c + d| + |2 * c| + |3 * c - d|
  refine (integrable_inv_sqrt_unitDisk.const_mul ((|l| + |q|) * C)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    refine Measurable.mul (by fun_prop) ?_
    unfold modeSlice
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (by fun_prop) measurable_const
  · filter_upwards with p
    unfold modeSlice
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 1
    · simp only [ite_eq_left hp, Real.norm_eq_abs, div_eq_mul_inv, abs_mul,
        abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [← mul_assoc]
      have hbound (x a : ℝ) (hx : x ^ 2 ≤ 1) : |a * x ^ 2| ≤ |a| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
        exact mul_le_of_le_one_right (abs_nonneg _) hx
      have hu : p.1 ^ 2 ≤ 1 := by linarith [sq_nonneg p.2]
      have hv : p.2 ^ 2 ≤ 1 := by linarith [sq_nonneg p.1]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
      · exact (abs_add_le _ _).trans (add_le_add le_rfl (hbound _ _ hu))
      · exact (abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (hbound _ _ hu) le_rfl)) (hbound _ _ hv))
    · simp [hp]

private lemma modeSlice_integral (c d u : ℝ) :
    (∫ v : ℝ, modeSlice c d (u,v)) =
      (Set.Ioo (-1 : ℝ) 1).indicator
        (fun x => (Real.pi / 2) * (c + d) * (3 * x ^ 2 - 1)) u := by
  by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hu]
    have hu' : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    set R := Real.sqrt (1 - u ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr hu'
    have hR2 : R ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hu'.le
    let A := (3 * c + d) * u ^ 2 - 2 * c
    have heq : (fun v : ℝ => modeSlice c d (u,v)) =
        (Set.Ioo (-R) R).indicator (fun v =>
          A * (Real.sqrt (R ^ 2 - v ^ 2))⁻¹ +
          (3 * c - d) * (v ^ 2 / Real.sqrt (R ^ 2 - v ^ 2))) := by
      funext v
      have hv : u ^ 2 + v ^ 2 < 1 ↔ v ∈ Set.Ioo (-R) R := by
        rw [Set.mem_Ioo, ← abs_lt]
        constructor <;> intro h <;> nlinarith [sq_abs v, abs_nonneg v]
      simp only [modeSlice, hv]
      split_ifs with h
      · rw [Set.indicator_of_mem h, hR2, show 1 - (u ^ 2 + v ^ 2) = 1 - u ^ 2 - v ^ 2 by ring]
        dsimp only [A]
        ring
      · rw [Set.indicator_of_notMem h]
    have hi := integrableOn_inv_sqrt_semicircle hR
    have hj : IntegrableOn (fun v : ℝ => v ^ 2 / Real.sqrt (R ^ 2 - v ^ 2)) (Set.Ioo (-R) R) := by
      refine (hi.const_mul (R ^ 2)).mono' ?_ ?_
      · apply Measurable.aestronglyMeasurable
        fun_prop
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by nlinarith [hv.1, hv.2]) (by positivity)
    have hm := integral_semicircle_moments hR
    rw [heq, integral_indicator measurableSet_Ioo, integral_add (hi.const_mul A) (hj.const_mul _),
      integral_const_mul, integral_const_mul, hm.1, hm.2.2, hR2]
    dsimp only [A]
    ring
  · rw [Set.indicator_of_notMem hu]
    have hout : ∀ v : ℝ, ¬ (u ^ 2 + v ^ 2 < 1) := by
      intro v h
      apply hu
      exact abs_lt.mp (by nlinarith [sq_abs u, abs_nonneg u, sq_nonneg v])
    simp [modeSlice, hout]

private lemma weightedSlice_integral (c d l q : ℝ) :
    (∫ p : ℝ × ℝ, (l + q * p.1 ^ 2) * modeSlice c d p ∂(volume.prod volume)) =
      4 * Real.pi / 15 * (c + d) * q := by
  rw [integral_prod _ (weightedSlice_integrable c d l q)]
  let f := fun x : ℝ => (l + q * x ^ 2) * ((Real.pi / 2) * (c + d) * (3 * x ^ 2 - 1))
  have hs : ∀ u : ℝ, (∫ v : ℝ, (l + q * u ^ 2) * modeSlice c d (u,v)) =
      (Set.Ioo (-1 : ℝ) 1).indicator f u := by
    intro u
    rw [integral_const_mul, modeSlice_integral]
    by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hu, f]
  simp_rw [hs]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
  let F := fun x : ℝ => (Real.pi / 2) * (c + d) *
    (l * (x ^ 3 - x) + q * (3 * x ^ 5 / 5 - x ^ 3 / 3))
  have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x _
    have h3 := hasDerivAt_pow 3 x
    have h5 := hasDerivAt_pow 5 x
    convert (((h3.sub (hasDerivAt_id' x)).const_mul l).add
      ((((h5.const_mul 3).div_const 5).sub (h3.div_const 3)).const_mul q)).const_mul
        (Real.pi / 2 * (c + d)) using 1
    dsimp [f]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((show Continuous f by unfold f; fun_prop).intervalIntegrable _ _)]
  dsimp only [F]
  ring

private lemma diskWork (c d l q r : ℝ) :
    (∫ X : R2, (l + q * X 0 ^ 2 + r * X 1 ^ 2) *
      (3 * c * galinMuPlus X + d * galinMuMinus X)) =
      4 * Real.pi / 15 * ((c + d) * q + (c - d) * r) := by
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let F := fun p : ℝ × ℝ => (l + q * p.1 ^ 2) * modeSlice c d p
  let G := fun p : ℝ × ℝ => (0 + r * p.1 ^ 2) * modeSlice c (-d) p
  have hrew : ∀ X : R2, (l + q * X 0 ^ 2 + r * X 1 ^ 2) *
      (3 * c * galinMuPlus X + d * galinMuMinus X) =
      (fun p => F p + G (Prod.swap p)) (e X) := by
    intro X
    change _ = F (X 0, X 1) + G (X 1, X 0)
    simp only [F, G, modeSlice, galinMuPlus, galinMuMinus,
      add_comm (X 1 ^ 2) (X 0 ^ 2)]
    split_ifs <;> ring
  simp_rw [hrew]
  rw [he.integral_comp' (g := fun p => F p + G (Prod.swap p)), Measure.volume_eq_prod]
  have hF : Integrable F (volume.prod volume) := weightedSlice_integrable c d l q
  have hG : Integrable G (volume.prod volume) := weightedSlice_integrable c (-d) 0 r
  have hG' : Integrable (fun p : ℝ × ℝ => G p.swap) (volume.prod volume) := hG.swap
  rw [integral_add hF hG']
  change (∫ p, F p ∂(volume.prod volume)) + (∫ p, G p.swap ∂(volume.prod volume)) = _
  rw [integral_prod_swap G]
  unfold F G
  rw [weightedSlice_integral, weightedSlice_integral]
  ring

/-- Galin pressures have zero total load. The same calculation against a
quadratic displacement gives the pairing in Theorem 3(b), Step 5, including
the factor three in the normalization of the radial mode. -/
theorem galin_work {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (r1 r2 c d l : ℝ) :
    (∫ x : R2, galinPressure a (g * a) c d x * (l - ellipsoidProfile r1 r2 x)) =
      -(4 * Real.pi * a ^ 2 / 15) *
      (c * ((1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)) + d * ((1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹))) := by
  let b := g * a
  have hb : 0 < b := mul_pos hg ha
  let q := -(a ^ 2 / (2 * r1))
  let r := -(b ^ 2 / (2 * r2))
  let f := fun X : R2 => (l + q * X 0 ^ 2 + r * X 1 ^ 2) *
    (3 * c * galinMuPlus X + d * galinMuMinus X)
  have hrew : ∀ x : R2, galinPressure a b c d x * (l - ellipsoidProfile r1 r2 x) =
      1 / (a * b) * f (WithLp.toLp 2 ![x 0 / a, x 1 / b]) := by
    intro x
    have hx : l - ellipsoidProfile r1 r2 x = l + q * (x 0 / a) ^ 2 + r * (x 1 / b) ^ 2 := by
      unfold ellipsoidProfile q r
      rw [div_pow, div_pow]
      simp only [div_eq_mul_inv]
      field_simp [ha.ne', hb.ne']
      ring
    rw [hx]
    simp only [galinPressure, f, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  change (∫ x : R2, galinPressure a b c d x * (l - ellipsoidProfile r1 r2 x)) = _
  simp_rw [hrew]
  rw [integral_const_mul, integral_comp_diag_div_R2 ha hb f, smul_eq_mul, ← mul_assoc,
    one_div, inv_mul_cancel₀ (mul_pos ha hb).ne', one_mul]
  unfold f
  rw [diskWork]
  dsimp only [q, r, b]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem galin_zero_load {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (c d : ℝ) :
    (∫ x : R2, galinPressure a (g * a) c d x) = 0 := by
  simpa [ellipsoidProfile] using galin_work ha hg 0 0 c d 1

/-- The maximum lies away from the missing endpoint. We use the value at
the circle to construct a cutoff, so the upper bound is actually attained. -/
theorem B2_attains_max {w r1 r2 : ℝ} (hw : 0 < w) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    ∃ g₀ ∈ Set.Ioc (0 : ℝ) 1, IsMaxOn (B2_ellipsoid w r1 r2) (Set.Ioc 0 1) g₀ := by
  let B := B2_ellipsoid w r1 r2
  have hB : 0 < B 1 := by
    have hK : 0 < ellipticK (1 - (1 : ℝ) ^ 2) := ellipticK_pos (by norm_num) (by norm_num)
    unfold B B2_ellipsoid B_alpha S_alpha
    dsimp only
    positivity
  let C := 6 * Real.pi * w * r1
  have hC : 0 < C := by unfold C; positivity
  let δ := min 1 (B 1 / C)
  have hd : 0 < δ := lt_min zero_lt_one (div_pos hB hC)
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hsub : Set.Icc δ 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
    fun _ hx => ⟨hd.trans_le hx.1, hx.2⟩
  have hone : (1 : ℝ) ∈ Set.Icc δ 1 := ⟨hd1, le_rfl⟩
  obtain ⟨g₀, hg₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, hone⟩
    ((continuousOn_B2_ellipsoid (w := w) hr1 hr2).mono hsub)
  refine ⟨g₀, hsub hg₀, ?_⟩
  intro g hg
  by_cases h : δ ≤ g
  · exact hmax ⟨h, hg.2⟩
  · have hle := (not_le.mp h).le.trans (min_le_right 1 (B 1 / C))
    have hb : C * g ≤ B 1 := by rw [mul_comm]; exact (le_div_iff₀ hC).mp hle
    exact (B2_ellipsoid_le_linear hw hr1 hr2 hg.1 hg.2).trans (hb.trans (hmax hone))

end AdhesionContactLaw
