-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinDensity

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

theorem ellipsoid_coarea {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ x, f (ellipsoidProfile r s x)) = 2*Real.pi*√(r*s) * ∫ z in Ioi (0:ℝ), f z := by
  let a := √(2*r)
  let b := √(2*s)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he (x : R2) : ellipsoidProfile r s x = ‖Galin.coords a b x‖^2 := by
    rw [Galin.coords_sq,div_pow,div_pow,show a^2=2*r from Real.sq_sqrt (by positivity),
      show b^2=2*s from Real.sq_sqrt (by positivity)]
    rfl
  have hm : a*b=2*√(r*s) := by
    unfold a b
    rw [← Real.sqrt_mul (by positivity),show 2*r*(2*s) = 2^2*(r*s) by ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  have hi := integral_comp_diag_div_R2 ha hb (fun q => f (‖q‖^2))
  rw [smul_eq_mul,hm,integral_radial_sq_R2 f] at hi
  simp_rw [he]
  exact hi.trans (by ring)

/-- The nonzero integral of a fixed reference indicator prevents any
appeal to the zero default of the real integral for divergent functions. -/
private theorem regularize {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g q : X → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ q x)
    (hi : Integrable q μ) (hp : 0 < ∫ x, q x ∂μ) :
    Integrable g μ ↔ 0 < ∫ x, |g x|+q x ∂μ := by
  constructor
  · intro h
    refine hp.trans_le (integral_mono hi (h.abs.add hi) ?_)
    intro x
    exact le_add_of_nonneg_left (abs_nonneg _)
  · intro h
    have hf : Integrable (fun x => |g x|+q x) μ := by
      by_contra hx
      exact h.ne' (integral_undef hx)
    apply hf.mono' hg.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact le_add_of_nonneg_right (hn _)

theorem ellipsoid_integrable_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun x => f (ellipsoidProfile r s x)) volume ↔
      IntegrableOn f (Ioi 0) volume := by
  let q := (Iic (1:ℝ)).indicator (fun _ => (1:ℝ))
  have hq (x : ℝ) : 0 ≤ q x := by unfold q; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hv : 0 < ∫ x in Ioi (0:ℝ), q x := by
    unfold q
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioi_inter_Iic,setIntegral_const]
    simp [measureReal_def]
  have hp : 0 < ∫ x, q (ellipsoidProfile r s x) := by
    rw [ellipsoid_coarea hr hs]
    positivity
  have hm : Measurable (ellipsoidProfile r s) := by unfold ellipsoidProfile; fun_prop
  have hi : Integrable (fun x => q (ellipsoidProfile r s x)) volume := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hj : Integrable q (volume.restrict (Ioi 0)) := by
    by_contra hn
    exact hv.ne' (integral_undef hn)
  change Integrable (f ∘ ellipsoidProfile r s) volume ↔ _
  rw [regularize (hf.comp hm) (fun x => hq (ellipsoidProfile r s x)) hi hp,IntegrableOn,
    regularize hf hq hj hv]
  simp only [Function.comp_apply]
  rw [ellipsoid_coarea hr hs (fun z => |f z|+q z)]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- Rigid pull-off for ellipsoids. Only the half-line integrability is
assumed. The bound on the potential is used at the realized gap. -/
theorem thm_5b_rigid {r s d w : ℝ} (hr : 0 < r) (hs : 0 < s) {φ : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ φ (t-d))
    (hlim : Tendsto φ atTop (𝓝 0))
    (hi : IntegrableOn (fun t => deriv φ (t-d)) (Ioi 0) volume)
    (hmin : -w ≤ φ (-d)) :
    let F := ∫ x, deriv φ (ellipsoidProfile r s x - d)
    Integrable (fun x => deriv φ (ellipsoidProfile r s x - d)) volume ∧
    F = 2*Real.pi*√(r*s)*(-φ (-d)) ∧ F ≤ 2*Real.pi*w*√(r*s) ∧
    (F = 2*Real.pi*w*√(r*s) ↔ φ (-d) = -w) := by
  intro F
  have he (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun z => φ (z-d)) (deriv φ (t-d)) t := by
    simpa [Function.comp_def] using (hd t ht).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const d)
  have ht : Tendsto (fun t => φ (t-d)) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_add_const_right atTop (-d) tendsto_id)
  have hint : (∫ t in Ioi (0:ℝ), deriv φ (t-d)) = -φ (-d) := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto
      (he 0 le_rfl).continuousAt.continuousWithinAt (fun t h => he t (le_of_lt h)) hi ht
  have hv : F = 2*Real.pi*√(r*s)*(-φ (-d)) := by
    unfold F
    rw [ellipsoid_coarea hr hs (fun t => deriv φ (t-d)),hint]
  refine ⟨(ellipsoid_integrable_iff hr hs (f := fun t => deriv φ (t-d))
    ((measurable_deriv φ).comp (by fun_prop))).mpr hi,hv,?_,?_⟩
  · rw [hv,mul_right_comm (2*Real.pi) w]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hv,mul_right_comm (2*Real.pi) w,
      mul_right_inj' (by positivity : 2*Real.pi*√(r*s) ≠ 0)]
    constructor <;> intro heq <;> linarith

end AdhesionContactLaw.Paper
