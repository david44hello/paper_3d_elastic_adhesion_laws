-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified since the earlier Apache-licensed version listed in NOTICE.
module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.EllipticIntegrals
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-! ### Unconditional Theorem 2(c) Step 4: Annular Capacity Monotonicity via $T_\lambda(r) = \sqrt{r^2 + \lambda}$ -/

/-- `K(m) - E(m)` is monotone increasing on `[0, 1)`. -/
lemma ellipticK_sub_E_mono {m1 m2 : ℝ} (hm1 : 0 ≤ m1) (hle : m1 ≤ m2) (hm2 : m2 < 1) :
    ellipticK m1 - ellipticE m1 ≤ ellipticK m2 - ellipticE m2 := by
  have hm1_lt : m1 < 1 := lt_of_le_of_lt hle hm2
  unfold ellipticK ellipticE
  have hc1E : Continuous (fun θ : ℝ => Real.sqrt (1 - m1 * Real.sin θ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  have hc1K : Continuous (fun θ : ℝ => (Real.sqrt (1 - m1 * Real.sin θ ^ 2))⁻¹) :=
    hc1E.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm1 hm1_lt θ)))
  have hc2E : Continuous (fun θ : ℝ => Real.sqrt (1 - m2 * Real.sin θ ^ 2)) :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  have hc2K : Continuous (fun θ : ℝ => (Real.sqrt (1 - m2 * Real.sin θ ^ 2))⁻¹) :=
    hc2E.inv₀ (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos (le_trans hm1 hle) hm2 θ)))
  rw [← intervalIntegral.integral_sub (hc1K.intervalIntegrable _ _) (hc1E.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub (hc2K.intervalIntegrable _ _) (hc2E.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    ((hc1K.sub hc1E).intervalIntegrable _ _) ((hc2K.sub hc2E).intervalIntegrable _ _)
  intro θ _
  have hu2 : 0 < 1 - m2 * Real.sin θ ^ 2 := one_sub_m_sin_sq_pos (le_trans hm1 hle) hm2 θ
  have hle_u : 1 - m2 * Real.sin θ ^ 2 ≤ 1 - m1 * Real.sin θ ^ 2 := by
    nlinarith [sq_nonneg (Real.sin θ)]
  have hsq : Real.sqrt (1 - m2 * Real.sin θ ^ 2) ≤ Real.sqrt (1 - m1 * Real.sin θ ^ 2) :=
    Real.sqrt_le_sqrt hle_u
  have hinv : (Real.sqrt (1 - m1 * Real.sin θ ^ 2))⁻¹ ≤ (Real.sqrt (1 - m2 * Real.sin θ ^ 2))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hu2) hsq
  dsimp only [Pi.sub_apply]
  linarith

/-- Uniform lower bound `π / 2 ≤ ellipticK m` for `m ∈ [0, 1)`. -/
lemma pi_div_two_le_ellipticK {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    Real.pi / 2 ≤ ellipticK m := by
  rw [← ellipticK_zero]
  unfold ellipticK
  have hc : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
    (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm0 hm1 θ)))
  apply intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (by simp) (hc.intervalIntegrable _ _)
  intro θ _
  simp only [zero_mul, sub_zero, Real.sqrt_one, inv_one]
  have hs : 0 < Real.sqrt (1 - m * Real.sin θ ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm0 hm1 θ)
  have hle1 : Real.sqrt (1 - m * Real.sin θ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (Real.sin θ)])
  exact (one_le_inv₀ hs).mpr hle1

/-- Elementary upper bound `ellipticK m ≤ (π / 2) * (Real.sqrt (1 - m))⁻¹` for `m ∈ [0, 1)`. -/
lemma ellipticK_le_pi_div_two_mul_inv_sqrt {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ellipticK m ≤ (Real.pi / 2) * (Real.sqrt (1 - m))⁻¹ := by
  unfold ellipticK
  have hc : Continuous (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) :=
    (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
      (fun θ => ne_of_gt (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hm0 hm1 θ)))
  have hconst : (Real.pi / 2) * (Real.sqrt (1 - m))⁻¹ =
      ∫ _ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - m))⁻¹ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hconst]
  apply intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (hc.intervalIntegrable _ _) intervalIntegrable_const
  intro θ _
  have h1m : 0 < 1 - m := by linarith
  have hge : 1 - m ≤ 1 - m * Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_le_one θ]
  exact inv_anti₀ (Real.sqrt_pos.mpr h1m) (Real.sqrt_le_sqrt hge)

/-- Joint measurability of the symmetric ring kernel `G_axiENN : ℝ × ℝ → ENNReal`. -/
lemma measurable_G_axiENN : Measurable (Function.uncurry G_axiENN) := by
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  let U : Set (ℝ × ℝ) := {p | 0 < min p.1 p.2}
  have hD_meas : MeasurableSet D := isClosed_diagonal.measurableSet
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_fst.min continuous_snd)
  have hDU_open : IsOpen (Dᶜ ∩ U) := isClosed_diagonal.isOpen_compl.inter hU_open
  let f : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal (G_axi (min p.1 p.2) (max p.1 p.2))
  have hcont_on : ContinuousOn f (Dᶜ ∩ U) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    unfold G_axi
    have hmax_pos : ∀ p ∈ Dᶜ ∩ U, 0 < max p.1 p.2 := fun p hp =>
      lt_of_lt_of_le hp.2 min_le_max
    have hm_in : ∀ p ∈ Dᶜ ∩ U, (min p.1 p.2) ^ 2 / (max p.1 p.2) ^ 2 ∈ Set.Ico (0 : ℝ) 1 := by
      intro p hp
      have hmin_pos : 0 < min p.1 p.2 := hp.2
      have hlt : min p.1 p.2 < max p.1 p.2 := by
        rcases lt_or_gt_of_ne hp.1 with h | h
        · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      have hmax_p : 0 < max p.1 p.2 := lt_trans hmin_pos hlt
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (sq_pos_of_pos hmax_p)]
      nlinarith
    have hc_pref : ContinuousOn (fun p : ℝ × ℝ => 2 / (Real.pi ^ 2 * max p.1 p.2)) (Dᶜ ∩ U) :=
      continuousOn_const.div
        (continuousOn_const.mul (continuous_fst.max continuous_snd).continuousOn)
        (fun p hp => by positivity [hmax_pos p hp])
    have hc_ratio : ContinuousOn
        (fun p : ℝ × ℝ => (min p.1 p.2) ^ 2 / (max p.1 p.2) ^ 2) (Dᶜ ∩ U) :=
      ((continuous_fst.min continuous_snd).pow 2).continuousOn.div
        (((continuous_fst.max continuous_snd).pow 2).continuousOn)
        (fun p hp => pow_ne_zero 2 (ne_of_gt (hmax_pos p hp)))
    exact hc_pref.mul (continuousOn_elliptic_M.1.comp hc_ratio hm_in)
  have hind_meas : Measurable ((Dᶜ ∩ U).indicator f) := by
    apply measurable_of_isOpen
    intro V hV
    have hpre : (Dᶜ ∩ U).indicator f ⁻¹' V =
        ((Dᶜ ∩ U) ∩ f ⁻¹' V) ∪ ((Dᶜ ∩ U)ᶜ ∩ {p : ℝ × ℝ | (0 : ENNReal) ∈ V}) := by
      ext p
      by_cases hp : p ∈ Dᶜ ∩ U
      · simp only [Set.mem_preimage, Set.indicator_of_mem hp, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, Set.mem_ofPred_eq, hp, true_and, not_true_eq_false, false_and, or_false]
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hp, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, Set.mem_ofPred_eq, hp, false_and, not_false_eq_true, true_and, false_or]
    rw [hpre]
    refine MeasurableSet.union (hcont_on.isOpen_inter_preimage hDU_open hV).measurableSet ?_
    refine hDU_open.measurableSet.compl.inter ?_
    by_cases h0 : (0 : ENNReal) ∈ V
    · simp [h0]
    · simp [h0]
  have heq : Function.uncurry G_axiENN =
      Set.piecewise D (fun _ => (⊤ : ENNReal)) ((Dᶜ ∩ U).indicator f) := by
    ext ⟨r1, r2⟩
    by_cases h12 : r1 = r2
    · simp [Function.uncurry, G_axiENN, Set.piecewise, D, h12]
    · by_cases hpos : 0 < min r1 r2
      · have hmem : (r1, r2) ∈ Dᶜ ∩ U := ⟨h12, hpos⟩
        simp [Function.uncurry, G_axiENN, Set.piecewise, D, h12, hpos, Set.indicator_of_mem hmem, f]
      · have hnot : (r1, r2) ∉ Dᶜ ∩ U := fun h => hpos h.2
        simp [Function.uncurry, G_axiENN, Set.piecewise, D, h12, hpos, Set.indicator_of_notMem hnot]
  rw [heq]
  exact Measurable.piecewise hD_meas measurable_const hind_meas

/-- Exact derivative of the ring-kernel flow `s ↦ G_axi (√(r_min² + s)) (√(r_max² + s))`
at every `s ≥ 0`, extending `theorem_2c_ring_kernel_deriv` from `s = 0` to `[0, ∞)`. -/
lemma G_axi_flow_hasDerivAt {r_min r_max s : ℝ}
    (hmin : 0 < r_min) (hlt : r_min < r_max) (hs : 0 ≤ s) :
    let r1 := Real.sqrt (r_min ^ 2 + s)
    let r2 := Real.sqrt (r_max ^ 2 + s)
    let m := (r_min ^ 2 + s) / (r_max ^ 2 + s)
    HasDerivAt (fun t : ℝ => G_axi (Real.sqrt (r_min ^ 2 + t)) (Real.sqrt (r_max ^ 2 + t)))
      ((ellipticE m - ellipticK m) / (Real.pi ^ 2 * r2 * r1 ^ 2)) s := by
  intro r1 r2 m
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by positivity)
  have hr1_lt_r2 : r1 < r2 := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hr1_sq : r1 ^ 2 = r_min ^ 2 + s := Real.sq_sqrt (by positivity)
  have hr2_sq : r2 ^ 2 = r_max ^ 2 + s := Real.sq_sqrt (by positivity)
  have hm_eq : r1 ^ 2 / r2 ^ 2 = m := by rw [hr1_sq, hr2_sq]
  have hbase := (theorem_2c_ring_kernel_deriv hr1_pos hr1_lt_r2).1
  rw [hm_eq] at hbase
  have hbase' : HasDerivAt
      (fun lam : ℝ => G_axi (Real.sqrt (r1 ^ 2 + lam)) (Real.sqrt (r2 ^ 2 + lam)))
      ((ellipticE m - ellipticK m) / (Real.pi ^ 2 * r2 * r1 ^ 2)) (s - s) := by
    rwa [sub_self]
  have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have hcomp := HasDerivAt.comp
    (h₂ := fun lam : ℝ => G_axi (Real.sqrt (r1 ^ 2 + lam)) (Real.sqrt (r2 ^ 2 + lam)))
    (h := fun t : ℝ => t - s) s hbase' hshift
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_def]
  rw [hr1_sq, hr2_sq]
  congr 2 <;> ring

/-- **Uniform Quantitative Decrease of `G_axi` under $T_\lambda(r) = \sqrt{r^2 + \lambda}$:**
For any annulus `[b, a]` (`0 < b < a`), any shift `λ > 0`, and any distinct radii
`r_min, r_max ∈ [b, a]` (`r_min < r_max`), the ring kernel drops by at least the uniform
positive constant `λ * (K(b²/a²) - E(b²/a²)) / (π² (a² + λ) √(a² + λ)) > 0`. -/
theorem G_axi_flow_uniform_decrease {b a lam r_min r_max : ℝ}
    (hb : 0 < b) (hba : b < a) (hlam : 0 < lam)
    (hmin_ge : b ≤ r_min) (hlt : r_min < r_max) (hmax_le : r_max ≤ a) :
    let c := (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
      (Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam))
    G_axi (Real.sqrt (r_min ^ 2 + lam)) (Real.sqrt (r_max ^ 2 + lam)) + lam * c ≤
      G_axi r_min r_max := by
  intro c
  have hrmin_pos : 0 < r_min := lt_of_lt_of_le hb hmin_ge
  have hrmax_pos : 0 < r_max := lt_trans hrmin_pos hlt
  have ha_pos : 0 < a := lt_trans hb hba
  let f : ℝ → ℝ := fun t => G_axi (Real.sqrt (r_min ^ 2 + t)) (Real.sqrt (r_max ^ 2 + t))
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) lam,
      HasDerivAt f
        ((ellipticE ((r_min ^ 2 + s) / (r_max ^ 2 + s)) -
          ellipticK ((r_min ^ 2 + s) / (r_max ^ 2 + s))) /
          (Real.pi ^ 2 * Real.sqrt (r_max ^ 2 + s) * (Real.sqrt (r_min ^ 2 + s)) ^ 2)) s :=
    fun s hs => G_axi_flow_hasDerivAt hrmin_pos hlt hs.1
  have hf_cont : ContinuousOn f (Set.Icc 0 lam) :=
    fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope f _ hlam hf_cont
    (fun s hs => hf_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
  rcases hmvt with ⟨s, hs, hslope⟩
  have hs0 : 0 < s := hs.1
  have hslam : s < lam := hs.2
  have hm0_pos : 0 < b ^ 2 / a ^ 2 := div_pos (sq_pos_of_pos hb) (sq_pos_of_pos ha_pos)
  have hm0_lt1 : b ^ 2 / a ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos ha_pos)]; nlinarith
  set ms := (r_min ^ 2 + s) / (r_max ^ 2 + s)
  have hms_ge : b ^ 2 / a ^ 2 ≤ ms := by
    dsimp only [ms]
    rw [div_le_div_iff₀ (sq_pos_of_pos ha_pos) (by positivity)]
    have h1 : b ^ 2 * r_max ^ 2 ≤ a ^ 2 * r_min ^ 2 := by
      calc b ^ 2 * r_max ^ 2 ≤ b ^ 2 * a ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg b)
        _ = a ^ 2 * b ^ 2 := by ring
        _ ≤ a ^ 2 * r_min ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg a)
    have h2 : b ^ 2 * s ≤ a ^ 2 * s := mul_le_mul_of_nonneg_right (by nlinarith) (le_of_lt hs0)
    linarith
  have hms_lt1 : ms < 1 := by
    dsimp only [ms]
    rw [div_lt_one (by positivity)]
    nlinarith
  have hKE_ge : ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2) ≤
      ellipticK ms - ellipticE ms :=
    ellipticK_sub_E_mono (le_of_lt hm0_pos) hms_ge hms_lt1
  have hKE0_pos : 0 < ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2) :=
    sub_pos.mpr (ellipticE_lt_ellipticK hm0_pos hm0_lt1)
  have hden_pos : 0 < Real.pi ^ 2 * Real.sqrt (r_max ^ 2 + s) * (Real.sqrt (r_min ^ 2 + s)) ^ 2 := by
    have : 0 < Real.sqrt (r_max ^ 2 + s) := Real.sqrt_pos.mpr (by positivity)
    have : 0 < Real.sqrt (r_min ^ 2 + s) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hden_le : Real.pi ^ 2 * Real.sqrt (r_max ^ 2 + s) * (Real.sqrt (r_min ^ 2 + s)) ^ 2 ≤
      Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam) := by
    rw [Real.sq_sqrt (by positivity)]
    have hr1_le : r_min ^ 2 + s ≤ a ^ 2 + lam := by nlinarith
    have hr2_le : Real.sqrt (r_max ^ 2 + s) ≤ Real.sqrt (a ^ 2 + lam) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hsq_nn : 0 ≤ Real.sqrt (r_max ^ 2 + s) := Real.sqrt_nonneg _
    have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    calc Real.pi ^ 2 * Real.sqrt (r_max ^ 2 + s) * (r_min ^ 2 + s)
        ≤ Real.pi ^ 2 * Real.sqrt (a ^ 2 + lam) * (a ^ 2 + lam) := by
          nlinarith [mul_le_mul hr2_le hr1_le (by positivity) (Real.sqrt_nonneg (a ^ 2 + lam))]
      _ = Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam) := by ring
  have hfrac_le : c ≤ (ellipticK ms - ellipticE ms) /
      (Real.pi ^ 2 * Real.sqrt (r_max ^ 2 + s) * (Real.sqrt (r_min ^ 2 + s)) ^ 2) := by
    dsimp only [c]
    have h1 : (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
        (Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam)) ≤
        (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
        (Real.pi ^ 2 * Real.sqrt (r_max ^ 2 + s) * (Real.sqrt (r_min ^ 2 + s)) ^ 2) :=
      div_le_div_of_nonneg_left (le_of_lt hKE0_pos) hden_pos hden_le
    exact le_trans h1 (div_le_div_of_nonneg_right hKE_ge (le_of_lt hden_pos))
  have hf0 : f 0 = G_axi r_min r_max := by
    dsimp only [f]
    rw [add_zero, add_zero, Real.sqrt_sq (le_of_lt hrmin_pos), Real.sqrt_sq (le_of_lt hrmax_pos)]
  have hflam : f lam = G_axi (Real.sqrt (r_min ^ 2 + lam)) (Real.sqrt (r_max ^ 2 + lam)) := rfl
  rw [sub_zero, hf0, hflam] at hslope
  have hneg : (G_axi (Real.sqrt (r_min ^ 2 + lam)) (Real.sqrt (r_max ^ 2 + lam)) -
      G_axi r_min r_max) / lam ≤ -c := by
    rw [← hslope]
    have : (ellipticE ms - ellipticK ms) /
        (Real.pi ^ 2 * Real.sqrt (r_max ^ 2 + s) * (Real.sqrt (r_min ^ 2 + s)) ^ 2) =
        -((ellipticK ms - ellipticE ms) /
        (Real.pi ^ 2 * Real.sqrt (r_max ^ 2 + s) * (Real.sqrt (r_min ^ 2 + s)) ^ 2)) := by ring
    rw [this]; linarith
  have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt hlam)
  rw [mul_div_cancel₀ _ (ne_of_gt hlam)] at hmul
  linarith

/-- Pointwise `ENNReal` quantitative decrease on `[b, a] × [b, a]` (including on the diagonal!). -/
lemma G_axiENN_flow_uniform_decrease {b a lam r1 r2 : ℝ}
    (hb : 0 < b) (hba : b < a) (hlam : 0 < lam)
    (hr1 : r1 ∈ Set.Icc b a) (hr2 : r2 ∈ Set.Icc b a) :
    let c := (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
      (Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam))
    G_axiENN (Real.sqrt (r1 ^ 2 + lam)) (Real.sqrt (r2 ^ 2 + lam)) +
      ENNReal.ofReal (lam * c) ≤ G_axiENN r1 r2 := by
  intro c
  by_cases h12 : r1 = r2
  · subst h12
    simp [G_axiENN]
  · have hr1_pos : 0 < r1 := lt_of_lt_of_le hb hr1.1
    have hr2_pos : 0 < r2 := lt_of_lt_of_le hb hr2.1
    have hmin_ge : b ≤ min r1 r2 := le_min hr1.1 hr2.1
    have hmax_le : max r1 r2 ≤ a := max_le hr1.2 hr2.2
    have hmin_lt_max : min r1 r2 < max r1 r2 := by
      rcases lt_or_gt_of_ne h12 with h | h
      · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
    have hT_mono : ∀ x y : ℝ, 0 ≤ x → x < y → Real.sqrt (x ^ 2 + lam) < Real.sqrt (y ^ 2 + lam) :=
      fun x y hx hxy => Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hT_ne : Real.sqrt (r1 ^ 2 + lam) ≠ Real.sqrt (r2 ^ 2 + lam) := by
      rcases lt_or_gt_of_ne h12 with h | h
      · exact ne_of_lt (hT_mono r1 r2 (le_of_lt hr1_pos) h)
      · exact ne_of_gt (hT_mono r2 r1 (le_of_lt hr2_pos) h)
    have hT_min : min (Real.sqrt (r1 ^ 2 + lam)) (Real.sqrt (r2 ^ 2 + lam)) =
        Real.sqrt ((min r1 r2) ^ 2 + lam) := by
      rcases le_total r1 r2 with h | h
      · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt (by nlinarith))]
      · rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt (by nlinarith))]
    have hT_max : max (Real.sqrt (r1 ^ 2 + lam)) (Real.sqrt (r2 ^ 2 + lam)) =
        Real.sqrt ((max r1 r2) ^ 2 + lam) := by
      rcases le_total r1 r2 with h | h
      · rw [max_eq_right h, max_eq_right (Real.sqrt_le_sqrt (by nlinarith))]
      · rw [max_eq_left h, max_eq_left (Real.sqrt_le_sqrt (by nlinarith))]
    have hmin_pos : 0 < min r1 r2 := lt_of_lt_of_le hb hmin_ge
    have hT_sq_pos : 0 < Real.sqrt ((min r1 r2) ^ 2 + lam) := Real.sqrt_pos.mpr (by positivity)
    unfold G_axiENN
    rw [hT_min, hT_max]
    simp only [hT_ne, hT_sq_pos, h12, hmin_pos, ↓reduceIte]
    have hdec := G_axi_flow_uniform_decrease hb hba hlam hmin_ge hmin_lt_max hmax_le
    have hG_nn : 0 ≤ G_axi (Real.sqrt ((min r1 r2) ^ 2 + lam)) (Real.sqrt ((max r1 r2) ^ 2 + lam)) := by
      unfold G_axi
      have h1 : 0 < Real.sqrt ((max r1 r2) ^ 2 + lam) := Real.sqrt_pos.mpr (by positivity)
      have hm_lt1 : (Real.sqrt ((min r1 r2) ^ 2 + lam)) ^ 2 / (Real.sqrt ((max r1 r2) ^ 2 + lam)) ^ 2 < 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
        nlinarith
      exact mul_nonneg (by positivity) (le_of_lt (ellipticK_pos (by positivity) hm_lt1))
    have hc_nn : 0 ≤ lam * c := by
      dsimp only [c]
      have ha_pos : 0 < a := lt_trans hb hba
      have hm0_pos : 0 < b ^ 2 / a ^ 2 := div_pos (sq_pos_of_pos hb) (sq_pos_of_pos ha_pos)
      have hm0_lt1 : b ^ 2 / a ^ 2 < 1 := by rw [div_lt_one (sq_pos_of_pos ha_pos)]; nlinarith
      have hKE : 0 < ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2) :=
        sub_pos.mpr (ellipticE_lt_ellipticK hm0_pos hm0_lt1)
      have hsq : 0 < Real.sqrt (a ^ 2 + lam) := Real.sqrt_pos.mpr (by positivity)
      positivity
    rw [← ENNReal.ofReal_add hG_nn hc_nn]
    exact ENNReal.ofReal_le_ofReal hdec

/-- Pushforward energy decrease under $T_\lambda(r) = \sqrt{r^2 + \lambda}$ for any probability
measure supported on `[b, a]`. -/
theorem ringEnergyENN_map_flow_le {b a lam : ℝ} (hb : 0 < b) (hba : b < a) (hlam : 0 < lam)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc b a)ᶜ = 0) :
    let T : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 + lam)
    let c := (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
      (Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam))
    ringEnergyENN (μ.map T) + ENNReal.ofReal (lam * c) ≤ ringEnergyENN μ := by
  intro T c
  have hT_meas : Measurable T :=
    (Continuous.sqrt ((continuous_id.pow 2).add continuous_const)).measurable
  -- Rewrite ringEnergyENN (μ.map T) as double integral over μ
  have hmap : ringEnergyENN (μ.map T) = ∫⁻ r1, ∫⁻ r2, G_axiENN (T r1) (T r2) ∂μ ∂μ := by
    unfold ringEnergyENN
    have hinner : ∀ y1 : ℝ, ∫⁻ y2, G_axiENN y1 y2 ∂(μ.map T) = ∫⁻ r2, G_axiENN y1 (T r2) ∂μ := by
      intro y1
      exact lintegral_map (measurable_G_axiENN.comp (measurable_const.prodMk measurable_id)) hT_meas
    simp_rw [hinner]
    have houter_meas : Measurable (fun y1 : ℝ => ∫⁻ r2, G_axiENN y1 (T r2) ∂μ) :=
      (measurable_G_axiENN.comp (measurable_fst.prodMk (hT_meas.comp measurable_snd))).lintegral_prod_right'
    exact lintegral_map houter_meas hT_meas
  rw [hmap]
  have hae : ∀ᵐ r1 ∂μ, r1 ∈ Set.Icc b a := by
    rw [ae_iff]; exact hsupp
  have hconst_int : ∫⁻ _ : ℝ, ENNReal.ofReal (lam * c) ∂μ = ENNReal.ofReal (lam * c) := by
    rw [lintegral_const, measure_univ, mul_one]
  calc
    (∫⁻ r1, ∫⁻ r2, G_axiENN (T r1) (T r2) ∂μ ∂μ) + ENNReal.ofReal (lam * c)
        = ∫⁻ r1, ((∫⁻ r2, G_axiENN (T r1) (T r2) ∂μ) + ENNReal.ofReal (lam * c)) ∂μ := by
          rw [lintegral_add_right _ measurable_const, hconst_int]
    _ = ∫⁻ r1, (∫⁻ r2, (G_axiENN (T r1) (T r2) + ENNReal.ofReal (lam * c)) ∂μ) ∂μ := by
          congr 1; ext r1
          rw [lintegral_add_right _ measurable_const, hconst_int]
    _ ≤ ∫⁻ r1, ∫⁻ r2, G_axiENN r1 r2 ∂μ ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hae] with r1 hr1
          apply lintegral_mono_ae
          filter_upwards [hae] with r2 hr2
          exact G_axiENN_flow_uniform_decrease hb hba hlam hr1 hr2

/-- **Quantitative Variational Monotonicity of `K_ringInvENN`:**
Under the area-preserving outward map $T_\lambda(r) = \sqrt{r^2 + \lambda}$ ($\lambda > 0$),
$$K_{\mathrm{ringInv}}(\sqrt{b^2+\lambda}, \sqrt{a^2+\lambda})
  + \frac{\lambda (K(b^2/a^2) - E(b^2/a^2))}{\pi^2 (a^2 + \lambda)\sqrt{a^2 + \lambda}}
  \le K_{\mathrm{ringInv}}(b, a).$$ -/
theorem K_ringInvENN_flow_quantitative {b a lam : ℝ} (hb : 0 < b) (hba : b < a) (hlam : 0 < lam) :
    let c := (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
      (Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam))
    K_ringInvENN (Real.sqrt (b ^ 2 + lam)) (Real.sqrt (a ^ 2 + lam)) +
      ENNReal.ofReal (lam * c) ≤ K_ringInvENN b a := by
  intro c
  let T : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 + lam)
  have hT_meas : Measurable T :=
    (Continuous.sqrt ((continuous_id.pow 2).add continuous_const)).measurable
  unfold K_ringInvENN
  refine le_iInf fun μ => le_iInf fun hprob => le_iInf fun hsupp => ?_
  have hν_prob : IsProbabilityMeasure (μ.map T) :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_supp : (μ.map T) (Set.Icc (Real.sqrt (b ^ 2 + lam)) (Real.sqrt (a ^ 2 + lam)))ᶜ = 0 := by
    rw [Measure.map_apply hT_meas measurableSet_Icc.compl]
    refine measure_mono_null (fun r hr => ?_) hsupp
    intro hmem
    have hr_pos : 0 < r := lt_of_lt_of_le hb hmem.1
    apply hr
    refine ⟨Real.sqrt_le_sqrt (by nlinarith [hmem.1]), Real.sqrt_le_sqrt (by nlinarith [hmem.2])⟩
  have hle_inf : (⨅ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
      (_ : ν (Set.Icc (Real.sqrt (b ^ 2 + lam)) (Real.sqrt (a ^ 2 + lam)))ᶜ = 0), ringEnergyENN ν) ≤
      ringEnergyENN (μ.map T) :=
    iInf_le_of_le (μ.map T) (iInf_le_of_le hν_prob (iInf_le _ hν_supp))
  exact le_trans (add_le_add hle_inf le_rfl) (ringEnergyENN_map_flow_le hb hba hlam hsupp)

/-- Uniform positive lower bound `ENNReal.ofReal (1 / (π * a)) ≤ K_ringInvENN b a` (hence `0 < K_ringInvENN b a`). -/
theorem K_ringInvENN_lower_bound {b a : ℝ} (hb : 0 < b) (hba : b < a) :
    ENNReal.ofReal (1 / (Real.pi * a)) ≤ K_ringInvENN b a := by
  have ha : 0 < a := lt_trans hb hba
  unfold K_ringInvENN
  refine le_iInf fun μ => le_iInf fun hprob => le_iInf fun hsupp => ?_
  have hae : ∀ᵐ r ∂μ, r ∈ Set.Icc b a := by rw [ae_iff]; exact hsupp
  calc
    ENNReal.ofReal (1 / (Real.pi * a))
        = ∫⁻ _ : ℝ, ∫⁻ _ : ℝ, ENNReal.ofReal (1 / (Real.pi * a)) ∂μ ∂μ := by
          simp [lintegral_const, measure_univ]
    _ ≤ ∫⁻ r1, ∫⁻ r2, G_axiENN r1 r2 ∂μ ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hae] with r1 hr1
          apply lintegral_mono_ae
          filter_upwards [hae] with r2 hr2
          by_cases h12 : r1 = r2
          · subst h12; simp [G_axiENN]
          · have hmin_pos : 0 < min r1 r2 := lt_of_lt_of_le hb (le_min hr1.1 hr2.1)
            have hmax_le : max r1 r2 ≤ a := max_le hr1.2 hr2.2
            have hmin_lt : min r1 r2 < max r1 r2 := by
              rcases lt_or_gt_of_ne h12 with h | h
              · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
              · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
            have hmax_pos : 0 < max r1 r2 := lt_trans hmin_pos hmin_lt
            have hm_lt1 : (min r1 r2) ^ 2 / (max r1 r2) ^ 2 < 1 := by
              rw [div_lt_one (sq_pos_of_pos hmax_pos)]; nlinarith
            unfold G_axiENN
            simp only [h12, hmin_pos, ↓reduceIte]
            apply ENNReal.ofReal_le_ofReal
            unfold G_axi
            have hK_ge : Real.pi / 2 ≤ ellipticK ((min r1 r2) ^ 2 / (max r1 r2) ^ 2) :=
              pi_div_two_le_ellipticK (by positivity) hm_lt1
            have hpref_ge : 2 / (Real.pi ^ 2 * a) ≤ 2 / (Real.pi ^ 2 * max r1 r2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hmax_le (sq_nonneg _))
            calc 1 / (Real.pi * a) = (2 / (Real.pi ^ 2 * a)) * (Real.pi / 2) := by
                  field_simp [ne_of_gt Real.pi_pos, ne_of_gt ha]
              _ ≤ (2 / (Real.pi ^ 2 * max r1 r2)) * ellipticK ((min r1 r2) ^ 2 / (max r1 r2) ^ 2) :=
                  mul_le_mul hpref_ge hK_ge (by positivity) (by positivity)

/-- Unconditional finiteness `K_ringInvENN b a < ⊤` for every `0 < b < a`, proved by
evaluating `ringEnergyENN` on the normalized Lebesgue measure on `[b, a]`. -/
theorem K_ringInvENN_lt_top {b a : ℝ} (hb : 0 < b) (hba : b < a) :
    K_ringInvENN b a < ⊤ := by
  have ha : 0 < a := lt_trans hb hba
  have hab : 0 < a - b := sub_pos.mpr hba
  let c_vol : ENNReal := ENNReal.ofReal (a - b)
  have hc_pos : c_vol ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hab)
  have hc_ne_top : c_vol ≠ ⊤ := ENNReal.ofReal_ne_top
  let μ : Measure ℝ := c_vol⁻¹ • volume.restrict (Set.Icc b a)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.inv_mul_cancel hc_pos hc_ne_top
  have hμ_supp : μ (Set.Icc b a)ᶜ = 0 := by
    dsimp only [μ]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
  have hle : K_ringInvENN b a ≤ ringEnergyENN μ :=
    iInf_le_of_le μ (iInf_le_of_le hμ_prob (iInf_le _ hμ_supp))
  refine lt_of_le_of_lt hle ?_
  -- Bound G_axiENN r1 r2 ≤ ofReal (M * (√|r1 - r2|)⁻¹) for r1, r2 ∈ Icc b a, r1 ≠ r2
  set M := Real.sqrt a / (Real.pi * b)
  have hM_nn : 0 ≤ M := by positivity
  -- Bound the 1D Lebesgue integral ∫⁻ t in Icc (-L) L, ofReal (√|t|)⁻¹ < ⊤
  set L := a - b
  have h1d_fin : (∫⁻ t in Set.Icc (-L) L, ENNReal.ofReal (Real.sqrt |t|)⁻¹) < ⊤ := by
    have hsplit : Set.Icc (-L) L ⊆ Set.Icc (-L) 0 ∪ Set.Icc 0 L := by
      intro t ht
      rcases le_total t 0 with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h, ht.2⟩
    have hpos_int : (∫⁻ t in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (Real.sqrt |t|)⁻¹) < ⊤ := by
      have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 L :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))
      have hint_on : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 L) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hab)).mp hint
      have hlt := hint_on.2
      have heq : ∫⁻ t in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (Real.sqrt |t|)⁻¹ =
          ∫⁻ t in Set.Ioc (0 : ℝ) L, ‖t ^ (-(1 / 2 : ℝ))‖ₑ := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        have ht_pos : 0 < t := ht.1
        rw [abs_of_pos ht_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt ht_pos),
            Real.eNorm_eq_ofReal (Real.rpow_nonneg (le_of_lt ht_pos) _)]
      rw [heq]; exact hlt
    have hIcc_pos : (∫⁻ t in Set.Icc (0 : ℝ) L, ENNReal.ofReal (Real.sqrt |t|)⁻¹) < ⊤ := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact hpos_int
    have hIcc_neg : (∫⁻ t in Set.Icc (-L) (0 : ℝ), ENNReal.ofReal (Real.sqrt |t|)⁻¹) < ⊤ := by
      have hneg_eq : (∫⁻ t in Set.Icc (-L) (0 : ℝ), ENNReal.ofReal (Real.sqrt |t|)⁻¹) =
          ∫⁻ t in Set.Icc (0 : ℝ) L, ENNReal.ofReal (Real.sqrt |t|)⁻¹ := by
        have hcomp := lintegral_neg_eq_self (μ := (volume : Measure ℝ))
          (fun t : ℝ => (Set.Icc (0 : ℝ) L).indicator (fun u => ENNReal.ofReal (Real.sqrt |u|)⁻¹) t)
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
        rw [← hcomp]
        congr 1; ext t
        by_cases ht : t ∈ Set.Icc (-L) 0
        · have hnt : -t ∈ Set.Icc 0 L := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          simp [Set.indicator_of_mem ht, Set.indicator_of_mem hnt]
        · have hnt : -t ∉ Set.Icc 0 L := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnt]
      rw [hneg_eq]; exact hIcc_pos
    exact lt_of_le_of_lt (lintegral_mono_set hsplit)
      (lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨hIcc_neg, hIcc_pos⟩))
  -- Now bound the double integral over μ
  unfold ringEnergyENN
  dsimp only [μ]
  rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc_pos)]
  have hinner_bound : ∀ r1 ∈ Set.Icc b a,
      ∫⁻ r2 in Set.Icc b a, G_axiENN r1 r2 ≤
        ENNReal.ofReal M * ∫⁻ t in Set.Icc (-L) L, ENNReal.ofReal (Real.sqrt |t|)⁻¹ := by
    intro r1 hr1
    have hae_ne : ∀ᵐ r2 ∂(volume.restrict (Set.Icc b a)), r2 ∈ Set.Icc b a ∧ r1 ≠ r2 := by
      have h1 : ∀ᵐ r2 ∂(volume.restrict (Set.Icc b a)), r2 ∈ Set.Icc b a :=
        ae_restrict_mem measurableSet_Icc
      have h2 : ∀ᵐ r2 ∂(volume.restrict (Set.Icc b a)), r1 ≠ r2 := by
        rw [ae_iff]
        have hsub : {r2 : ℝ | ¬ r1 ≠ r2} = {r1} := by ext r2; simp [eq_comm]
        rw [hsub, Measure.restrict_apply (measurableSet_singleton r1)]
        exact measure_mono_null Set.inter_subset_left (by simp)
      exact h1.and h2
    calc
      ∫⁻ r2 in Set.Icc b a, G_axiENN r1 r2
          ≤ ∫⁻ r2 in Set.Icc b a, ENNReal.ofReal M * ENNReal.ofReal (Real.sqrt |r2 - r1|)⁻¹ := by
            apply lintegral_mono_ae
            filter_upwards [hae_ne] with r2 ⟨hr2, hne⟩
            have hmin_ge : b ≤ min r1 r2 := le_min hr1.1 hr2.1
            have hmin_pos : 0 < min r1 r2 := lt_of_lt_of_le hb hmin_ge
            have hmax_le : max r1 r2 ≤ a := max_le hr1.2 hr2.2
            have hmin_lt : min r1 r2 < max r1 r2 := by
              rcases lt_or_gt_of_ne hne with h | h
              · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
              · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
            have hmax_pos : 0 < max r1 r2 := lt_trans hmin_pos hmin_lt
            have hm_lt1 : (min r1 r2) ^ 2 / (max r1 r2) ^ 2 < 1 := by
              rw [div_lt_one (sq_pos_of_pos hmax_pos)]; nlinarith
            unfold G_axiENN
            simp only [hne, hmin_pos, ↓reduceIte]
            rw [← ENNReal.ofReal_mul hM_nn]
            apply ENNReal.ofReal_le_ofReal
            unfold G_axi
            have hK_ub := ellipticK_le_pi_div_two_mul_inv_sqrt
              (by positivity : 0 ≤ (min r1 r2) ^ 2 / (max r1 r2) ^ 2) hm_lt1
            have h1m_ge : |r2 - r1| / a ≤ 1 - (min r1 r2) ^ 2 / (max r1 r2) ^ 2 := by
              have habs : max r1 r2 - min r1 r2 = |r2 - r1| := by
                rcases le_total r1 r2 with h | h
                · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
                · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
              have hfac : 1 - (min r1 r2) ^ 2 / (max r1 r2) ^ 2 =
                  ((max r1 r2 - min r1 r2) * (max r1 r2 + min r1 r2)) / (max r1 r2) ^ 2 := by
                field_simp [ne_of_gt hmax_pos]; ring
              rw [hfac, habs]
              have h1 : |r2 - r1| / max r1 r2 ≤
                  |r2 - r1| * (max r1 r2 + min r1 r2) / (max r1 r2) ^ 2 := by
                rw [div_le_div_iff₀ hmax_pos (sq_pos_of_pos hmax_pos)]
                have hnn : 0 ≤ |r2 - r1| * min r1 r2 * max r1 r2 := by positivity
                linarith [show |r2 - r1| * (max r1 r2 + min r1 r2) * max r1 r2 =
                  |r2 - r1| * max r1 r2 ^ 2 + |r2 - r1| * min r1 r2 * max r1 r2 by ring]
              have h2 : |r2 - r1| / a ≤ |r2 - r1| / max r1 r2 :=
                div_le_div_of_nonneg_left (abs_nonneg _) hmax_pos hmax_le
              exact le_trans h2 h1
            have habs_pos : 0 < |r2 - r1| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
            have hinv_sq : (Real.sqrt (1 - (min r1 r2) ^ 2 / (max r1 r2) ^ 2))⁻¹ ≤
                Real.sqrt a * (Real.sqrt |r2 - r1|)⁻¹ := by
              have h1 := inv_anti₀ (Real.sqrt_pos.mpr (div_pos habs_pos ha))
                (Real.sqrt_le_sqrt h1m_ge)
              rw [Real.sqrt_div (abs_nonneg _), inv_div, div_eq_mul_inv] at h1
              exact h1
            have hpref_le : 2 / (Real.pi ^ 2 * max r1 r2) ≤ 2 / (Real.pi ^ 2 * b) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left (le_trans hmin_ge (le_of_lt hmin_lt)) (sq_nonneg _))
            calc (2 / (Real.pi ^ 2 * max r1 r2)) * ellipticK ((min r1 r2) ^ 2 / (max r1 r2) ^ 2)
                ≤ (2 / (Real.pi ^ 2 * b)) * ((Real.pi / 2) * (Real.sqrt a * (Real.sqrt |r2 - r1|)⁻¹)) := by
                  apply mul_le_mul hpref_le
                  · exact le_trans hK_ub (mul_le_mul_of_nonneg_left hinv_sq (by positivity))
                  · exact le_of_lt (ellipticK_pos (by positivity) hm_lt1)
                  · positivity
              _ = M * (Real.sqrt |r2 - r1|)⁻¹ := by
                  dsimp only [M]
                  field_simp [ne_of_gt Real.pi_pos, ne_of_gt hb]
      _ = ENNReal.ofReal M * ∫⁻ r2 in Set.Icc b a, ENNReal.ofReal (Real.sqrt |r2 - r1|)⁻¹ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * ∫⁻ r2 in Set.Icc (r1 - L) (r1 + L), ENNReal.ofReal (Real.sqrt |r2 - r1|)⁻¹ := by
            apply mul_le_mul_right
            apply lintegral_mono_set
            intro r2 hr2
            exact ⟨by dsimp only [L]; linarith [hr1.2, hr2.1], by dsimp only [L]; linarith [hr1.1, hr2.2]⟩
      _ = ENNReal.ofReal M * ∫⁻ t in Set.Icc (-L) L, ENNReal.ofReal (Real.sqrt |t|)⁻¹ := by
            congr 1
            have htrans := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
              (fun t : ℝ => (Set.Icc (-L) L).indicator (fun u => ENNReal.ofReal (Real.sqrt |u|)⁻¹) t)
              (-r1)
            rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, ← htrans]
            congr 1; ext r2
            by_cases hmem : r2 ∈ Set.Icc (r1 - L) (r1 + L)
            · have hm2 : r2 + -r1 ∈ Set.Icc (-L) L := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hm2, sub_eq_add_neg]
            · have hm2 : r2 + -r1 ∉ Set.Icc (-L) L := fun h => hmem ⟨by linarith [h.1], by linarith [h.2]⟩
              rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hm2]
  set B := ENNReal.ofReal M * ∫⁻ t in Set.Icc (-L) L, ENNReal.ofReal (Real.sqrt |t|)⁻¹
  have hB_lt : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1d_fin
  have houter : (∫⁻ r1 in Set.Icc b a, ∫⁻ r2 in Set.Icc b a, G_axiENN r1 r2) ≤ B * c_vol := by
    calc ∫⁻ r1 in Set.Icc b a, ∫⁻ r2 in Set.Icc b a, G_axiENN r1 r2
        ≤ ∫⁻ _ in Set.Icc b a, B :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hinner_bound)
      _ = B * c_vol := by rw [setLIntegral_const, Real.volume_Icc]
  have hprod_lt : c_vol⁻¹ * (c_vol⁻¹ * (B * c_vol)) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc_pos))
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc_pos))
        (ENNReal.mul_lt_top hB_lt ENNReal.ofReal_lt_top))
  exact lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right houter _) _) hprod_lt

/-- `0 < (K_ringInvENN b a).toReal` for every `0 < b < a`. -/
lemma K_ringInvENN_toReal_pos {b a : ℝ} (hb : 0 < b) (hba : b < a) :
    0 < (K_ringInvENN b a).toReal := by
  have ha : 0 < a := lt_trans hb hba
  have hne0 : K_ringInvENN b a ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (K_ringInvENN_lower_bound hb hba))
  exact ENNReal.toReal_pos hne0 (ne_of_lt (K_ringInvENN_lt_top hb hba))

/-- Exact scale homogeneity of `K_ringInvENN`: for `c > 0` and `0 < b < a`,
`K_ringInvENN (c * b) (c * a) = ENNReal.ofReal c⁻¹ * K_ringInvENN b a`. -/
theorem K_ringInvENN_scale {c b a : ℝ} (hc : 0 < c) (hb : 0 < b) (hba : b < a) :
    K_ringInvENN (c * b) (c * a) = ENNReal.ofReal c⁻¹ * K_ringInvENN b a := by
  have hkernel : ∀ (d : ℝ), 0 < d → ∀ r1 r2 : ℝ,
      G_axiENN (d * r1) (d * r2) = ENNReal.ofReal d⁻¹ * G_axiENN r1 r2 := by
    intro d hd r1 r2
    by_cases h12 : r1 = r2
    · subst h12
      simp [G_axiENN, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hd)))]
    · have hd12 : d * r1 ≠ d * r2 := fun h => h12 (mul_left_cancel₀ (ne_of_gt hd) h)
      have hmin : min (d * r1) (d * r2) = d * min r1 r2 := (mul_min_of_nonneg r1 r2 (le_of_lt hd)).symm
      have hmax : max (d * r1) (d * r2) = d * max r1 r2 := (mul_max_of_nonneg r1 r2 (le_of_lt hd)).symm
      by_cases hpos : 0 < min r1 r2
      · have hdpos : 0 < d * min r1 r2 := mul_pos hd hpos
        unfold G_axiENN
        rw [hmin, hmax]
        simp only [hd12, hdpos, h12, hpos, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hd))]
        congr 1
        unfold G_axi
        have hsq : (d * min r1 r2) ^ 2 / (d * max r1 r2) ^ 2 = (min r1 r2) ^ 2 / (max r1 r2) ^ 2 := by
          rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 (ne_of_gt hd))]
        rw [hsq]
        field_simp [ne_of_gt hd]
      · have hdnot : ¬ 0 < d * min r1 r2 := by
          intro h; exact hpos (pos_of_mul_pos_right h (le_of_lt hd))
        unfold G_axiENN
        rw [hmin]
        simp only [hd12, hdnot, h12, hpos, ↓reduceIte, mul_zero]
  have hmap_energy : ∀ (d : ℝ), 0 < d → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ringEnergyENN (μ.map (fun r => d * r)) = ENNReal.ofReal d⁻¹ * ringEnergyENN μ := by
    intro d hd μ _
    have hm : Measurable (fun r : ℝ => d * r) := measurable_const.mul measurable_id
    unfold ringEnergyENN
    have h1 : ∀ y1 : ℝ, ∫⁻ y2, G_axiENN y1 y2 ∂(μ.map (fun r => d * r)) =
        ∫⁻ r2, G_axiENN y1 (d * r2) ∂μ := fun y1 =>
      lintegral_map (measurable_G_axiENN.comp (measurable_const.prodMk measurable_id)) hm
    simp_rw [h1]
    have houter : Measurable (fun y1 : ℝ => ∫⁻ r2, G_axiENN y1 (d * r2) ∂μ) :=
      (measurable_G_axiENN.comp (measurable_fst.prodMk (hm.comp measurable_snd))).lintegral_prod_right'
    rw [lintegral_map houter hm]
    simp_rw [hkernel d hd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hle_dir : ∀ (d x y : ℝ), 0 < d → 0 < x → x < y →
      K_ringInvENN (d * x) (d * y) ≤ ENNReal.ofReal d⁻¹ * K_ringInvENN x y := by
    intro d x y hd _ _
    have hm : Measurable (fun r : ℝ => d * r) := measurable_const.mul measurable_id
    have hstep : ENNReal.ofReal d * K_ringInvENN (d * x) (d * y) ≤ K_ringInvENN x y := by
      unfold K_ringInvENN
      refine le_iInf fun μ => le_iInf fun hprob => le_iInf fun hsupp => ?_
      have hν_prob : IsProbabilityMeasure (μ.map (fun r => d * r)) :=
        ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hν_supp : (μ.map (fun r => d * r)) (Set.Icc (d * x) (d * y))ᶜ = 0 := by
        rw [Measure.map_apply hm measurableSet_Icc.compl]
        refine measure_mono_null (fun r hr => ?_) hsupp
        intro hmem
        exact hr ⟨mul_le_mul_of_nonneg_left hmem.1 (le_of_lt hd),
          mul_le_mul_of_nonneg_left hmem.2 (le_of_lt hd)⟩
      have hle : (⨅ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
          (_ : ν (Set.Icc (d * x) (d * y))ᶜ = 0), ringEnergyENN ν) ≤
          ringEnergyENN (μ.map (fun r => d * r)) :=
        iInf_le_of_le (μ.map (fun r => d * r)) (iInf_le_of_le hν_prob (iInf_le _ hν_supp))
      calc ENNReal.ofReal d *
            (⨅ ν, ⨅ (_ : IsProbabilityMeasure ν), ⨅ (_ : ν (Set.Icc (d * x) (d * y))ᶜ = 0), ringEnergyENN ν)
          ≤ ENNReal.ofReal d * ringEnergyENN (μ.map (fun r => d * r)) := mul_le_mul_right hle _
        _ = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * ringEnergyENN μ) := by rw [hmap_energy d hd μ]
        _ = ringEnergyENN μ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hd), mul_inv_cancel₀ (ne_of_gt hd),
                ENNReal.ofReal_one, one_mul]
    have hmul := mul_le_mul_right hstep (ENNReal.ofReal d⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hd)),
        inv_mul_cancel₀ (ne_of_gt hd), ENNReal.ofReal_one, one_mul] at hmul
  apply le_antisymm (hle_dir c b a hc hb hba)
  have hrev := hle_dir c⁻¹ (c * b) (c * a) (inv_pos.mpr hc) (mul_pos hc hb)
    (mul_lt_mul_of_pos_left hba hc)
  rw [inv_mul_cancel_left₀ (ne_of_gt hc), inv_mul_cancel_left₀ (ne_of_gt hc), inv_inv] at hrev
  have hmul := mul_le_mul_right hrev (ENNReal.ofReal c⁻¹)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hc)),
      inv_mul_cancel₀ (ne_of_gt hc), ENNReal.ofReal_one, one_mul] at hmul

/-- Exact scale homogeneity of `K_ring`: for `c > 0` and `0 < b < a`,
`K_ring E_star (c * b) (c * a) = c * K_ring E_star b a`. -/
theorem K_ring_scale (E_star : ℝ) {c b a : ℝ} (hc : 0 < c) (hb : 0 < b) (hba : b < a) :
    K_ring E_star (c * b) (c * a) = c * K_ring E_star b a := by
  unfold K_ring
  rw [K_ringInvENN_scale hc hb hba, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr hc))]
  have hc_ne : c ≠ 0 := ne_of_gt hc
  field_simp [hc_ne]

/-- Exact link between area-normalized stiffness `K_tilde_ring` and dimensionless stiffness
`κ(ρ) = K_ring E_star ρ 1`: `K_tilde_ring E_star ρ = K_ring E_star ρ 1 * (1 - ρ²)^(-1/2)`. -/
theorem K_tilde_ring_eq_kappa (E_star : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    K_tilde_ring E_star ρ = K_ring E_star ρ 1 * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  have hc : 0 < (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1m _
  unfold K_tilde_ring
  have h1 : ρ * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) = (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) * ρ := by ring
  have h2 : (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) = (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) * 1 := by ring
  conv_lhs => rw [h1]; arg 3; rw [h2]
  rw [K_ring_scale E_star hc hρ0 hρ1]
  ring

/-- Helper algebra connecting fixed-area annulus radii `(b(ρ), a(ρ))` at two ratios `0 < ρ1 < ρ2 < 1`
via the area-preserving shift `lam = (ρ2² - ρ1²) / ((1 - ρ1²)(1 - ρ2²)) > 0`. -/
lemma annulus_radii_flow_eq {ρ1 ρ2 : ℝ} (h10 : 0 < ρ1) (h12 : ρ1 < ρ2) (h21 : ρ2 < 1) :
    let b1 := ρ1 * (1 - ρ1 ^ 2) ^ (-(1 / 2 : ℝ))
    let a1 := (1 - ρ1 ^ 2) ^ (-(1 / 2 : ℝ))
    let b2 := ρ2 * (1 - ρ2 ^ 2) ^ (-(1 / 2 : ℝ))
    let a2 := (1 - ρ2 ^ 2) ^ (-(1 / 2 : ℝ))
    let lam := (ρ2 ^ 2 - ρ1 ^ 2) / ((1 - ρ1 ^ 2) * (1 - ρ2 ^ 2))
    0 < lam ∧
    Real.sqrt (b1 ^ 2 + lam) = b2 ∧
    Real.sqrt (a1 ^ 2 + lam) = a2 ∧
    a1 ^ 2 + lam = (1 - ρ2 ^ 2)⁻¹ := by
  intro b1 a1 b2 a2 lam
  have h1m1 : 0 < 1 - ρ1 ^ 2 := by nlinarith
  have h1m2 : 0 < 1 - ρ2 ^ 2 := by nlinarith
  have hlam : 0 < lam := div_pos (by nlinarith) (mul_pos h1m1 h1m2)
  have ha1_sq : a1 ^ 2 = (1 - ρ1 ^ 2)⁻¹ := by
    dsimp only [a1]
    rw [Real.rpow_neg (le_of_lt h1m1), inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt h1m1)]
  have ha2_sq : a2 ^ 2 = (1 - ρ2 ^ 2)⁻¹ := by
    dsimp only [a2]
    rw [Real.rpow_neg (le_of_lt h1m2), inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt h1m2)]
  have hb1_sq : b1 ^ 2 = ρ1 ^ 2 * (1 - ρ1 ^ 2)⁻¹ := by
    dsimp only [b1]; rw [mul_pow, ha1_sq]
  have hb2_sq : b2 ^ 2 = ρ2 ^ 2 * (1 - ρ2 ^ 2)⁻¹ := by
    dsimp only [b2]; rw [mul_pow, ha2_sq]
  have ha_eq : a1 ^ 2 + lam = a2 ^ 2 := by
    rw [ha1_sq, ha2_sq]; dsimp only [lam]
    field_simp [ne_of_gt h1m1, ne_of_gt h1m2]; ring
  have hb_eq : b1 ^ 2 + lam = b2 ^ 2 := by
    rw [hb1_sq, hb2_sq]; dsimp only [lam]
    field_simp [ne_of_gt h1m1, ne_of_gt h1m2]; ring
  have ha2_nn : 0 ≤ a2 := le_of_lt (Real.rpow_pos_of_pos h1m2 _)
  have hb2_nn : 0 ≤ b2 := mul_nonneg (le_of_lt (lt_trans h10 h12)) ha2_nn
  refine ⟨hlam, ?_, ?_, by rw [ha_eq, ha2_sq]⟩
  · rw [hb_eq, Real.sqrt_sq hb2_nn]
  · rw [ha_eq, Real.sqrt_sq ha2_nn]

/-- **Theorem 2(c) Step 4 (Unconditional Strict Monotonicity of Area-Normalized Annular Stiffness):**
For every `E_star > 0`, the variational area-normalized annular stiffness
`K_tilde_ring E_star ρ` is **strictly increasing** on `(0, 1)`, with **zero assumed inputs**. -/
theorem theorem_2c_K_tilde_strictMono {E_star : ℝ} (hE : 0 < E_star) :
    StrictMonoOn (K_tilde_ring E_star) (Set.Ioo 0 1) := by
  intro ρ1 hρ1 ρ2 hρ2 h12
  have h1m1 : 0 < 1 - ρ1 ^ 2 := by nlinarith [hρ1.1, hρ1.2]
  have h1m2 : 0 < 1 - ρ2 ^ 2 := by nlinarith [hρ2.1, hρ2.2]
  set b1 := ρ1 * (1 - ρ1 ^ 2) ^ (-(1 / 2 : ℝ))
  set a1 := (1 - ρ1 ^ 2) ^ (-(1 / 2 : ℝ))
  set b2 := ρ2 * (1 - ρ2 ^ 2) ^ (-(1 / 2 : ℝ))
  set a2 := (1 - ρ2 ^ 2) ^ (-(1 / 2 : ℝ))
  have hb1 : 0 < b1 := mul_pos hρ1.1 (Real.rpow_pos_of_pos h1m1 _)
  have hba1 : b1 < a1 := by
    dsimp only [b1, a1]
    have hpos : 0 < (1 - ρ1 ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1m1 _
    nlinarith [hρ1.2]
  have hb2 : 0 < b2 := mul_pos hρ2.1 (Real.rpow_pos_of_pos h1m2 _)
  have hba2 : b2 < a2 := by
    dsimp only [b2, a2]
    have hpos : 0 < (1 - ρ2 ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1m2 _
    nlinarith [hρ2.2]
  have hflow := annulus_radii_flow_eq hρ1.1 h12 hρ2.2
  set lam := (ρ2 ^ 2 - ρ1 ^ 2) / ((1 - ρ1 ^ 2) * (1 - ρ2 ^ 2))
  have hquant := K_ringInvENN_flow_quantitative hb1 hba1 hflow.1
  rw [hflow.2.1, hflow.2.2.1] at hquant
  have hratio : b1 ^ 2 / a1 ^ 2 = ρ1 ^ 2 := by
    dsimp only [b1, a1]
    have ha_ne : ((1 - ρ1 ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt (Real.rpow_pos_of_pos h1m1 _))
    rw [mul_pow, mul_div_cancel_right₀ _ ha_ne]
  have hc_pos : 0 < lam * ((ellipticK (b1 ^ 2 / a1 ^ 2) - ellipticE (b1 ^ 2 / a1 ^ 2)) /
      (Real.pi ^ 2 * (a1 ^ 2 + lam) * Real.sqrt (a1 ^ 2 + lam))) := by
    rw [hratio]
    have hm0 : 0 < ρ1 ^ 2 := sq_pos_of_pos hρ1.1
    have hm1 : ρ1 ^ 2 < 1 := by nlinarith [hρ1.1, hρ1.2]
    have hKE : 0 < ellipticK (ρ1 ^ 2) - ellipticE (ρ1 ^ 2) :=
      sub_pos.mpr (ellipticE_lt_ellipticK hm0 hm1)
    have hsq : 0 < Real.sqrt (a1 ^ 2 + lam) := Real.sqrt_pos.mpr (by linarith [sq_nonneg a1, hflow.1])
    have hal : 0 < a1 ^ 2 + lam := by linarith [sq_nonneg a1, hflow.1]
    have hlam_pos : 0 < lam := hflow.1
    positivity
  have htoReal : (K_ringInvENN b2 a2).toReal +
      lam * ((ellipticK (b1 ^ 2 / a1 ^ 2) - ellipticE (b1 ^ 2 / a1 ^ 2)) /
      (Real.pi ^ 2 * (a1 ^ 2 + lam) * Real.sqrt (a1 ^ 2 + lam))) ≤ (K_ringInvENN b1 a1).toReal := by
    have h1 := ENNReal.toReal_mono (ne_of_lt (K_ringInvENN_lt_top hb1 hba1)) hquant
    rw [ENNReal.toReal_add (ne_of_lt (K_ringInvENN_lt_top hb2 hba2)) ENNReal.ofReal_ne_top] at h1
    change (K_ringInvENN b2 a2).toReal +
      (ENNReal.ofReal (lam * ((ellipticK (b1 ^ 2 / a1 ^ 2) - ellipticE (b1 ^ 2 / a1 ^ 2)) /
      (Real.pi ^ 2 * (a1 ^ 2 + lam) * a2)))).toReal ≤ (K_ringInvENN b1 a1).toReal at h1
    have ha2_eq : a2 = Real.sqrt (a1 ^ 2 + lam) := hflow.2.2.1.symm
    have hterm : (ENNReal.ofReal (lam * ((ellipticK (b1 ^ 2 / a1 ^ 2) - ellipticE (b1 ^ 2 / a1 ^ 2)) /
        (Real.pi ^ 2 * (a1 ^ 2 + lam) * a2)))).toReal =
        lam * ((ellipticK (b1 ^ 2 / a1 ^ 2) - ellipticE (b1 ^ 2 / a1 ^ 2)) /
        (Real.pi ^ 2 * (a1 ^ 2 + lam) * Real.sqrt (a1 ^ 2 + lam))) := by
      rw [ha2_eq, ENNReal.toReal_ofReal (le_of_lt hc_pos)]
    rwa [hterm] at h1
  have hI2_lt_I1 : (K_ringInvENN b2 a2).toReal < (K_ringInvENN b1 a1).toReal := by linarith
  have hI2_pos : 0 < (K_ringInvENN b2 a2).toReal := K_ringInvENN_toReal_pos hb2 hba2
  unfold K_tilde_ring K_ring
  exact div_lt_div_of_pos_left hE hI2_pos hI2_lt_I1

/-- At every hole ratio the lower right slope has a strictly positive
lower bound. No differentiability or existence of a minimizing charge is needed. -/
theorem annulus_positive_right_slope {E_star ρ : ℝ}
    (hE : 0 < E_star) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] ρ,
      c ≤ (K_tilde_ring E_star r - K_tilde_ring E_star ρ) / (r - ρ) := by
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  set b1 := ρ * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ))
  set a1 := (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ))
  have hb1 : 0 < b1 := mul_pos hρ0 (Real.rpow_pos_of_pos h1m _)
  have hba1 : b1 < a1 := by
    dsimp only [b1, a1]
    have hpos : 0 < (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1m _
    nlinarith
  set I1 := (K_ringInvENN b1 a1).toReal
  have hI1_pos : 0 < I1 := K_ringInvENN_toReal_pos hb1 hba1
  have hKE_pos : 0 < ellipticK (ρ ^ 2) - ellipticE (ρ ^ 2) :=
    sub_pos.mpr (ellipticE_lt_ellipticK (sq_pos_of_pos hρ0) (by nlinarith))
  -- Lower bound function for the right difference quotient on (ρ, 1)
  let g : ℝ → ℝ := fun r =>
    (E_star / I1 ^ 2) * ((r + ρ) / ((1 - ρ ^ 2) * (1 - r ^ 2))) *
      ((ellipticK (ρ ^ 2) - ellipticE (ρ ^ 2)) /
        (Real.pi ^ 2 * (1 - r ^ 2)⁻¹ * Real.sqrt (1 - r ^ 2)⁻¹))
  have hg_tendsto : Tendsto g (𝓝[>] ρ)
      (𝓝 ((E_star / I1 ^ 2) * ((ρ + ρ) / ((1 - ρ ^ 2) * (1 - ρ ^ 2))) *
        ((ellipticK (ρ ^ 2) - ellipticE (ρ ^ 2)) /
          (Real.pi ^ 2 * (1 - ρ ^ 2)⁻¹ * Real.sqrt (1 - ρ ^ 2)⁻¹)))) := by
    have hc : ContinuousAt g ρ := by
      dsimp only [g]
      have h1 : ContinuousAt (fun r : ℝ => (r + ρ) / ((1 - ρ ^ 2) * (1 - r ^ 2))) ρ :=
        (continuousAt_id.add continuousAt_const).div
          (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2)))
          (mul_ne_zero (ne_of_gt h1m) (ne_of_gt h1m))
      have h2 : ContinuousAt (fun r : ℝ => (1 - r ^ 2)⁻¹) ρ :=
        (continuousAt_const.sub (continuousAt_id.pow 2)).inv₀ (ne_of_gt h1m)
      have h3 : ContinuousAt (fun r : ℝ => Real.pi ^ 2 * (1 - r ^ 2)⁻¹ * Real.sqrt (1 - r ^ 2)⁻¹) ρ :=
        (continuousAt_const.mul h2).mul (Real.continuous_sqrt.continuousAt.comp h2)
      have hden_ne : Real.pi ^ 2 * (1 - ρ ^ 2)⁻¹ * Real.sqrt (1 - ρ ^ 2)⁻¹ ≠ 0 := by
        have : 0 < (1 - ρ ^ 2)⁻¹ := inv_pos.mpr h1m
        have : 0 < Real.sqrt (1 - ρ ^ 2)⁻¹ := Real.sqrt_pos.mpr this
        positivity
      exact (continuousAt_const.mul h1).mul (continuousAt_const.div h3 hden_ne)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : Set.Ioo ρ 1 ∈ 𝓝[>] ρ :=
    Ioo_mem_nhdsGT hρ1
  have hle_ev : ∀ᶠ r in 𝓝[>] ρ,
      g r ≤ (K_tilde_ring E_star r - K_tilde_ring E_star ρ) / (r - ρ) := by
    filter_upwards [hmem] with r hr
    have hr0 : 0 < r := lt_trans hρ0 hr.1
    have h1mr : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr.2]
    set b2 := r * (1 - r ^ 2) ^ (-(1 / 2 : ℝ))
    set a2 := (1 - r ^ 2) ^ (-(1 / 2 : ℝ))
    have hb2 : 0 < b2 := mul_pos hr0 (Real.rpow_pos_of_pos h1mr _)
    have hba2 : b2 < a2 := by
      dsimp only [b2, a2]
      have hpos : 0 < (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1mr _
      nlinarith [hr.2]
    set I2 := (K_ringInvENN b2 a2).toReal
    have hI2_pos : 0 < I2 := K_ringInvENN_toReal_pos hb2 hba2
    have hflow := annulus_radii_flow_eq hρ0 hr.1 hr.2
    set lam := (r ^ 2 - ρ ^ 2) / ((1 - ρ ^ 2) * (1 - r ^ 2))
    have hquant := K_ringInvENN_flow_quantitative hb1 hba1 hflow.1
    rw [hflow.2.1, hflow.2.2.1, hflow.2.2.2] at hquant
    have hratio : b1 ^ 2 / a1 ^ 2 = ρ ^ 2 := by
      dsimp only [b1, a1]
      have ha_ne : ((1 - ρ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (ne_of_gt (Real.rpow_pos_of_pos h1m _))
      rw [mul_pow, mul_div_cancel_right₀ _ ha_ne]
    rw [hratio] at hquant
    set δ := lam * ((ellipticK (ρ ^ 2) - ellipticE (ρ ^ 2)) /
      (Real.pi ^ 2 * (1 - r ^ 2)⁻¹ * Real.sqrt (1 - r ^ 2)⁻¹))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      have h1 : 0 < (1 - r ^ 2)⁻¹ := inv_pos.mpr h1mr
      have h2 : 0 < Real.sqrt (1 - r ^ 2)⁻¹ := Real.sqrt_pos.mpr h1
      have hlam_pos : 0 < lam := hflow.1
      positivity
    have hI_drop : I2 + δ ≤ I1 := by
      have h1 := ENNReal.toReal_mono (ne_of_lt (K_ringInvENN_lt_top hb1 hba1)) hquant
      rw [ENNReal.toReal_add (ne_of_lt (K_ringInvENN_lt_top hb2 hba2)) ENNReal.ofReal_ne_top] at h1
      have ha2_eq : (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt (1 - r ^ 2)⁻¹ := by
        rw [Real.rpow_neg (le_of_lt h1mr), ← Real.sqrt_eq_rpow, Real.sqrt_inv]
      change I2 + (ENNReal.ofReal (lam * ((ellipticK (ρ ^ 2) - ellipticE (ρ ^ 2)) /
        (Real.pi ^ 2 * (1 - r ^ 2)⁻¹ * (1 - r ^ 2) ^ (-(1 / 2 : ℝ)))))).toReal ≤ I1 at h1
      rw [ha2_eq, ENNReal.toReal_ofReal (le_of_lt hδ_pos)] at h1
      exact h1
    have hI2_le_I1 : I2 ≤ I1 := by linarith
    have hK_diff : K_tilde_ring E_star r - K_tilde_ring E_star ρ = E_star * (I1 - I2) / (I1 * I2) := by
      unfold K_tilde_ring K_ring
      change E_star / I2 - E_star / I1 = _
      field_simp [ne_of_gt hI1_pos, ne_of_gt hI2_pos]
    have hK_ge : (E_star / I1 ^ 2) * δ ≤ K_tilde_ring E_star r - K_tilde_ring E_star ρ := by
      rw [hK_diff]
      have hnum : E_star * δ ≤ E_star * (I1 - I2) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hE)
      have hden : I1 * I2 ≤ I1 ^ 2 := by nlinarith
      calc (E_star / I1 ^ 2) * δ = (E_star * δ) / I1 ^ 2 := by ring
        _ ≤ (E_star * (I1 - I2)) / I1 ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ (E_star * (I1 - I2)) / (I1 * I2) :=
          div_le_div_of_nonneg_left (by nlinarith) (mul_pos hI1_pos hI2_pos) hden
    have hr_sub : 0 < r - ρ := sub_pos.mpr hr.1
    have hdiv := div_le_div_of_nonneg_right hK_ge (le_of_lt hr_sub)
    have hgr_eq : g r = (E_star / I1 ^ 2) * δ / (r - ρ) := by
      dsimp only [g, δ, lam]
      have hne : r - ρ ≠ 0 := ne_of_gt hr_sub
      have hsq : r ^ 2 - ρ ^ 2 = (r + ρ) * (r - ρ) := by ring
      rw [hsq]
      field_simp [hne, ne_of_gt h1m, ne_of_gt h1mr]
    rwa [← hgr_eq] at hdiv
  have hlim_pos : 0 < (E_star / I1 ^ 2) * ((ρ + ρ) / ((1 - ρ ^ 2) * (1 - ρ ^ 2))) *
      ((ellipticK (ρ ^ 2) - ellipticE (ρ ^ 2)) /
        (Real.pi ^ 2 * (1 - ρ ^ 2)⁻¹ * Real.sqrt (1 - ρ ^ 2)⁻¹)) := by
    have h1 : 0 < (1 - ρ ^ 2)⁻¹ := inv_pos.mpr h1m
    have h2 : 0 < Real.sqrt (1 - ρ ^ 2)⁻¹ := Real.sqrt_pos.mpr h1
    positivity
  obtain ⟨c, hc, hlt⟩ := exists_between hlim_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [hg_tendsto.eventually (Ioi_mem_nhds hlt), hle_ev] with r hr hle
  exact le_trans (le_of_lt hr) hle

/-- Every existing derivative of the normalized stiffness is positive. -/
theorem theorem_2c_K_tilde_deriv_pos {E_star ρ D : ℝ}
    (hE : 0 < E_star) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hD : HasDerivAt (K_tilde_ring E_star) D ρ) :
    0 < D := by
  have hslope_tendsto : Tendsto (fun r : ℝ => (K_tilde_ring E_star r - K_tilde_ring E_star ρ) / (r - ρ))
      (𝓝[>] ρ) (𝓝 D) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hD).mono_left
      (nhdsWithin_mono ρ (show Set.Ioi ρ ⊆ {ρ}ᶜ from fun r hr => ne_of_gt hr))
    refine h1.congr (fun r => ?_)
    simp [slope_def_field]
  obtain ⟨c, hc, hle⟩ := annulus_positive_right_slope hE hρ0 hρ1
  exact hc.trans_le (ge_of_tendsto hslope_tendsto hle)

end AdhesionContactLaw
