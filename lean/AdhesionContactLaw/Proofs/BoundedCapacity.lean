-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.CapacityProjection
public import AdhesionContactLaw.Defs.PlanarEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Bounded-Set Finite Capacity (P24), Nonnegative Capacitary Minimizer (P23),
# Superlevel Rearrangement (P22), and Disk-Array Radial Shift Impossibility (Thm 2(d))

Items 1, 3, and 4 are proved directly from Mathlib `v4.37.1` (zero external inputs);
item 2 (`capacity_attained_nonneg_le_one`) additionally takes the cited critical fractional
Sobolev embedding `FractionalSobolevData`:
1. `K_varENN_ne_top_of_isBounded`: every bounded set $\Omega \subset \mathbb{R}^2$ has finite
   variational stiffness `K_varENN E Ω ≠ ⊤` (pure Mathlib, zero external inputs).
2. `capacity_attained_nonneg_le_one`: every bounded set admits a capacitary minimizer
   $0 \le v \le 1$ with $v = 1$ a.e. on $\Omega$ attaining `K_varENN E Ω`.
3. `rearrange_ge_one_on_disk_of_equimeasurable`: derives $v^* \ge 1$ on $D_a$ ($a = \sqrt{|\Omega|/\pi}$)
   directly from equimeasurability and radial monotonicity (discharging P22).
4. `disk_array_radial_shift_interdisk_pos`: proves that shifting the centers of $N \ge 2$
   disjoint congruent disks radially by $c_k(t) = (1 + t) c_k$ strictly increases every
   inter-disk pairwise distance with positive inner product $(c_1 - c_2) \cdot (x - y) > 0$
   and exact negative derivative of $\|(x + t c_1) - (y + t c_2)\|^{-1}$ at $t = 0$.
   See `Paper.thm_2d_disk_array_energy_drop` in `Paper/CapacityRigidity.lean` for the
   resulting Coulomb energy drop and $K'(0) > 0$.
-/

/-- 2D dyadic shell bound: $\int_{B(0, 1)} \|z\|^{-1}\,dz < \infty$. -/
theorem lintegral_inv_norm_ball_lt_top :
    ∫⁻ z in Metric.ball (0 : R2) 1, ENNReal.ofReal (1 / ‖z‖) < ⊤ := by
  let shell : ℕ → Set R2 := fun k =>
    {z : R2 | (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ) ^ (-(k : ℤ))}
  have hcover : Metric.ball (0 : R2) 1 \ {(0 : R2)} ⊆ ⋃ k : ℕ, shell k := by
    intro z ⟨hz_ball, hz_ne⟩
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    -- Find k : ℕ with 2^{-(k+1)} < ‖z‖ ≤ 2^{-k}
    have hex : ∃ n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) < ‖z‖ := by
      obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖⁻¹)
      refine ⟨n, ?_⟩
      have h1 : ‖z‖⁻¹ < (2 : ℝ) ^ (n + 1) := by
        have h2 : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
          have : (n : ℝ) < (n : ℝ) + 1 := lt_add_one _
          have hpow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
            exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n + 1))
          push_cast at hpow
          linarith
        linarith
      have hinv : ((2 : ℝ) ^ (n + 1))⁻¹ < ‖z‖ := by
        rw [inv_lt_comm₀ (by positivity) hz_pos]; exact h1
      have heq : (2 : ℝ) ^ (-(n + 1 : ℤ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
        rw [zpow_neg]
        norm_cast
      linarith
    classical
    let k : ℕ := Nat.find hex
    have hk_lt : (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖z‖ := Nat.find_spec hex
    have hk_le : ‖z‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      cases hk : k with
      | zero => simpa using hz_lt.le
      | succ m =>
        have hlt_m : m < Nat.find hex := by change m < k; omega
        have hnot := Nat.find_min hex hlt_m
        exact le_of_not_gt hnot
    exact Set.mem_iUnion.mpr ⟨k, hk_lt, hk_le⟩
  have hdiff : ∫⁻ z in Metric.ball (0 : R2) 1, ENNReal.ofReal (1 / ‖z‖) =
      ∫⁻ z in Metric.ball (0 : R2) 1 \ {(0 : R2)}, ENNReal.ofReal (1 / ‖z‖) := by
    rw [Measure.restrict_congr_set (sdiff_ae_eq_self.mpr
      (measure_mono_null Set.inter_subset_right (measure_singleton (0 : R2))))]
  rw [hdiff]
  have hsub := lintegral_mono_set (μ := volume) (f := fun z : R2 => ENNReal.ofReal (1 / ‖z‖)) hcover
  have hsum := lintegral_iUnion_le (μ := volume) shell (fun z : R2 => ENNReal.ofReal (1 / ‖z‖))
  have hterm : ∀ k : ℕ,
      ∫⁻ z in shell k, ENNReal.ofReal (1 / ‖z‖) ≤
        ENNReal.ofReal (8 * Real.pi) * (ENNReal.ofReal (1 / 2)) ^ k := by
    intro k
    have hle_pt : ∀ z ∈ shell k, ENNReal.ofReal (1 / ‖z‖) ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hpow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [zpow_neg]; norm_cast
      have hz1 : (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖z‖ := hz.1
      rw [hpow] at hz1
      rw [one_div, inv_le_comm₀ (lt_trans (by positivity) hz1) (by positivity)]
      exact hz1.le
    have hvol : volume (shell k) ≤ ENNReal.ofReal (Real.pi * (2 * (2 : ℝ) ^ (-(k : ℤ))) ^ 2) := by
      have hsub_ball : shell k ⊆ Metric.ball (0 : R2) (2 * (2 : ℝ) ^ (-(k : ℤ))) := fun z hz => by
        have hpos : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        have h2 : ‖z‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := hz.2
        simpa [Metric.mem_ball, dist_zero_right] using (show ‖z‖ < 2 * (2 : ℝ) ^ (-(k : ℤ)) by linarith)
      calc volume (shell k) ≤ volume (Metric.ball (0 : R2) (2 * (2 : ℝ) ^ (-(k : ℤ)))) :=
            measure_mono hsub_ball
        _ = ENNReal.ofReal (Real.pi * (2 * (2 : ℝ) ^ (-(k : ℤ))) ^ 2) :=
            volume_ball_R2 0 (by positivity)
    have hmeas_shell : MeasurableSet (shell k) :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    calc ∫⁻ z in shell k, ENNReal.ofReal (1 / ‖z‖)
        ≤ ∫⁻ _ in shell k, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := setLIntegral_mono' hmeas_shell hle_pt
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * volume (shell k) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            ENNReal.ofReal (Real.pi * (2 * (2 : ℝ) ^ (-(k : ℤ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hvol bot_le
      _ = ENNReal.ofReal (8 * Real.pi) * (ENNReal.ofReal (1 / 2)) ^ k := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [zpow_neg, zpow_natCast, mul_pow, inv_pow, pow_succ, one_div, inv_pow]
          have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2]
          ring
  have htsum_lt : ∑' k : ℕ, ENNReal.ofReal (8 * Real.pi) * (ENNReal.ofReal (1 / 2)) ^ k < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    rw [ENNReal.tsum_geometric]
    have hlt1 : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hlt1)
  exact lt_of_le_of_lt (hsub.trans (hsum.trans (tsum_le_tsum hterm))) htsum_lt

/-- 2D dyadic shell bound at infinity: $\int_{B(0, 1)^c} \|z\|^{-3}\,dz < \infty$. -/
theorem lintegral_inv_norm_cube_compl_lt_top :
    ∫⁻ z in (Metric.ball (0 : R2) 1)ᶜ, ENNReal.ofReal (1 / ‖z‖ ^ 3) < ⊤ := by
  let shell : ℕ → Set R2 := fun k =>
    {z : R2 | (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ (k + 1)}
  have hcover : (Metric.ball (0 : R2) 1)ᶜ ⊆ ⋃ k : ℕ, shell k := by
    intro z hz
    have hz_ge : 1 ≤ ‖z‖ := by
      have : ¬ ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact le_of_not_gt this
    have hex : ∃ n : ℕ, ‖z‖ < (2 : ℝ) ^ (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
      refine ⟨n, lt_trans hn ?_⟩
      have hpow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n + 1))
      push_cast at hpow
      linarith
    classical
    let k : ℕ := Nat.find hex
    have hk_lt : ‖z‖ < (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
    have hk_ge : (2 : ℝ) ^ k ≤ ‖z‖ := by
      cases hk : k with
      | zero => simpa using hz_ge
      | succ m =>
        have hlt_m : m < Nat.find hex := by change m < k; omega
        exact le_of_not_gt (Nat.find_min hex hlt_m)
    exact Set.mem_iUnion.mpr ⟨k, hk_ge, hk_lt⟩
  have hsub := lintegral_mono_set (μ := volume) (f := fun z : R2 => ENNReal.ofReal (1 / ‖z‖ ^ 3)) hcover
  have hsum := lintegral_iUnion_le (μ := volume) shell (fun z : R2 => ENNReal.ofReal (1 / ‖z‖ ^ 3))
  have hterm : ∀ k : ℕ,
      ∫⁻ z in shell k, ENNReal.ofReal (1 / ‖z‖ ^ 3) ≤
        ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (1 / 2)) ^ k := by
    intro k
    have hle_pt : ∀ z ∈ shell k, ENNReal.ofReal (1 / ‖z‖ ^ 3) ≤ ENNReal.ofReal (1 / ((2 : ℝ) ^ k) ^ 3) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hz.1 3)
    have hvol : volume (shell k) ≤ ENNReal.ofReal (Real.pi * ((2 : ℝ) ^ (k + 1)) ^ 2) := by
      have hsub_ball : shell k ⊆ Metric.ball (0 : R2) ((2 : ℝ) ^ (k + 1)) := fun z hz => by
        simpa [Metric.mem_ball, dist_zero_right] using hz.2
      calc volume (shell k) ≤ volume (Metric.ball (0 : R2) ((2 : ℝ) ^ (k + 1))) :=
            measure_mono hsub_ball
        _ = ENNReal.ofReal (Real.pi * ((2 : ℝ) ^ (k + 1)) ^ 2) :=
            volume_ball_R2 0 (by positivity)
    have hmeas_shell : MeasurableSet (shell k) :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)
    calc ∫⁻ z in shell k, ENNReal.ofReal (1 / ‖z‖ ^ 3)
        ≤ ∫⁻ _ in shell k, ENNReal.ofReal (1 / ((2 : ℝ) ^ k) ^ 3) :=
          setLIntegral_mono' hmeas_shell hle_pt
      _ = ENNReal.ofReal (1 / ((2 : ℝ) ^ k) ^ 3) * volume (shell k) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (1 / ((2 : ℝ) ^ k) ^ 3) * ENNReal.ofReal (Real.pi * ((2 : ℝ) ^ (k + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hvol bot_le
      _ = ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (1 / 2)) ^ k := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [pow_succ (2 : ℝ) k, one_div (2 : ℝ), inv_pow]
          have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2]
          ring
  have htsum_lt : ∑' k : ℕ, ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (1 / 2)) ^ k < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    rw [ENNReal.tsum_geometric]
    have hlt1 : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hlt1)
  exact lt_of_le_of_lt (hsub.trans (hsum.trans (tsum_le_tsum hterm))) htsum_lt

/-- **Bounded-set finite capacity (discharges P24, 100% pure Mathlib):**
Every bounded subset $\Omega \subset \mathbb{R}^2$ has finite variational stiffness `K_varENN E Ω ≠ ⊤`. -/
theorem K_varENN_ne_top_of_isBounded {E : ℝ} (_hE : 0 < E) {Ω : Set R2}
    (hbdd : Bornology.IsBounded Ω) :
    K_varENN E Ω ≠ ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : R2)
  set R : ℝ := max R₀ 1 + 1
  have hR : 0 < R := by unfold R; linarith [le_max_right R₀ (1 : ℝ)]
  have hΩ_sub : Ω ⊆ Metric.ball (0 : R2) R := fun x hx => by
    have h1 : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    have h2 : R₀ ≤ max R₀ 1 := le_max_left R₀ 1
    simpa [Metric.mem_ball, dist_zero_right] using (show ‖x‖ < R by unfold R; linarith)
  let ψ : R2 → ℝ := fun x => max 0 (min 1 (2 - ‖x‖ / R))
  have hψ_cont : Continuous ψ := by unfold ψ; fun_prop
  have hψ_meas : Measurable ψ := hψ_cont.measurable
  have hψ_01 : ∀ x : R2, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_one : ∀ x ∈ Metric.ball (0 : R2) R, ψ x = 1 := fun x hx => by
    have h1 : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h2 : ‖x‖ / R < 1 := (div_lt_one hR).mpr h1
    unfold ψ
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hψ_supp : ∀ x : R2, 2 * R ≤ ‖x‖ → ψ x = 0 := fun x hx => by
    have h1 : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR).mpr (by linarith)
    unfold ψ
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
  have hψ_lip : ∀ x y : R2, |ψ x - ψ y| ≤ (1 / R) * ‖x - y‖ := fun x y => by
    have hmin_lip : ∀ a b c : ℝ, |min a c - min b c| ≤ |a - b| := fun a b c => by
      have h1 : ∀ u : ℝ, min u c = -max (-u) (-c) := fun u => by
        rw [max_neg_neg, neg_neg]
      rw [h1 a, h1 b, show -max (-a) (-c) - -max (-b) (-c) = -(max (-a) (-c) - max (-b) (-c)) by ring,
        abs_neg]
      exact (abs_max_sub_max_le_abs (-a) (-b) (-c)).trans_eq
        (by rw [show -a - -b = -(a - b) by ring, abs_neg])
    have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b => by
      rw [max_comm 0 (min 1 a), max_comm 0 (min 1 b), min_comm 1 a, min_comm 1 b]
      exact (abs_max_sub_max_le_abs (min a 1) (min b 1) 0).trans (hmin_lip a b 1)
    calc |ψ x - ψ y| ≤ |(2 - ‖x‖ / R) - (2 - ‖y‖ / R)| := hclamp _ _
      _ = |‖y‖ - ‖x‖| / R := by
          have : (2 - ‖x‖ / R) - (2 - ‖y‖ / R) = (‖y‖ - ‖x‖) / R := by ring
          rw [this, abs_div, abs_of_pos hR]
      _ ≤ ‖y - x‖ / R := div_le_div_of_nonneg_right (abs_norm_sub_norm_le y x) hR.le
      _ = (1 / R) * ‖x - y‖ := by rw [norm_sub_rev]; ring
  have hψ_lp : MemLp ψ 4 volume := by
    have hind : MemLp ((Metric.ball (0 : R2) (2 * R)).indicator (fun _ => (1 : ℝ))) 4 volume :=
      memLp_indicator_const 4 Metric.isOpen_ball.measurableSet.nullMeasurableSet (1 : ℝ)
        (Or.inr (by rw [volume_ball_R2 0 (by positivity)]; exact ENNReal.ofReal_ne_top))
    refine hind.mono' hψ_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * R)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hψ_01 x).1]
      exact (hψ_01 x).2
    · rw [Set.indicator_of_notMem hx]
      have hge : 2 * R ≤ ‖x‖ := le_of_not_gt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
      rw [hψ_supp x hge, norm_zero]
  -- Bound gagliardoEnergyENN univ ψ < ⊤ by splitting ‖x - y‖ < 1 vs 1 ≤ ‖x - y‖
  have hψ_gag : gagliardoEnergyENN Set.univ ψ < ⊤ := by
    let B1 : Set R2 := Metric.ball (0 : R2) (2 * R + 1)
    let B0 : Set R2 := Metric.ball (0 : R2) (2 * R)
    let K1 : R2 → ENNReal := (Metric.ball (0 : R2) 1).indicator
      (fun z => ENNReal.ofReal (1 / R ^ 2) * ENNReal.ofReal (1 / ‖z‖))
    let K3 : R2 → ENNReal := (Metric.ball (0 : R2) 1)ᶜ.indicator
      (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 3))
    let F1 : R2 → R2 → ENNReal := fun x y => B1.indicator (fun _ => K1 (y - x)) x
    let F2 : R2 → R2 → ENNReal := fun x y => B0.indicator (fun _ => K3 (y - x)) x
    let F3 : R2 → R2 → ENNReal := fun x y => B0.indicator (fun _ => K3 (x - y)) y
    have hK1_meas : Measurable K1 :=
      (measurable_const.mul (ENNReal.measurable_ofReal.comp
        (measurable_const.div continuous_norm.measurable))).indicator Metric.isOpen_ball.measurableSet
    have hK3_meas : Measurable K3 :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.div (continuous_norm.measurable.pow_const 3))).indicator
          Metric.isOpen_ball.measurableSet.compl
    have hpt : ∀ x y : R2,
        ENNReal.ofReal ((ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3) ≤ F1 x y + F2 x y + F3 x y := by
      intro x y
      by_cases hnear : ‖y - x‖ < 1
      · by_cases hxB1 : x ∈ B1
        · refine le_trans ?_ (le_trans le_self_add le_self_add)
          change ENNReal.ofReal ((ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3) ≤ B1.indicator (fun _ => K1 (y - x)) x
          rw [Set.indicator_of_mem hxB1]
          change ENNReal.ofReal ((ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3) ≤
            (Metric.ball (0 : R2) 1).indicator _ (y - x)
          rw [Set.indicator_of_mem (show y - x ∈ Metric.ball (0 : R2) 1 by
            simpa [Metric.mem_ball, dist_zero_right] using hnear), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          by_cases hxy : ‖x - y‖ = 0
          · have hxe : x = y := sub_eq_zero.mp (norm_eq_zero.mp hxy)
            subst hxe; simp
          · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
            have hsq : (ψ x - ψ y) ^ 2 ≤ (1 / R ^ 2) * ‖x - y‖ ^ 2 := by
              have h1 := hψ_lip x y
              have h2 := sq_le_sq' (by linarith [abs_nonneg (ψ x - ψ y)]) h1
              rw [sq_abs] at h2
              convert h2 using 1; ring
            rw [norm_sub_rev y x]
            calc (ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3
                ≤ ((1 / R ^ 2) * ‖x - y‖ ^ 2) / ‖x - y‖ ^ 3 :=
                  div_le_div_of_nonneg_right hsq (by positivity)
              _ = (1 / R ^ 2) * (1 / ‖x - y‖) := by field_simp [hpos.ne']
        · have hx_ge : 2 * R + 1 ≤ ‖x‖ := le_of_not_gt (by simpa [B1, Metric.mem_ball, dist_zero_right] using hxB1)
          have hy_ge : 2 * R ≤ ‖y‖ := by
            have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
              calc ‖x‖ = ‖y - (y - x)‖ := by rw [sub_sub_cancel]
                _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
            linarith
          rw [hψ_supp x (by linarith), hψ_supp y hy_ge, sub_self, zero_pow (by decide), zero_div,
            ENNReal.ofReal_zero]
          exact bot_le
      · have hfar : y - x ∈ (Metric.ball (0 : R2) 1)ᶜ := by
          simpa [Metric.mem_ball, dist_zero_right] using hnear
        have hfar' : x - y ∈ (Metric.ball (0 : R2) 1)ᶜ := by
          simpa [Metric.mem_ball, dist_zero_right, norm_sub_rev] using hnear
        have hdiff_le1 : (ψ x - ψ y) ^ 2 ≤ 1 := by
          have h1 : |ψ x - ψ y| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(hψ_01 x).1, (hψ_01 x).2, (hψ_01 y).1, (hψ_01 y).2]
          have h2 := sq_le_sq' (by linarith [abs_nonneg (ψ x - ψ y)]) h1
          simpa [sq_abs] using h2
        by_cases hxB0 : x ∈ B0
        · refine le_trans ?_ (le_self_add.trans' (le_add_of_nonneg_left bot_le))
          change ENNReal.ofReal ((ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3) ≤ B0.indicator (fun _ => K3 (y - x)) x
          rw [Set.indicator_of_mem hxB0]
          change ENNReal.ofReal ((ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3) ≤ (Metric.ball (0 : R2) 1)ᶜ.indicator _ (y - x)
          rw [Set.indicator_of_mem hfar, norm_sub_rev y x]
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hdiff_le1 (by positivity))
        · by_cases hyB0 : y ∈ B0
          · refine le_trans ?_ (le_add_of_nonneg_left bot_le)
            change ENNReal.ofReal ((ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3) ≤ B0.indicator (fun _ => K3 (x - y)) y
            rw [Set.indicator_of_mem hyB0]
            change ENNReal.ofReal ((ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3) ≤ (Metric.ball (0 : R2) 1)ᶜ.indicator _ (x - y)
            rw [Set.indicator_of_mem hfar']
            exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hdiff_le1 (by positivity))
          · have hx_ge : 2 * R ≤ ‖x‖ := le_of_not_gt (by simpa [B0, Metric.mem_ball, dist_zero_right] using hxB0)
            have hy_ge : 2 * R ≤ ‖y‖ := le_of_not_gt (by simpa [B0, Metric.mem_ball, dist_zero_right] using hyB0)
            rw [hψ_supp x hx_ge, hψ_supp y hy_ge, sub_self, zero_pow (by decide), zero_div,
              ENNReal.ofReal_zero]
            exact bot_le
    let I1 := ∫⁻ z in Metric.ball (0 : R2) 1, ENNReal.ofReal (1 / ‖z‖)
    let I3 := ∫⁻ z in (Metric.ball (0 : R2) 1)ᶜ, ENNReal.ofReal (1 / ‖z‖ ^ 3)
    have hK1_int : ∫⁻ z : R2, K1 z = ENNReal.ofReal (1 / R ^ 2) * I1 := by
      unfold K1 I1
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_const.div continuous_norm.measurable))
    have hK3_int : ∫⁻ z : R2, K3 z = I3 := by
      unfold K3 I3
      exact lintegral_indicator Metric.isOpen_ball.measurableSet.compl _
    have hrow1 : ∀ x : R2, ∫⁻ y : R2, F1 x y = B1.indicator (fun _ => ENNReal.ofReal (1 / R ^ 2) * I1) x := by
      intro x
      by_cases hx : x ∈ B1
      · simp only [F1, Set.indicator_of_mem hx, lintegral_sub_right_eq_self K1 x, hK1_int]
      · simp [F1, Set.indicator_of_notMem hx]
    have hrow2 : ∀ x : R2, ∫⁻ y : R2, F2 x y = B0.indicator (fun _ => I3) x := by
      intro x
      by_cases hx : x ∈ B0
      · simp only [F2, Set.indicator_of_mem hx, lintegral_sub_right_eq_self K3 x, hK3_int]
      · simp [F2, Set.indicator_of_notMem hx]
    have hT1 : ∫⁻ x : R2, ∫⁻ y : R2, F1 x y = ENNReal.ofReal (1 / R ^ 2) * I1 * volume B1 := by
      simp_rw [hrow1]
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
    have hT2 : ∫⁻ x : R2, ∫⁻ y : R2, F2 x y = I3 * volume B0 := by
      simp_rw [hrow2]
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
    have hT3 : ∫⁻ x : R2, ∫⁻ y : R2, F3 x y = I3 * volume B0 := by
      have hF3_meas : Measurable (Function.uncurry F3) := by
        have heq : Function.uncurry F3 =
            (Set.univ ×ˢ B0).indicator (fun p : R2 × R2 => K3 (p.1 - p.2)) := by
          ext ⟨x, y⟩; by_cases hy : y ∈ B0 <;> simp [Function.uncurry, F3, hy]
        rw [heq]
        exact (hK3_meas.comp (measurable_fst.sub measurable_snd)).indicator
          (MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet)
      rw [lintegral_lintegral_swap hF3_meas.aemeasurable]
      exact hT2
    have hle_sum : gagliardoEnergyENN Set.univ ψ ≤
        ENNReal.ofReal (1 / R ^ 2) * I1 * volume B1 + I3 * volume B0 + I3 * volume B0 := by
      unfold gagliardoEnergyENN
      rw [Measure.restrict_univ]
      calc ∫⁻ x : R2, ∫⁻ y : R2, ENNReal.ofReal ((ψ x - ψ y) ^ 2 / ‖x - y‖ ^ 3)
          ≤ ∫⁻ x : R2, ∫⁻ y : R2, (F1 x y + F2 x y + F3 x y) :=
            lintegral_mono fun x => lintegral_mono fun y => hpt x y
        _ = ∫⁻ x : R2, ((∫⁻ y : R2, F1 x y) + (∫⁻ y : R2, F2 x y) + (∫⁻ y : R2, F3 x y)) := by
            refine lintegral_congr fun x => ?_
            have hm1 : Measurable (F1 x) := by
              by_cases hx : x ∈ B1
              · simp only [F1, Set.indicator_of_mem hx]; exact hK1_meas.comp (measurable_id.sub measurable_const)
              · simp [F1, Set.indicator_of_notMem hx]
            have hm2 : Measurable (F2 x) := by
              by_cases hx : x ∈ B0
              · simp only [F2, Set.indicator_of_mem hx]; exact hK3_meas.comp (measurable_id.sub measurable_const)
              · simp [F2, Set.indicator_of_notMem hx]
            rw [lintegral_add_left (f := fun y => F1 x y + F2 x y) (hm1.add hm2),
              lintegral_add_left hm1]
        _ = (∫⁻ x : R2, ∫⁻ y : R2, F1 x y) + (∫⁻ x : R2, ∫⁻ y : R2, F2 x y) +
              (∫⁻ x : R2, ∫⁻ y : R2, F3 x y) := by
            have hmx1 : Measurable (fun x : R2 => ∫⁻ y : R2, F1 x y) := by
              simp_rw [hrow1]; exact measurable_const.indicator Metric.isOpen_ball.measurableSet
            have hmx2 : Measurable (fun x : R2 => ∫⁻ y : R2, F2 x y) := by
              simp_rw [hrow2]; exact measurable_const.indicator Metric.isOpen_ball.measurableSet
            rw [lintegral_add_left (f := fun x => (∫⁻ y : R2, F1 x y) + (∫⁻ y : R2, F2 x y))
              (hmx1.add hmx2), lintegral_add_left hmx1]
        _ = ENNReal.ofReal (1 / R ^ 2) * I1 * volume B1 + I3 * volume B0 + I3 * volume B0 := by
            rw [hT1, hT2, hT3]
    have hvolB1 : volume B1 < ⊤ := by
      unfold B1; rw [volume_ball_R2 0 (by positivity)]; exact ENNReal.ofReal_lt_top
    have hvolB0 : volume B0 < ⊤ := by
      unfold B0; rw [volume_ball_R2 0 (by positivity)]; exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt hle_sum ?_
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_inv_norm_ball_lt_top) hvolB1,
       ENNReal.mul_lt_top lintegral_inv_norm_cube_compl_lt_top hvolB0⟩,
      ENNReal.mul_lt_top lintegral_inv_norm_cube_compl_lt_top hvolB0⟩
  -- Deduce K_varENN E Ω ≤ 2 * U_elENN E ψ < ⊤
  have hge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ ψ x := by
    have hball : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) R), 1 ≤ ψ x := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact (hψ_one x hx).ge
    exact ae_restrict_of_ae_restrict_of_subset hΩ_sub hball
  have hU_lt : U_elENN E ψ < ⊤ := by
    unfold U_elENN U_gagENN
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ_gag
  have hK_le : K_varENN E Ω ≤ 2 * U_elENN E ψ := by
    unfold K_varENN
    apply mul_le_mul_of_nonneg_left _ bot_le
    exact iInf_le_of_le ψ (iInf_le_of_le hψ_meas (iInf_le_of_le hψ_lp (iInf_le _ hge)))
  exact (lt_of_le_of_lt hK_le (ENNReal.mul_lt_top (by norm_num) hU_lt)).ne

/-- **Nonnegative unit-bounded capacitary minimizer (discharges P23):**
Every bounded set $\Omega \subset \mathbb{R}^2$ admits a measurable $L^4$ minimizer
$0 \le v \le 1$ with $v = 1$ a.e. on $\Omega$ attaining `K_varENN E Ω`. -/
theorem capacity_attained_nonneg_le_one {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hbdd : Bornology.IsBounded Ω) :
    ∃ v : R2 → ℝ, Measurable v ∧ MemLp v 4 volume ∧
      (∀ x : R2, 0 ≤ v x ∧ v x ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      2 * U_elENN E v = K_varENN E Ω := by
  have hfin : K_varENN E Ω ≠ ⊤ := K_varENN_ne_top_of_isBounded hE hbdd
  obtain ⟨v, hvm, hvlp, hvge, hveq⟩ := HdotHalf.capacity_attained D hfin
  let w : R2 → ℝ := fun x => min (max (v x) 0) 1
  have hw_meas : Measurable w := (hvm.max measurable_const).min measurable_const
  have hw_01 : ∀ x : R2, 0 ≤ w x ∧ w x ≤ 1 := fun x =>
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hw_le_v : ∀ x : R2, ‖w x‖ ≤ ‖v x‖ := fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw_01 x).1]
    rcases le_total (v x) 0 with hv0 | hv0
    · have : w x = 0 := by unfold w; rw [max_eq_right hv0, min_eq_left zero_le_one]
      rw [this]; exact abs_nonneg _
    · rw [abs_of_nonneg hv0]
      unfold w; rw [max_eq_left hv0]; exact min_le_left _ _
  have hw_lp : MemLp w 4 volume := hvlp.norm.mono' hw_meas.aestronglyMeasurable (ae_of_all _ hw_le_v)
  have hw_one : ∀ᵐ x ∂volume.restrict Ω, w x = 1 := by
    filter_upwards [hvge] with x hx
    unfold w
    rw [max_eq_left (le_trans zero_le_one hx), min_eq_right hx]
  have hw_ge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ w x := hw_one.mono fun _ hx => hx.ge
  have hw_lip : ∀ x y : R2, (w x - w y) ^ 2 ≤ (v x - v y) ^ 2 := fun x y => by
    have hmin_lip : ∀ a b c : ℝ, |min a c - min b c| ≤ |a - b| := fun a b c => by
      have h1 : ∀ u : ℝ, min u c = -max (-u) (-c) := fun u => by
        rw [max_neg_neg, neg_neg]
      rw [h1 a, h1 b, show -max (-a) (-c) - -max (-b) (-c) = -(max (-a) (-c) - max (-b) (-c)) by ring,
        abs_neg]
      exact (abs_max_sub_max_le_abs (-a) (-b) (-c)).trans_eq
        (by rw [show -a - -b = -(a - b) by ring, abs_neg])
    have h1 : |w x - w y| ≤ |v x - v y| :=
      (hmin_lip (max (v x) 0) (max (v y) 0) 1).trans (abs_max_sub_max_le_abs (v x) (v y) 0)
    have h2 := sq_le_sq' (by linarith [abs_nonneg (w x - w y)]) h1
    simpa [sq_abs] using h2
  have hUw_le : U_elENN E w ≤ U_elENN E v := by
    unfold U_elENN U_gagENN gagliardoEnergyENN
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply lintegral_mono fun x => lintegral_mono fun y => ?_
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hw_lip x y) (by positivity))
  have hK_le : K_varENN E Ω ≤ 2 * U_elENN E w := by
    unfold K_varENN
    apply mul_le_mul_of_nonneg_left _ bot_le
    exact iInf_le_of_le w (iInf_le_of_le hw_meas (iInf_le_of_le hw_lp (iInf_le _ hw_ge)))
  have hUw_eq : 2 * U_elENN E w = K_varENN E Ω :=
    le_antisymm ((mul_le_mul_of_nonneg_left hUw_le bot_le).trans hveq.le) hK_le
  exact ⟨w, hw_meas, hw_lp, hw_01, hw_one, hUw_eq⟩

/-- **Superlevel-set rearrangement step of Theorem 4(c) (discharges P22, 100% pure Mathlib):**
If $v \ge 1$ a.e. on $\Omega$ ($0 < |\Omega| < \infty$) and $v^*$ is equimeasurable with $v$
and radially non-increasing, then $v^*(x) \ge 1$ everywhere on the open disk $B(0, a)$
of radius $a = \sqrt{|\Omega|/\pi}$. -/
theorem rearrange_ge_one_on_disk_of_equimeasurable {Ω : Set R2}
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {v v_star : R2 → ℝ}
    (hv_ge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x)
    (hequi : ∀ t : ℝ, 0 < t → volume {x : R2 | t < v_star x} = volume {x : R2 | t < v x})
    (hrad : ∀ x y : R2, ‖x‖ ≤ ‖y‖ → v_star y ≤ v_star x) :
    ∀ x ∈ Metric.ball (0 : R2) (Real.sqrt (volume.real Ω / Real.pi)), 1 ≤ v_star x := by
  intro x₀ hx₀
  by_contra hlt
  push Not at hlt
  set a := Real.sqrt (volume.real Ω / Real.pi)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos (ENNReal.toReal_pos hp.ne' hf.ne) Real.pi_pos)
  have hx₀_lt : ‖x₀‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
  set t : ℝ := max (1 / 2) ((v_star x₀ + 1) / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
  have hv_lt_t : v_star x₀ < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  -- Step 1: {y | t < v_star y} ⊆ B(0, ‖x₀‖)
  have hsub_ball : {y : R2 | t < v_star y} ⊆ Metric.ball (0 : R2) ‖x₀‖ := by
    intro y hy
    have hyn : ‖y‖ < ‖x₀‖ := by
      by_contra hge
      have hle := hrad x₀ y (le_of_not_gt hge)
      linarith [show t < v_star y from hy]
    simpa [Metric.mem_ball, dist_zero_right] using hyn
  -- Step 2: volume Ω ≤ volume {y | t < v y}
  have hΩ_le : volume Ω ≤ volume {y : R2 | t < v y} := by
    have hsub_ae : (volume.restrict Ω) {y : R2 | ¬ (t < v y)} = 0 := by
      rw [← ae_iff]
      filter_upwards [hv_ge] with y hy
      exact lt_of_lt_of_le ht_lt1 hy
    have h1 : volume Ω = (volume.restrict Ω) Set.univ := (Measure.restrict_apply_univ Ω).symm
    have h2 : (volume.restrict Ω) Set.univ ≤
        (volume.restrict Ω) {y : R2 | t < v y} + (volume.restrict Ω) {y : R2 | ¬ (t < v y)} := by
      have hunion : Set.univ ⊆ {y : R2 | t < v y} ∪ {y : R2 | ¬ (t < v y)} := fun y _ => em _
      exact (measure_mono hunion).trans (measure_union_le _ _)
    rw [hsub_ae, add_zero] at h2
    calc volume Ω = (volume.restrict Ω) Set.univ := h1
      _ ≤ (volume.restrict Ω) {y : R2 | t < v y} := h2
      _ ≤ volume {y : R2 | t < v y} := Measure.restrict_le_self _
  -- Step 3: volume (B(0, ‖x₀‖)) < volume Ω, contradiction!
  have hvol_ball_lt : volume (Metric.ball (0 : R2) ‖x₀‖) < volume Ω := by
    rw [volume_ball_R2 0 (norm_nonneg x₀), ← ENNReal.ofReal_toReal hf.ne]
    apply (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hp.ne' hf.ne)).mpr
    have hsq : ‖x₀‖ ^ 2 < a ^ 2 := by
      have := sq_lt_sq' (by linarith [norm_nonneg x₀, ha_pos]) hx₀_lt
      exact this
    have ha_sq : a ^ 2 = volume.real Ω / Real.pi := Real.sq_sqrt (by positivity)
    rw [ha_sq] at hsq
    have hmul := mul_lt_mul_of_pos_left hsq Real.pi_pos
    rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at hmul
  have hcontra : volume Ω ≤ volume (Metric.ball (0 : R2) ‖x₀‖) := by
    calc volume Ω ≤ volume {y : R2 | t < v y} := hΩ_le
      _ = volume {y : R2 | t < v_star y} := (hequi t ht_pos).symm
      _ ≤ volume (Metric.ball (0 : R2) ‖x₀‖) := measure_mono hsub_ball
  exact not_lt_of_ge hcontra hvol_ball_lt

/-- **Theorem 2(d) radial center-shift pointwise inter-disk distance increase (TeX line 403):**
For $N \ge 2$ disjoint congruent circular disks $B(c_k, a)$ ($a > 0$, $\|c_j - c_k\| > 2a$ for $j \ne k$),
shifting the centers radially via $c_k(t) = (1 + t) c_k$ ($t > 0$):
1. Strictly increases every inter-disk pairwise distance, with exact strictly positive inner product
   $(c_j - c_k) \cdot (x - y) > 0$ for all $x \in B(c_j, a)$ and $y \in B(c_k, a)$ ($j \ne k$).
2. Gives strictly negative derivative $\left.\frac{d}{dt}\right|_{t=0} \|(x + t c_j) - (y + t c_k)\|^{-1}
   = -\frac{(c_j - c_k) \cdot (x - y)}{\|x - y\|^3} < 0$.
See `Paper.thm_2d_disk_array_energy_drop` for the integrated Coulomb energy drop and $K'(0) > 0$. -/
theorem disk_array_radial_shift_interdisk_pos {a : ℝ} {c₁ c₂ x y : R2}
    (ha : 0 < a) (hsep : 2 * a < ‖c₁ - c₂‖)
    (hx : x ∈ Metric.ball c₁ a) (hy : y ∈ Metric.ball c₂ a) :
    0 < inner ℝ (c₁ - c₂) (x - y) ∧
    0 < ‖x - y‖ ∧
    (∀ t : ℝ, 0 < t → ‖x - y‖ < ‖(x + t • c₁) - (y + t • c₂)‖) ∧
    HasDerivAt (fun t : ℝ => (‖(x + t • c₁) - (y + t • c₂)‖)⁻¹)
      (-(inner ℝ (c₁ - c₂) (x - y)) / ‖x - y‖ ^ 3) 0 := by
  have hx' : ‖x - c₁‖ < a := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hy' : ‖y - c₂‖ < a := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hdiff_split : x - y = (c₁ - c₂) + ((x - c₁) - (y - c₂)) := by abel
  have herr_lt : ‖(x - c₁) - (y - c₂)‖ < 2 * a := by
    calc ‖(x - c₁) - (y - c₂)‖ ≤ ‖x - c₁‖ + ‖y - c₂‖ := norm_sub_le _ _
      _ < a + a := add_lt_add hx' hy'
      _ = 2 * a := by ring
  have hnorm_c : 0 < ‖c₁ - c₂‖ := lt_trans (by positivity) hsep
  have hinner_pos : 0 < inner ℝ (c₁ - c₂) (x - y) := by
    rw [hdiff_split, inner_add_right, real_inner_self_eq_norm_sq]
    have hcs : |inner ℝ (c₁ - c₂) ((x - c₁) - (y - c₂))| ≤
        ‖c₁ - c₂‖ * ‖(x - c₁) - (y - c₂)‖ := abs_real_inner_le_norm _ _
    have hlt : ‖c₁ - c₂‖ * ‖(x - c₁) - (y - c₂)‖ < ‖c₁ - c₂‖ ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_left (lt_trans herr_lt hsep) hnorm_c
    linarith [(abs_le.mp hcs).1]
  have hxy_pos : 0 < ‖x - y‖ := by
    by_contra hle
    have h0 : x - y = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hle) (norm_nonneg _))
    rw [h0, inner_zero_right] at hinner_pos
    exact lt_irrefl 0 hinner_pos
  have hsq_eq : ∀ t : ℝ,
      ‖(x + t • c₁) - (y + t • c₂)‖ ^ 2 =
        ‖x - y‖ ^ 2 + 2 * t * inner ℝ (c₁ - c₂) (x - y) + t ^ 2 * ‖c₁ - c₂‖ ^ 2 := by
    intro t
    have hvec : (x + t • c₁) - (y + t • c₂) = (x - y) + t • (c₁ - c₂) := by
      rw [smul_sub]; abel
    rw [hvec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm (c₁ - c₂) (x - y)]
    ring
  have hstrict : ∀ t : ℝ, 0 < t → ‖x - y‖ < ‖(x + t • c₁) - (y + t • c₂)‖ := by
    intro t ht
    have hsq_lt : ‖x - y‖ ^ 2 < ‖(x + t • c₁) - (y + t • c₂)‖ ^ 2 := by
      rw [hsq_eq t]
      nlinarith [sq_nonneg (t * ‖c₁ - c₂‖)]
    nlinarith [norm_nonneg (x - y), norm_nonneg ((x + t • c₁) - (y + t • c₂))]
  have hderiv_sq : HasDerivAt (fun t : ℝ => ‖(x + t • c₁) - (y + t • c₂)‖ ^ 2)
      (2 * inner ℝ (c₁ - c₂) (x - y)) 0 := by
    have heq : (fun t : ℝ => ‖(x + t • c₁) - (y + t • c₂)‖ ^ 2) =
        fun t => ‖x - y‖ ^ 2 + 2 * t * inner ℝ (c₁ - c₂) (x - y) + t ^ 2 * ‖c₁ - c₂‖ ^ 2 :=
      funext hsq_eq
    rw [heq]
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (inner ℝ (c₁ - c₂) (x - y))
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖c₁ - c₂‖ ^ 2)
    have h3 := (h1.const_add (‖x - y‖ ^ 2)).add h2
    convert h3 using 1
    simp
  have hderiv_norm : HasDerivAt (fun t : ℝ => ‖(x + t • c₁) - (y + t • c₂)‖)
      (inner ℝ (c₁ - c₂) (x - y) / ‖x - y‖) 0 := by
    have heq : (fun t : ℝ => ‖(x + t • c₁) - (y + t • c₂)‖) =
        fun t => (‖(x + t • c₁) - (y + t • c₂)‖ ^ 2) ^ ((1 : ℝ) / 2) :=
      funext fun t => by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    have hne : ‖(x + (0 : ℝ) • c₁) - (y + (0 : ℝ) • c₂)‖ ^ 2 ≠ 0 := by
      simp [hxy_pos.ne']
    have h0 : ‖(x + (0 : ℝ) • c₁) - (y + (0 : ℝ) • c₂)‖ = ‖x - y‖ := by simp
    have hs := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hne)).comp 0 hderiv_sq
    change HasDerivAt ((fun z : ℝ => z ^ ((1 : ℝ) / 2)) ∘
      (fun t : ℝ => ‖(x + t • c₁) - (y + t • c₂)‖ ^ 2)) _ 0
    convert hs using 1
    rw [h0]
    have hrpow : (‖x - y‖ ^ 2) ^ ((1 : ℝ) / 2 - 1) = ‖x - y‖⁻¹ := by
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    rw [hrpow]
    field_simp [hxy_pos.ne']
  have hderiv_inv : HasDerivAt (fun t : ℝ => (‖(x + t • c₁) - (y + t • c₂)‖)⁻¹)
      (-(inner ℝ (c₁ - c₂) (x - y)) / ‖x - y‖ ^ 3) 0 := by
    have hne : ‖(x + (0 : ℝ) • c₁) - (y + (0 : ℝ) • c₂)‖ ≠ 0 := by simp [hxy_pos.ne']
    have hi := hderiv_norm.inv hne
    convert hi using 1
    simp only [zero_smul, add_zero]
    field_simp [hxy_pos.ne']
  exact ⟨hinner_pos, hxy_pos, hstrict, hderiv_inv⟩

end AdhesionContactLaw
