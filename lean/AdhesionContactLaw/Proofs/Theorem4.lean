module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.Theorem1
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

namespace AdhesionContactLaw

/-! ### Theorem 4a — Exact Intrinsic Gagliardo–Slobodeckij Lower Bound & Full-Contact Equality -/

/-- **Theorem 4a (Exact Non-Gaussian Intrinsic Roughness Energy Lower Bound, eq. (4.1)):**
For *every* measurable contact set $\Omega \subset \mathbb{R}^2$ and *every* function
$h : \mathbb{R}^2 \to \mathbb{R}$, with zero Gaussian, stationarity, or mean-field assumptions,
$U_{\mathrm{Gag}}(\Omega; h) \le U_{\mathrm{rough}}(\Omega; h)$ in `ENNReal`,
with **exact equality** $U_{\mathrm{rough}}(\mathbb{R}^2; h) = U_{\mathrm{Gag}}(\mathbb{R}^2; h)$ at full contact. -/
theorem theorem_4a_gagliardo_floor (E_star : ℝ) (Ω : Set R2) (h : R2 → ℝ) :
    U_gagENN E_star Ω h ≤ U_roughENN E_star Ω h ∧
    (Measurable h → U_roughENN E_star Set.univ h = U_gagENN E_star Set.univ h) := by
  have hfloor : U_gagENN E_star Ω h ≤ U_roughENN E_star Ω h := by
    unfold U_roughENN U_elENN U_gagENN gagliardoEnergyENN
    apply le_iInf; intro d
    apply le_iInf; intro v
    apply le_iInf; intro _hv_m
    apply le_iInf; intro hv
    apply mul_le_mul_right
    -- First restrict outer and inner integrals from univ to Ω
    have hmono : ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3) ≤
        ∫⁻ x in Set.univ, ∫⁻ y in Set.univ, ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3) := by
      refine le_trans ?_ (lintegral_mono_set (Set.subset_univ Ω))
      apply lintegral_mono
      intro x
      exact lintegral_mono_set (Set.subset_univ Ω)
    -- On Ω × Ω, v = d - h a.e., so (v x - v y)^2 = (h x - h y)^2 a.e.!
    have hae_eq : ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) =
        ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3) := by
      apply lintegral_congr_ae
      filter_upwards [hv] with x hx
      apply lintegral_congr_ae
      filter_upwards [hv] with y hy
      rw [hx, hy]
      congr 2
      ring
    rw [hae_eq]
    exact hmono
  refine ⟨hfloor, ?_⟩
  intro hh_m
  apply le_antisymm
  · -- Full-contact upper bound: choose d = 0, v = -h (measurable since h is measurable)
    unfold U_roughENN U_elENN U_gagENN gagliardoEnergyENN
    have htriv : ∀ᵐ x ∂(volume.restrict (Set.univ : Set R2)), -h x = 0 - h x :=
      Eventually.of_forall (fun x => by ring)
    calc
      (⨅ (d : ℝ) (v : R2 → ℝ) (_ : Measurable v) (_ : ∀ᵐ x ∂(volume.restrict (Set.univ : Set R2)), v x = d - h x),
          ENNReal.ofReal (E_star / (16 * Real.pi)) *
            ∫⁻ x in (Set.univ : Set R2), ∫⁻ y in (Set.univ : Set R2),
              ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3))
          ≤ ENNReal.ofReal (E_star / (16 * Real.pi)) *
              ∫⁻ x in (Set.univ : Set R2), ∫⁻ y in (Set.univ : Set R2),
                ENNReal.ofReal (((-h x) - (-h y)) ^ 2 / ‖x - y‖ ^ 3) :=
            le_trans (iInf_le _ (0 : ℝ))
              (le_trans (iInf_le _ (fun x : R2 => -h x))
                (le_trans (iInf_le _ hh_m.neg) (iInf_le _ htriv)))
      _ = ENNReal.ofReal (E_star / (16 * Real.pi)) *
              ∫⁻ x in (Set.univ : Set R2), ∫⁻ y in (Set.univ : Set R2),
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) := by
            congr 1
            apply lintegral_congr; intro x
            apply lintegral_congr; intro y
            congr 2; ring
  · unfold U_roughENN U_elENN U_gagENN gagliardoEnergyENN
    apply le_iInf; intro d
    apply le_iInf; intro v
    apply le_iInf; intro _hv_m
    apply le_iInf; intro hv
    apply mul_le_mul_right
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hv] with x hx
    apply lintegral_congr_ae
    filter_upwards [hv] with y hy
    rw [hx, hy]
    congr 2
    ring

/-- Theorem 4a effective work of adhesion ceiling (eq. (4.2)):
whenever $0 < |\Omega| < \infty$ and $U_{\mathrm{rough}}(\Omega) < \infty$,
$w - U_{\mathrm{rough}}(\Omega)/|\Omega| \le w - U_{\mathrm{Gag}}(\Omega; h)/|\Omega|$. -/
theorem theorem_4a_weff_ceiling {E_star w : ℝ} {Ω : Set R2} {h : R2 → ℝ}
    (hΩ_pos : 0 < (volume Ω).toReal) (hfin : U_roughENN E_star Ω h ≠ ⊤) :
    w - (U_roughENN E_star Ω h).toReal / (volume Ω).toReal ≤
      w - U_gag E_star Ω h / (volume Ω).toReal := by
  have hle : U_gag E_star Ω h ≤ (U_roughENN E_star Ω h).toReal := by
    unfold U_gag
    exact ENNReal.toReal_mono hfin (theorem_4a_gagliardo_floor E_star Ω h).1
  have hdiv : U_gag E_star Ω h / (volume Ω).toReal ≤
      (U_roughENN E_star Ω h).toReal / (volume Ω).toReal :=
    div_le_div_of_nonneg_right hle (le_of_lt hΩ_pos)
  linarith

/-! ### Theorem 4b — Deterministic H ≤ 1/2 Adhesion Destruction (Lebesgue Density + Dyadic Annuli + Tonelli) -/

/-- Exact 2D volume of a Euclidean ball in `R2 = EuclideanSpace ℝ (Fin 2)`:
`volume (Metric.ball x r) = ENNReal.ofReal (π * r^2)` for `0 ≤ r`. -/
lemma volume_ball_R2 (x : R2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num
  rw [show ((2 : ℕ) : ℝ) / 2 + 1 = (2 : ℝ) / 2 + 1 from rfl, hG, div_one]
  rw [← ENNReal.ofReal_pow hr 2, Real.sq_sqrt (le_of_lt Real.pi_pos),
      ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- For every measurable set `Ω : Set R2` and radius `r : ℝ`, the ball-intersection measure
`x ↦ volume (Metric.ball x r ∩ Ω)` is measurable. -/
lemma measurable_volume_ball_inter {Ω : Set R2} (hΩ : MeasurableSet Ω) (r : ℝ) :
    Measurable (fun x : R2 => volume (Metric.ball x r ∩ Ω)) := by
  have hS : MeasurableSet {p : R2 × R2 | dist p.2 p.1 < r ∧ p.2 ∈ Ω} := by
    have h1 : MeasurableSet {p : R2 × R2 | dist p.2 p.1 < r} :=
      isOpen_lt (continuous_snd.dist continuous_fst) continuous_const |>.measurableSet
    have h2 : MeasurableSet {p : R2 × R2 | p.2 ∈ Ω} := hΩ.preimage measurable_snd
    exact h1.inter h2
  have hind : Measurable (fun p : R2 × R2 =>
      ({p : R2 × R2 | dist p.2 p.1 < r ∧ p.2 ∈ Ω}).indicator (fun _ => (1 : ENNReal)) p) :=
    measurable_const.indicator hS
  have hlint : Measurable (fun x : R2 =>
      ∫⁻ y : R2, ({p : R2 × R2 | dist p.2 p.1 < r ∧ p.2 ∈ Ω}).indicator (fun _ => (1 : ENNReal)) (x, y)) :=
    hind.lintegral_prod_right'
  have hfun_eq : (fun x : R2 => volume (Metric.ball x r ∩ Ω)) =
      (fun x : R2 =>
        ∫⁻ y : R2, ({p : R2 × R2 | dist p.2 p.1 < r ∧ p.2 ∈ Ω}).indicator (fun _ => (1 : ENNReal)) (x, y)) := by
    ext x
    have heq : (fun y : R2 =>
        ({p : R2 × R2 | dist p.2 p.1 < r ∧ p.2 ∈ Ω}).indicator (fun _ => (1 : ENNReal)) (x, y)) =
        (Metric.ball x r ∩ Ω).indicator (fun _ => (1 : ENNReal)) := by
      ext y
      by_cases hy : dist y x < r ∧ y ∈ Ω
      · simp [Set.indicator_of_mem, Metric.mem_ball, hy]
      · simp [Set.indicator_of_notMem, Metric.mem_ball, hy]
    rw [heq, lintegral_indicator ((Metric.isOpen_ball.measurableSet).inter hΩ), setLIntegral_one]
  rw [hfun_eq]
  exact hlint

/-- **Measurability of the Lebesgue-density core `densityCore Ω δ` (eliminating `hcore_meas`):**
For every measurable set `Ω : Set R2` and every `δ : ℝ`, `densityCore Ω δ` is measurable. -/
theorem measurableSet_densityCore {Ω : Set R2} (hΩ : MeasurableSet Ω) (δ : ℝ) :
    MeasurableSet (densityCore Ω δ) := by
  by_cases hδ : δ ≤ 0
  · have heq : densityCore Ω δ = Ω := by
      ext x; simp only [densityCore, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _ r hr hrδ; linarith
    rw [heq]; exact hΩ
  push Not at hδ
  have hS : ∀ r : ℝ, MeasurableSet {x : R2 | ENNReal.ofReal ((1 / 2) * Real.pi * r ^ 2) ≤
      volume (Metric.ball x r ∩ Ω)} := fun r =>
    measurableSet_le measurable_const (measurable_volume_ball_inter hΩ r)
  have heq : densityCore Ω δ =
      Ω ∩ (⋂ (q : ℚ), ⋂ (_ : 0 < (q : ℝ) ∧ (q : ℝ) ≤ δ),
        {x : R2 | ENNReal.ofReal ((1 / 2) * Real.pi * (q : ℝ) ^ 2) ≤
          volume (Metric.ball x (q : ℝ) ∩ Ω)}) ∩
        {x : R2 | ENNReal.ofReal ((1 / 2) * Real.pi * δ ^ 2) ≤ volume (Metric.ball x δ ∩ Ω)} := by
    ext x
    simp only [densityCore, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hxΩ, hdens⟩
      exact ⟨⟨hxΩ, fun q hq => hdens (q : ℝ) hq.1 hq.2⟩, hdens δ hδ le_rfl⟩
    · rintro ⟨⟨hxΩ, hrat⟩, hδ_mem⟩
      refine ⟨hxΩ, fun r hr0 hrδ => ?_⟩
      rcases eq_or_lt_of_le hrδ with rfl | hrlt
      · exact hδ_mem
      · -- Approximate r from below by rationals q ∈ (0, r)
        by_contra hnot
        push Not at hnot
        have hcont : ContinuousAt (fun t : ℝ => ENNReal.ofReal ((1 / 2) * Real.pi * t ^ 2)) r :=
          ENNReal.continuous_ofReal.continuousAt.comp
            ((continuous_const.mul (continuous_pow 2)).continuousAt)
        have hlt_nhds : ∀ᶠ t in 𝓝 r,
            volume (Metric.ball x r ∩ Ω) < ENNReal.ofReal ((1 / 2) * Real.pi * t ^ 2) :=
          hcont.eventually (Ioi_mem_nhds hnot)
        rw [Metric.eventually_nhds_iff] at hlt_nhds
        rcases hlt_nhds with ⟨ε, hε, hball⟩
        set lo := max (r - ε) 0
        have hlo_lt : lo < r := max_lt (by linarith) hr0
        rcases exists_rat_btwn hlo_lt with ⟨q, hq_lo, hq_lt⟩
        have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
        have hq_le_δ : (q : ℝ) ≤ δ := le_trans (le_of_lt hq_lt) hrδ
        have hq_dist : dist (q : ℝ) r < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq_lt)]
          have : r - ε < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
          linarith
        have hgt := hball hq_dist
        have hle1 := hrat q ⟨hq_pos, hq_le_δ⟩
        have hle2 : volume (Metric.ball x (q : ℝ) ∩ Ω) ≤ volume (Metric.ball x r ∩ Ω) :=
          measure_mono (Set.inter_subset_inter_left Ω (Metric.ball_subset_ball (le_of_lt hq_lt)))
        exact not_lt_of_ge (le_trans hle1 hle2) hgt
  rw [heq]
  have hrat_meas : MeasurableSet (⋂ (q : ℚ), ⋂ (_ : 0 < (q : ℝ) ∧ (q : ℝ) ≤ δ),
      {x : R2 | ENNReal.ofReal ((1 / 2) * Real.pi * (q : ℝ) ^ 2) ≤
        volume (Metric.ball x (q : ℝ) ∩ Ω)}) :=
    MeasurableSet.iInter fun (q : ℚ) => MeasurableSet.iInter fun (_ : 0 < (q : ℝ) ∧ (q : ℝ) ≤ δ) => hS (q : ℝ)
  exact (hΩ.inter hrat_meas).inter (hS δ)

/-- **Lebesgue Density Theorem for `densityCore` (Theorem 4b Step 1, via Besicovitch covering):**
For every measurable contact patch `Ω : Set R2` with `0 < volume Ω`, there exists `δ > 0`
such that the Lebesgue-density core `densityCore Ω δ` has strictly positive 2D Lebesgue measure. -/
theorem exists_pos_volume_densityCore {Ω : Set R2} (hΩ : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < volume (densityCore Ω δ) := by
  have hbes := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure R2) Ω
  -- Closed ball and open ball have the same intersection measure with Ω (sphere has measure 0)
  have hball_eq : ∀ (x : R2) (r : ℝ),
      volume (Ω ∩ Metric.closedBall x r) = volume (Metric.ball x r ∩ Ω) := by
    intro x r
    apply le_antisymm
    · have hsub : Ω ∩ Metric.closedBall x r ⊆ (Metric.ball x r ∩ Ω) ∪ Metric.sphere x r := by
        intro y ⟨hyΩ, hyc⟩
        by_cases hyb : y ∈ Metric.ball x r
        · exact Or.inl ⟨hyb, hyΩ⟩
        · right
          rw [Metric.mem_sphere]
          have hle : dist y x ≤ r := Metric.mem_closedBall.mp hyc
          have hge : r ≤ dist y x := not_lt.mp (by simpa [Metric.mem_ball] using hyb)
          exact le_antisymm hle hge
      calc
        volume (Ω ∩ Metric.closedBall x r)
            ≤ volume ((Metric.ball x r ∩ Ω) ∪ Metric.sphere x r) := measure_mono hsub
        _ ≤ volume (Metric.ball x r ∩ Ω) + volume (Metric.sphere x r) := measure_union_le _ _
        _ = volume (Metric.ball x r ∩ Ω) := by
              rw [Measure.addHaar_sphere (volume : Measure R2) x r, add_zero]
    · exact measure_mono (fun y ⟨hyb, hyΩ⟩ => ⟨hyΩ, Metric.ball_subset_closedBall hyb⟩)
  -- For a.e. x ∈ Ω, x ∈ ⋃ n : ℕ, densityCore Ω (1 / (n + 1 : ℝ))
  have hae_union : ∀ᵐ x ∂(volume.restrict Ω),
      x ∈ ⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1)) := by
    have hmem : ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω := ae_restrict_mem hΩ
    filter_upwards [hmem, hbes] with x hxΩ hlim
    have h12 : (1 / 2 : ENNReal) < 1 := by
      rw [one_div]
      exact ENNReal.inv_lt_one.mpr (by norm_num)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (1 / 2 : ENNReal) < volume (Ω ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) :=
      hlim.eventually (Ioi_mem_nhds h12)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, hxΩ, fun r hr0 hrn => ?_⟩
    have hr_mem : dist r 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
      exact lt_of_le_of_lt hrn hn
    have hgt := hball hr_mem hr0
    rw [hball_eq x r, Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure R2) x r,
        volume_ball_R2 x (le_of_lt hr0)] at hgt
    have hvol_pos : (0 : ENNReal) < ENNReal.ofReal (Real.pi * r ^ 2) :=
      ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hr0))
    have hle_div : (1 / 2 : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2) ≤
        volume (Metric.ball x r ∩ Ω) := by
      have hle' := le_of_lt hgt
      have hmul := mul_le_mul_left hle' (ENNReal.ofReal (Real.pi * r ^ 2))
      rwa [ENNReal.div_mul_cancel (ne_of_gt hvol_pos) ENNReal.ofReal_ne_top] at hmul
    have hhalf : ENNReal.ofReal ((1 / 2) * Real.pi * r ^ 2) =
        (1 / 2 : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rwa [hhalf]
  -- If every densityCore Ω (1 / (n + 1)) had measure 0, then Ω would have measure 0
  by_contra hall
  push Not at hall
  have hzero_n : ∀ n : ℕ, volume (densityCore Ω (1 / ((n : ℝ) + 1))) = 0 := fun n =>
    le_antisymm (hall (1 / ((n : ℝ) + 1)) (by positivity)) zero_le
  have hzero_u : volume (⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1))) = 0 :=
    measure_iUnion_null hzero_n
  have hcompl : volume.restrict Ω ((⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1)))ᶜ) = 0 :=
    ae_iff.mp hae_union
  have hle_Ω : volume Ω ≤ volume (⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1))) +
      volume (Ω ∩ (⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1)))ᶜ) := by
    calc
      volume Ω = volume ((Ω ∩ ⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1))) ∪
          (Ω ∩ (⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1)))ᶜ)) := by
            rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      _ ≤ volume (Ω ∩ ⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1))) +
          volume (Ω ∩ (⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1)))ᶜ) := measure_union_le _ _
      _ ≤ volume (⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1))) +
          volume (Ω ∩ (⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1)))ᶜ) :=
            add_le_add_left (measure_mono Set.inter_subset_right) _
  have hcompl' : volume (Ω ∩ (⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1)))ᶜ) = 0 := by
    have hmu : MeasurableSet ((⋃ n : ℕ, densityCore Ω (1 / ((n : ℝ) + 1)))ᶜ) :=
      (MeasurableSet.iUnion fun n => measurableSet_densityCore hΩ _).compl
    rw [Measure.restrict_apply hmu, Set.inter_comm] at hcompl
    exact hcompl
  rw [hzero_u, hcompl', add_zero] at hle_Ω
  exact (ne_of_gt hΩ_pos) (le_antisymm hle_Ω zero_le)

/-- **Lebesgue Density Limit $|E_\delta| \to |\Omega|$ as $\delta \to 0^+$ (Theorem 4b Step 1):**
For every measurable set $\Omega \subset \mathbb{R}^2$,
`Tendsto (fun δ => volume (densityCore Ω δ)) (𝓝[>] 0) (𝓝 (volume Ω))`. -/
theorem tendsto_volume_densityCore {Ω : Set R2} (hΩ : MeasurableSet Ω) :
    Tendsto (fun δ : ℝ => volume (densityCore Ω δ)) (𝓝[>] (0 : ℝ)) (𝓝 (volume Ω)) := by
  have hbes := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure R2) Ω
  have hball_eq : ∀ (x : R2) (r : ℝ),
      volume (Ω ∩ Metric.closedBall x r) = volume (Metric.ball x r ∩ Ω) := by
    intro x r
    apply le_antisymm
    · have hsub : Ω ∩ Metric.closedBall x r ⊆ (Metric.ball x r ∩ Ω) ∪ Metric.sphere x r := by
        intro y ⟨hyΩ, hyc⟩
        by_cases hyb : y ∈ Metric.ball x r
        · exact Or.inl ⟨hyb, hyΩ⟩
        · right
          rw [Metric.mem_sphere]
          exact le_antisymm (Metric.mem_closedBall.mp hyc)
            (not_lt.mp (by simpa [Metric.mem_ball] using hyb))
      calc volume (Ω ∩ Metric.closedBall x r)
          ≤ volume ((Metric.ball x r ∩ Ω) ∪ Metric.sphere x r) := measure_mono hsub
        _ ≤ volume (Metric.ball x r ∩ Ω) + volume (Metric.sphere x r) := measure_union_le _ _
        _ = volume (Metric.ball x r ∩ Ω) := by
            rw [Measure.addHaar_sphere (volume : Measure R2) x r, add_zero]
    · exact measure_mono (fun y ⟨hyb, hyΩ⟩ => ⟨hyΩ, Metric.ball_subset_closedBall hyb⟩)
  let E : ℕ → Set R2 := fun n => densityCore Ω (1 / ((n : ℝ) + 1))
  have hE_mono : Monotone E := by
    intro i j hij x ⟨hxΩ, hdens⟩
    refine ⟨hxΩ, fun r hr0 hrj => hdens r hr0 (le_trans hrj ?_)⟩
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hE_sub : (⋃ n : ℕ, E n) ⊆ Ω := Set.iUnion_subset fun n _ hx => hx.1
  have hae_union : ∀ᵐ x ∂(volume.restrict Ω), x ∈ ⋃ n : ℕ, E n := by
    have hmem : ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω := ae_restrict_mem hΩ
    filter_upwards [hmem, hbes] with x hxΩ hlim
    have h12 : (1 / 2 : ENNReal) < 1 := by
      rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (1 / 2 : ENNReal) < volume (Ω ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) :=
      hlim.eventually (Ioi_mem_nhds h12)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hball⟩
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, hxΩ, fun r hr0 hrn => ?_⟩
    have hr_mem : dist r 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact lt_of_le_of_lt hrn hn
    have hgt := hball hr_mem hr0
    rw [hball_eq x r, Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure R2) x r,
        volume_ball_R2 x (le_of_lt hr0)] at hgt
    have hvol_pos : (0 : ENNReal) < ENNReal.ofReal (Real.pi * r ^ 2) :=
      ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hr0))
    have hle_div : (1 / 2 : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2) ≤
        volume (Metric.ball x r ∩ Ω) := by
      have hmul := mul_le_mul_left (le_of_lt hgt) (ENNReal.ofReal (Real.pi * r ^ 2))
      rwa [ENNReal.div_mul_cancel (ne_of_gt hvol_pos) ENNReal.ofReal_ne_top] at hmul
    have hhalf : ENNReal.ofReal ((1 / 2) * Real.pi * r ^ 2) =
        (1 / 2 : ENNReal) * ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rwa [hhalf]
  have hvol_union : volume (⋃ n : ℕ, E n) = volume Ω := by
    apply le_antisymm (measure_mono hE_sub)
    have hcompl : volume.restrict Ω ((⋃ n : ℕ, E n)ᶜ) = 0 := ae_iff.mp hae_union
    have hmu : MeasurableSet ((⋃ n : ℕ, E n)ᶜ) :=
      (MeasurableSet.iUnion fun n => measurableSet_densityCore hΩ _).compl
    rw [Measure.restrict_apply hmu, Set.inter_comm] at hcompl
    calc volume Ω = volume ((Ω ∩ ⋃ n : ℕ, E n) ∪ (Ω ∩ (⋃ n : ℕ, E n)ᶜ)) := by
          rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      _ ≤ volume (Ω ∩ ⋃ n : ℕ, E n) + volume (Ω ∩ (⋃ n : ℕ, E n)ᶜ) := measure_union_le _ _
      _ ≤ volume (⋃ n : ℕ, E n) + 0 := add_le_add (measure_mono Set.inter_subset_right) (le_of_eq hcompl)
      _ = volume (⋃ n : ℕ, E n) := add_zero _
  have hseq : Tendsto (fun n : ℕ => volume (E n)) atTop (𝓝 (volume Ω)) := by
    rw [← hvol_union]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hE_mono
  -- Squeeze volume (densityCore Ω δ) between volume (E n) and volume Ω via OrderTopology
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases (hseq.eventually (Ioi_mem_nhds ha)).exists with ⟨n, hn⟩
    have hmem : Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with δ hδ
    have hsub : E n ⊆ densityCore Ω δ := fun x ⟨hxΩ, hdens⟩ =>
      ⟨hxΩ, fun r hr0 hrδ => hdens r hr0 (le_trans hrδ (le_of_lt hδ.2))⟩
    exact lt_of_lt_of_le hn (measure_mono hsub)
  · exact Eventually.of_forall fun δ => lt_of_le_of_lt (measure_mono (fun _ hx => hx.1)) hb

/-- **Bounded-Domain $L^2(\Omega)$ Embedding from Finite Gagliardo Energy (Theorem 4b(i)):**
If $\Omega \subset \mathbb{R}^2$ is measurable and bounded (`Bornology.IsBounded Ω`) and
$h : \mathbb{R}^2 \to \mathbb{R}$ is measurable with `gagliardoEnergyENN Ω h < ⊤`,
then $h \in L^2(\Omega)$ (`MemLp h 2 (volume.restrict Ω)`). -/
theorem memLp_two_of_gagliardoEnergyENN_lt_top {Ω : Set R2} {h : R2 → ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hh_m : Measurable h) (hfin : gagliardoEnergyENN Ω h < ⊤) :
    MemLp h 2 (volume.restrict Ω) := by
  by_cases hvol0 : volume Ω = 0
  · rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ENNReal) ≤ 2),
        Measure.restrict_eq_zero.mpr hvol0]
    simp
  · have hμ_ne0 : volume.restrict Ω ≠ 0 := by
      intro h0; exact hvol0 (Measure.restrict_eq_zero.mp h0)
    -- Boundedness gives a uniform diameter bound D > 0 and finite measure volume Ω < ⊤
    rcases hΩ_bdd.subset_closedBall (0 : R2) with ⟨R, hR⟩
    have hΩ_fin : volume Ω < ⊤ :=
      lt_of_le_of_lt (measure_mono hR) (measure_closedBall_lt_top)
    set D : ℝ := 2 * max R 0 + 1
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hdist_le : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D := by
      intro x hx y hy
      have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hy' : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ R + R := add_le_add hx' hy'
        _ ≤ D := by dsimp only [D]; linarith [le_max_left R 0]
    -- Since gagliardoEnergyENN Ω h < ⊤, there exists x₀ ∈ Ω with finite inner integral
    have hae_fin : ∀ᵐ x ∂(volume.restrict Ω),
        (∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)) < ⊤ := by
      refine ae_lt_top ?_ (ne_of_lt hfin)
      have hm : Measurable (fun p : R2 × R2 =>
          ENNReal.ofReal ((h p.1 - h p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3)) :=
        (((hh_m.comp measurable_fst).sub (hh_m.comp measurable_snd)).pow_const 2 |>.div
          (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal
      exact hm.lintegral_prod_right'
    have hne_ae : (ae (volume.restrict Ω)).NeBot := ae_neBot.mpr hμ_ne0
    rcases (hae_fin.and (ae_restrict_mem hΩ_meas)).exists with ⟨x₀, hx₀_fin, hx₀_mem⟩
    -- Compare ∫⁻ y in Ω, ofReal ((h y - h x₀)^2) with D^3 * inner integral at x₀
    have hdiff_fin : (∫⁻ y in Ω, ENNReal.ofReal ((h y - h x₀) ^ 2)) < ⊤ := by
      have hle : (∫⁻ y in Ω, ENNReal.ofReal ((h y - h x₀) ^ 2)) ≤
          ENNReal.ofReal (D ^ 3) * ∫⁻ y in Ω, ENNReal.ofReal ((h x₀ - h y) ^ 2 / ‖x₀ - y‖ ^ 3) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_mono_ae' hΩ_meas
        filter_upwards with y hy
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hxy : x₀ = y
        · subst hxy; simp
        · have hnorm_pos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have hpow_le : ‖x₀ - y‖ ^ 3 ≤ D ^ 3 :=
            pow_le_pow_left₀ (le_of_lt hnorm_pos) (hdist_le x₀ hx₀_mem y hy) 3
          have hsq : (h y - h x₀) ^ 2 = (h x₀ - h y) ^ 2 := by ring
          rw [hsq, mul_div_assoc', le_div_iff₀ (pow_pos hnorm_pos 3), mul_comm (D ^ 3)]
          exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀_fin)
    -- Therefore y ↦ h y - h x₀ is in L²(volume.restrict Ω)
    have hmem_diff : MemLp (fun y : R2 => h y - h x₀) 2 (volume.restrict Ω) := by
      have hm_diff : Measurable (fun y : R2 => h y - h x₀) := hh_m.sub measurable_const
      rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ENNReal) ≤ 2)]
      rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
          hm_diff.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
      have hexp : (2 : ENNReal).toReal = 2 := by norm_num
      rw [hexp]
      have heq : ∫⁻ y in Ω, ‖h y - h x₀‖ₑ ^ (2 : ℝ) = ∫⁻ y in Ω, ENNReal.ofReal ((h y - h x₀) ^ 2) := by
        apply lintegral_congr; intro y
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [heq]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt hdiff_fin)
    have hmem_const : MemLp (fun _ : R2 => h x₀) 2 (volume.restrict Ω) := by
      have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact memLp_const (h x₀)
    have hsum := hmem_diff.add hmem_const
    convert hsum using 1
    ext y; simp

/-- **Theorem 4b(i) (Zero-assumption necessary condition for thermodynamic adhesion):**
If a finite-measure patch $\Omega$ is thermodynamically adhered ($U_{\mathrm{rough}}(\Omega) \le w |\Omega|$)
with $E^* > 0$, then $[h]_{H^{1/2}(\Omega)}^2 \le \frac{16\pi w}{E^*} |\Omega|$. -/
theorem theorem_4b_necessary_H12 {E_star w : ℝ} (hE : 0 < E_star) (_hw : 0 ≤ w)
    {Ω : Set R2} {h : R2 → ℝ}
    (h_adhered : U_roughENN E_star Ω h ≤ ENNReal.ofReal w * volume Ω) :
    gagliardoEnergyENN Ω h ≤ ENNReal.ofReal (16 * Real.pi * w / E_star) * volume Ω := by
  have h1 : U_gagENN E_star Ω h ≤ ENNReal.ofReal w * volume Ω :=
    le_trans (theorem_4a_gagliardo_floor E_star Ω h).1 h_adhered
  unfold U_gagENN at h1
  have hc_pos : 0 < E_star / (16 * Real.pi) := by positivity
  have hinv : ENNReal.ofReal (16 * Real.pi / E_star) * ENNReal.ofReal (E_star / (16 * Real.pi)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have : (16 * Real.pi / E_star) * (E_star / (16 * Real.pi)) = 1 := by
      field_simp [ne_of_gt hE, ne_of_gt Real.pi_pos]
    rw [this, ENNReal.ofReal_one]
  have hmul := mul_le_mul_right h1 (ENNReal.ofReal (16 * Real.pi / E_star))
  rw [← mul_assoc, hinv, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmul
  have hrew : 16 * Real.pi / E_star * w = 16 * Real.pi * w / E_star := by ring
  rwa [hrew] at hmul

/-- **Theorem 4b Step 3 (Dyadic-Annulus Measure Lower Bound):**
For every $\mathbf{x} \in E_\delta$ and every dyadic scale $k \in \mathbb{N}$,
$|A_k(\mathbf{x}) \cap \Omega| \ge \frac{\pi}{4} r_k^2$. -/
theorem dyadicAnnulus_measure_ge {Ω : Set R2} {δ : ℝ} (hδ : 0 < δ)
    {x : R2} (hx : x ∈ densityCore Ω δ) (k : ℕ) :
    ENNReal.ofReal ((1 / 4) * Real.pi * dyadicRadius δ k ^ 2) ≤
      volume (dyadicAnnulus x δ k ∩ Ω) := by
  set rk := dyadicRadius δ k
  set rk1 := dyadicRadius δ (k + 1)
  have hrk_pos : 0 < rk := by
    dsimp only [rk, dyadicRadius]; positivity
  have hrk_le : rk ≤ δ := by
    dsimp only [rk, dyadicRadius]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
    nlinarith
  have hrk1_eq : rk1 = rk / 2 := by
    dsimp only [rk, rk1, dyadicRadius]
    rw [pow_succ, mul_inv]
    ring
  have hrk1_pos : 0 < rk1 := by rw [hrk1_eq]; linarith
  have hbig : ENNReal.ofReal ((1 / 2) * Real.pi * rk ^ 2) ≤ volume (Metric.ball x rk ∩ Ω) :=
    hx.2 rk hrk_pos hrk_le
  have hsmall_le : volume (Metric.ball x rk1 ∩ Ω) ≤ ENNReal.ofReal ((1 / 4) * Real.pi * rk ^ 2) := by
    calc
      volume (Metric.ball x rk1 ∩ Ω) ≤ volume (Metric.ball x rk1) :=
        measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (Real.pi * rk1 ^ 2) := volume_ball_R2 x (le_of_lt hrk1_pos)
      _ = ENNReal.ofReal ((1 / 4) * Real.pi * rk ^ 2) := by rw [hrk1_eq]; congr 1; ring
  have hsplit : Metric.ball x rk ∩ Ω ⊆ (dyadicAnnulus x δ k ∩ Ω) ∪ (Metric.ball x rk1 ∩ Ω) := by
    intro y ⟨hy1, hy2⟩
    by_cases h2 : y ∈ Metric.ball x rk1
    · exact Or.inr ⟨h2, hy2⟩
    · exact Or.inl ⟨⟨hy1, h2⟩, hy2⟩
  have hsub : volume (Metric.ball x rk ∩ Ω) ≤
      volume (dyadicAnnulus x δ k ∩ Ω) + volume (Metric.ball x rk1 ∩ Ω) :=
    le_trans (measure_mono hsplit) (measure_union_le _ _)
  have hle_sum : ENNReal.ofReal ((1 / 2) * Real.pi * rk ^ 2) ≤
      volume (dyadicAnnulus x δ k ∩ Ω) + ENNReal.ofReal ((1 / 4) * Real.pi * rk ^ 2) :=
    le_trans hbig (le_trans hsub (add_le_add_right hsmall_le _))
  have hadd : ENNReal.ofReal ((1 / 2) * Real.pi * rk ^ 2) =
      ENNReal.ofReal ((1 / 4) * Real.pi * rk ^ 2) + ENNReal.ofReal ((1 / 4) * Real.pi * rk ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hadd] at hle_sum
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hle_sum

/-- Dyadic annuli `dyadicAnnulus x δ k` are pairwise disjoint across `k : ℕ`. -/
lemma dyadicAnnulus_pairwiseDisjoint (x : R2) {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (fun i j : ℕ => Disjoint (dyadicAnnulus x δ i) (dyadicAnnulus x δ j)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro y hyi hyj
  have h1 : y ∉ Metric.ball x (dyadicRadius δ (i + 1)) := hyi.2
  have h2 : y ∈ Metric.ball x (dyadicRadius δ j) := hyj.1
  have hrad : dyadicRadius δ j ≤ dyadicRadius δ (i + 1) := by
    unfold dyadicRadius
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (le_of_lt hδ)
  exact h1 (Metric.ball_subset_ball hrad h2)

/-- **Theorem 4b(ii) (Quantitative Dyadic-Annulus Destruction Lower Bound, eq. (4.3)):**
Under the shell-averaged squared height increment bound on every dyadic annulus $A_k(\mathbf{x})$
($0 \le k \le K_{\max}$) for $\mathbf{x} \in E_\delta$:
1. General sum bound:
   `ENNReal.ofReal ((E* * c0 / 64) * ∑ k ∈ range (K_max + 1), r_k^(2H - 1)) * volume E_δ ≤ U_roughENN E* Ω h`.
2. Exact closed-form evaluation of the sum:
   - for $H = 1/2$: $\sum_{k=0}^{K_{\max}} r_k^{2H-1} = K_{\max} + 1$;
   - for $0 < H < 1/2$: $\sum_{k=0}^{K_{\max}} r_k^{2H-1} = \delta^{2H-1} \frac{2^{(1-2H)(K_{\max}+1)} - 1}{2^{1-2H} - 1}$. -/
theorem theorem_4b_dyadic_lower_bound {E_star c0 H δ : ℝ}
    (hE : 0 < E_star) (hc0 : 0 ≤ c0) (hδ : 0 < δ)
    {Ω : Set R2} {h : R2 → ℝ} (K_max : ℕ)
    (hΩ_meas : MeasurableSet Ω)
    (h_shell : ∀ x ∈ densityCore Ω δ, ∀ k ∈ Finset.range (K_max + 1),
      ENNReal.ofReal (c0 * dyadicRadius δ k ^ (2 * H)) * volume (dyadicAnnulus x δ k ∩ Ω) ≤
        ∫⁻ y in dyadicAnnulus x δ k ∩ Ω, ENNReal.ofReal ((h x - h y) ^ 2)) :
    ENNReal.ofReal ((E_star * c0 / 64) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) *
        volume (densityCore Ω δ) ≤ U_roughENN E_star Ω h := by
  have hcore_meas : MeasurableSet (densityCore Ω δ) := measurableSet_densityCore hΩ_meas δ
  refine le_trans ?_ (theorem_4a_gagliardo_floor E_star Ω h).1
  unfold U_gagENN gagliardoEnergyENN
  have hsub_core : densityCore Ω δ ⊆ Ω := fun x hx => hx.1
  have houter : ∫⁻ x in densityCore Ω δ,
      ENNReal.ofReal ((c0 * Real.pi / 4) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) ≤
      ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) := by
    refine le_trans ?_ (lintegral_mono_set hsub_core)
    have hpt : ∀ x ∈ densityCore Ω δ,
        ENNReal.ofReal ((c0 * Real.pi / 4) *
          ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) ≤
        ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) := by
      intro x hx
      have hsub_u : (⋃ k ∈ Finset.range (K_max + 1), dyadicAnnulus x δ k ∩ Ω) ⊆ Ω := by
        intro y hy
        rcases Set.mem_iUnion₂.mp hy with ⟨k, _, hyk⟩
        exact hyk.2
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K_max + 1)) : Set ℕ)
          (fun k => dyadicAnnulus x δ k ∩ Ω) := by
        intro i _ j _ hij
        exact (dyadicAnnulus_pairwiseDisjoint x hδ hij).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas_ann : ∀ k ∈ Finset.range (K_max + 1), MeasurableSet (dyadicAnnulus x δ k ∩ Ω) := by
        intro k _
        exact (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet).inter hΩ_meas
      have hsum_eq :
          ∫⁻ y in (⋃ k ∈ Finset.range (K_max + 1), dyadicAnnulus x δ k ∩ Ω),
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) =
            ∑ k ∈ Finset.range (K_max + 1),
              ∫⁻ y in dyadicAnnulus x δ k ∩ Ω,
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) :=
        lintegral_biUnion_finset hdisj hmeas_ann _
      have hterm : ∀ k ∈ Finset.range (K_max + 1),
          ENNReal.ofReal ((c0 * Real.pi / 4) * dyadicRadius δ k ^ (2 * H - 1)) ≤
            ∫⁻ y in dyadicAnnulus x δ k ∩ Ω,
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) := by
        intro k hk
        set rk := dyadicRadius δ k
        have hrk_pos : 0 < rk := by dsimp only [rk, dyadicRadius]; positivity
        have hstep1 :
            ENNReal.ofReal (rk ^ 3)⁻¹ *
              ∫⁻ y in dyadicAnnulus x δ k ∩ Ω, ENNReal.ofReal ((h x - h y) ^ 2) ≤
            ∫⁻ y in dyadicAnnulus x δ k ∩ Ω,
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (hmeas_ann k hk)] with y hy
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hy_lt : ‖x - y‖ < rk := by
            have hdist : dist y x < rk := Metric.mem_ball.mp hy.1.1
            simpa [dist_eq_norm, norm_sub_rev] using hdist
          have hy_pos : 0 < ‖x - y‖ := by
            have hnot : ¬dist y x < dyadicRadius δ (k + 1) := by
              simpa [Metric.mem_ball] using hy.1.2
            have hrk1_pos : 0 < dyadicRadius δ (k + 1) := by unfold dyadicRadius; positivity
            have hge : dyadicRadius δ (k + 1) ≤ dist y x := not_lt.mp hnot
            have : 0 < dist y x := lt_of_lt_of_le hrk1_pos hge
            simpa [dist_eq_norm, norm_sub_rev] using this
          have hpow_le : ‖x - y‖ ^ 3 ≤ rk ^ 3 := pow_le_pow_left₀ (le_of_lt hy_pos) (le_of_lt hy_lt) 3
          have hinv : (rk ^ 3)⁻¹ ≤ (‖x - y‖ ^ 3)⁻¹ := inv_anti₀ (pow_pos hy_pos 3) hpow_le
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        have hstep2 :
            ENNReal.ofReal ((c0 * Real.pi / 4) * rk ^ (2 * H - 1)) ≤
              ENNReal.ofReal (rk ^ 3)⁻¹ *
                (ENNReal.ofReal (c0 * rk ^ (2 * H)) * volume (dyadicAnnulus x δ k ∩ Ω)) := by
          have hvol := dyadicAnnulus_measure_ge hδ hx k
          refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right hvol _) _)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          apply le_of_eq
          have hpow_eq : (rk ^ 3)⁻¹ * (c0 * rk ^ (2 * H)) * ((1 / 4) * Real.pi * rk ^ 2) =
              (c0 * Real.pi / 4) * (rk ^ (2 * H) * rk⁻¹) := by
            field_simp [ne_of_gt hrk_pos]
          rw [hpow_eq, ← Real.rpow_neg_one rk, ← Real.rpow_add hrk_pos]
          congr 2
        exact le_trans hstep2 (le_trans (mul_le_mul_right (h_shell x hx k hk) _) hstep1)
      calc
        ENNReal.ofReal ((c0 * Real.pi / 4) *
            ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1))
            = ∑ k ∈ Finset.range (K_max + 1),
                ENNReal.ofReal ((c0 * Real.pi / 4) * dyadicRadius δ k ^ (2 * H - 1)) := by
              rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
              intro k _
              have hrk : 0 < dyadicRadius δ k := by unfold dyadicRadius; positivity
              exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hrk) _)
        _ ≤ ∑ k ∈ Finset.range (K_max + 1),
              ∫⁻ y in dyadicAnnulus x δ k ∩ Ω,
                ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) :=
              Finset.sum_le_sum hterm
        _ = ∫⁻ y in (⋃ k ∈ Finset.range (K_max + 1), dyadicAnnulus x δ k ∩ Ω),
              ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) := hsum_eq.symm
        _ ≤ ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) :=
              lintegral_mono_set hsub_u
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hcore_meas hpt)
  rw [setLIntegral_const] at houter
  have hmul := mul_le_mul_right houter (ENNReal.ofReal (E_star / (16 * Real.pi)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmul
  have hconst : (E_star / (16 * Real.pi)) * ((c0 * Real.pi / 4) *
      ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) =
      (E_star * c0 / 64) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1) := by
    field_simp [ne_of_gt Real.pi_pos]
    ring
  rwa [hconst] at hmul

/-- **Theorem 4b(iii) (Stationary Non-Gaussian Random Surface Expectation Bound via Tonelli):**
For any probability/measure space `(Ω_prob, ℙ)` and jointly measurable random surface
`h : Ω_prob → R2 → ℝ` whose two-point structure function satisfies
`∫⁻ ω, ENNReal.ofReal ((h ω x - h ω y)^2) ∂ℙ ≥ ENNReal.ofReal (c0 * ‖x - y‖^(2H))`
for `‖x - y‖ ≤ δ`, Tonelli's theorem (`lintegral_lintegral_swap`) yields the identical
dyadic lower bound on `∫⁻ ω, U_roughENN E_star Ω (h ω) ∂ℙ` (with `2^(-2H) * c0`). -/
theorem theorem_4b_stationary_tonelli {Ωp : Type*} [MeasurableSpace Ωp] (ℙ : Measure Ωp) [SigmaFinite ℙ]
    {E_star c0 H δ : ℝ} (hE : 0 < E_star) (hc0 : 0 ≤ c0) (hH : 0 < H) (hδ : 0 < δ)
    {Ω : Set R2} (K_max : ℕ)
    (hΩ_meas : MeasurableSet Ω)
    {h : Ωp → R2 → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hS2 : ∀ x y : R2, dyadicRadius δ (K_max + 1) ≤ ‖x - y‖ → ‖x - y‖ ≤ δ →
      ENNReal.ofReal (c0 * ‖x - y‖ ^ (2 * H)) ≤ ∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2) ∂ℙ) :
    ENNReal.ofReal ((E_star * (c0 * (2 : ℝ) ^ (-(2 * H))) / 64) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) *
        volume (densityCore Ω δ) ≤
      ∫⁻ ω : Ωp, U_roughENN E_star Ω (h ω) ∂ℙ := by
  have hcore_meas : MeasurableSet (densityCore Ω δ) := measurableSet_densityCore hΩ_meas δ
  -- Step 1: Bound U_roughENN from below by U_gagENN pointwise, then swap ∫⁻ dℙ with ∬ dx dy via Tonelli!
  have h1 : ∫⁻ ω : Ωp, U_gagENN E_star Ω (h ω) ∂ℙ ≤ ∫⁻ ω : Ωp, U_roughENN E_star Ω (h ω) ∂ℙ :=
    lintegral_mono (fun ω => (theorem_4a_gagliardo_floor E_star Ω (h ω)).1)
  refine le_trans ?_ h1
  unfold U_gagENN gagliardoEnergyENN
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas_inner : Measurable (fun p : Ωp × R2 =>
      ∫⁻ y in Ω, ENNReal.ofReal ((h p.1 p.2 - h p.1 y) ^ 2 / ‖p.2 - y‖ ^ 3)) := by
    have h3 : Measurable (fun q : (Ωp × R2) × R2 =>
        ENNReal.ofReal ((h q.1.1 q.1.2 - h q.1.1 q.2) ^ 2 / ‖q.1.2 - q.2‖ ^ 3)) := by
      have ha : Measurable (fun q : (Ωp × R2) × R2 => h q.1.1 q.1.2) :=
        hh_meas.comp (measurable_fst.fst.prodMk measurable_fst.snd)
      have hb : Measurable (fun q : (Ωp × R2) × R2 => h q.1.1 q.2) :=
        hh_meas.comp (measurable_fst.fst.prodMk measurable_snd)
      exact (((ha.sub hb).pow_const 2).div (((measurable_fst.snd.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal
    exact h3.lintegral_prod_right'
  rw [lintegral_lintegral_swap hmeas_inner.aemeasurable]
  -- Swap ∫⁻ dℙ inside ∫⁻ y in Ω as well
  have hswap_y : ∀ x : R2,
      (∫⁻ ω : Ωp, (∫⁻ y in Ω, ENNReal.ofReal ((h ω x - h ω y) ^ 2 / ‖x - y‖ ^ 3)) ∂ℙ) =
        ∫⁻ y in Ω, (∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2 / ‖x - y‖ ^ 3) ∂ℙ) := by
    intro x
    have hmy : Measurable (fun p : Ωp × R2 =>
        ENNReal.ofReal ((h p.1 x - h p.1 p.2) ^ 2 / ‖x - p.2‖ ^ 3)) := by
      have ha : Measurable (fun p : Ωp × R2 => h p.1 x) :=
        hh_meas.comp (measurable_fst.prodMk measurable_const)
      have hb : Measurable (fun p : Ωp × R2 => h p.1 p.2) := hh_meas
      exact (((ha.sub hb).pow_const 2).div (((measurable_const.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal
    exact lintegral_lintegral_swap hmy.aemeasurable
  simp_rw [hswap_y]
  -- Now apply the exact same dyadic-annulus lower bound using S_2!
  have hsub_core : densityCore Ω δ ⊆ Ω := fun x hx => hx.1
  have houter : ∫⁻ x in densityCore Ω δ,
      ENNReal.ofReal (((c0 * (2 : ℝ) ^ (-(2 * H))) * Real.pi / 4) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) ≤
      ∫⁻ x in Ω, ∫⁻ y in Ω, (∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2 / ‖x - y‖ ^ 3) ∂ℙ) := by
    refine le_trans ?_ (lintegral_mono_set hsub_core)
    apply lintegral_mono_ae
    refine ae_restrict_of_forall_mem hcore_meas (fun x hx => ?_)
    have hsub_u : (⋃ k ∈ Finset.range (K_max + 1), dyadicAnnulus x δ k ∩ Ω) ⊆ Ω := by
      intro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨k, _, hyk⟩; exact hyk.2
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K_max + 1)) : Set ℕ)
        (fun k => dyadicAnnulus x δ k ∩ Ω) := by
      intro i _ j _ hij
      exact (dyadicAnnulus_pairwiseDisjoint x hδ hij).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_ann : ∀ k ∈ Finset.range (K_max + 1), MeasurableSet (dyadicAnnulus x δ k ∩ Ω) :=
      fun k _ => (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet).inter hΩ_meas
    have hsum_eq := lintegral_biUnion_finset (μ := (volume : Measure R2)) hdisj hmeas_ann
      (fun y : R2 => ∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2 / ‖x - y‖ ^ 3) ∂ℙ)
    have hterm : ∀ k ∈ Finset.range (K_max + 1),
        ENNReal.ofReal (((c0 * (2 : ℝ) ^ (-(2 * H))) * Real.pi / 4) * dyadicRadius δ k ^ (2 * H - 1)) ≤
          ∫⁻ y in dyadicAnnulus x δ k ∩ Ω,
            (∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2 / ‖x - y‖ ^ 3) ∂ℙ) := by
      intro k hk
      set rk := dyadicRadius δ k
      have hrk_pos : 0 < rk := by dsimp only [rk, dyadicRadius]; positivity
      have hpt_y : ∀ y ∈ dyadicAnnulus x δ k ∩ Ω,
          ENNReal.ofReal (c0 * (2 : ℝ) ^ (-(2 * H)) * rk ^ (2 * H) * (rk ^ 3)⁻¹) ≤
            ∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2 / ‖x - y‖ ^ 3) ∂ℙ := by
        intro y hy
        have hy_lt : ‖x - y‖ < rk := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy.1.1
        have hy_ge_rk1 : dyadicRadius δ (k + 1) ≤ ‖x - y‖ := by
          have hnot : ¬dist y x < dyadicRadius δ (k + 1) := by simpa [Metric.mem_ball] using hy.1.2
          simpa [dist_eq_norm, norm_sub_rev] using not_lt.mp hnot
        have hrk1_eq : dyadicRadius δ (k + 1) = rk / 2 := by
          dsimp only [rk, dyadicRadius]; rw [pow_succ, mul_inv]; ring
        have hy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by rw [hrk1_eq]; linarith) hy_ge_rk1
        have hk_le : k ≤ K_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hrad_min : dyadicRadius δ (K_max + 1) ≤ ‖x - y‖ := by
          refine le_trans ?_ hy_ge_rk1
          unfold dyadicRadius
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ hk_le)))
            (le_of_lt hδ)
        have hrad_max : ‖x - y‖ ≤ δ := by
          refine le_trans (le_of_lt hy_lt) ?_
          dsimp only [rk, dyadicRadius]
          have : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          nlinarith
        have hfactor : ∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2 / ‖x - y‖ ^ 3) ∂ℙ =
            ENNReal.ofReal (‖x - y‖ ^ 3)⁻¹ *
              ∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2) ∂ℙ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; ext ω
          rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
        rw [hfactor]
        have hs2 := hS2 x y hrad_min hrad_max
        have hinv_le : ENNReal.ofReal (rk ^ 3)⁻¹ ≤ ENNReal.ofReal (‖x - y‖ ^ 3)⁻¹ :=
          ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos hy_pos 3) (pow_le_pow_left₀ (le_of_lt hy_pos) (le_of_lt hy_lt) 3))
        have hr_pow_ge : (2 : ℝ) ^ (-(2 * H)) * rk ^ (2 * H) ≤ ‖x - y‖ ^ (2 * H) := by
          have h1 : (rk / 2) ^ (2 * H) ≤ ‖x - y‖ ^ (2 * H) :=
            Real.rpow_le_rpow (by linarith) (by rwa [← hrk1_eq]) (by linarith)
          have h2 : (rk / 2) ^ (2 * H) = (2 : ℝ) ^ (-(2 * H)) * rk ^ (2 * H) := by
            rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hrk_pos) (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
          linarith
        calc
          ENNReal.ofReal (c0 * (2 : ℝ) ^ (-(2 * H)) * rk ^ (2 * H) * (rk ^ 3)⁻¹)
              = ENNReal.ofReal (rk ^ 3)⁻¹ * ENNReal.ofReal (c0 * ((2 : ℝ) ^ (-(2 * H)) * rk ^ (2 * H))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ ≤ ENNReal.ofReal (‖x - y‖ ^ 3)⁻¹ * ENNReal.ofReal (c0 * ‖x - y‖ ^ (2 * H)) :=
                mul_le_mul' hinv_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hr_pow_ge hc0))
          _ ≤ ENNReal.ofReal (‖x - y‖ ^ 3)⁻¹ * ∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2) ∂ℙ :=
                mul_le_mul_right hs2 _
      have hint_ge := lintegral_mono_ae
        (ae_restrict_of_forall_mem (μ := (volume : Measure R2)) (hmeas_ann k hk) hpt_y)
      rw [setLIntegral_const] at hint_ge
      refine le_trans ?_ hint_ge
      have hvol := dyadicAnnulus_measure_ge hδ hx k
      refine le_trans ?_ (mul_le_mul_right hvol _)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_eq
      have hpow_eq : (c0 * (2 : ℝ) ^ (-(2 * H)) * rk ^ (2 * H) * (rk ^ 3)⁻¹) * ((1 / 4) * Real.pi * rk ^ 2) =
          ((c0 * (2 : ℝ) ^ (-(2 * H))) * Real.pi / 4) * (rk ^ (2 * H) * rk⁻¹) := by
        field_simp [ne_of_gt hrk_pos]
      rw [hpow_eq, ← Real.rpow_neg_one rk, ← Real.rpow_add hrk_pos]
      congr 2
    calc
      ENNReal.ofReal (((c0 * (2 : ℝ) ^ (-(2 * H))) * Real.pi / 4) *
          ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1))
          = ∑ k ∈ Finset.range (K_max + 1),
              ENNReal.ofReal (((c0 * (2 : ℝ) ^ (-(2 * H))) * Real.pi / 4) * dyadicRadius δ k ^ (2 * H - 1)) := by
            rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
            intro k _
            have hrk : 0 < dyadicRadius δ k := by unfold dyadicRadius; positivity
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hrk) _)
      _ ≤ ∑ k ∈ Finset.range (K_max + 1),
            ∫⁻ y in dyadicAnnulus x δ k ∩ Ω,
              (∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2 / ‖x - y‖ ^ 3) ∂ℙ) :=
            Finset.sum_le_sum hterm
      _ = _ := hsum_eq.symm
      _ ≤ _ := lintegral_mono_set hsub_u
  rw [setLIntegral_const] at houter
  have hmul := mul_le_mul_right houter (ENNReal.ofReal (E_star / (16 * Real.pi)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmul
  have hconst : (E_star / (16 * Real.pi)) * (((c0 * (2 : ℝ) ^ (-(2 * H))) * Real.pi / 4) *
      ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) =
      (E_star * (c0 * (2 : ℝ) ^ (-(2 * H))) / 64) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1) := by
    field_simp [ne_of_gt Real.pi_pos]; ring
  rwa [hconst] at hmul

/-- Exact closed-form evaluation of the dyadic sum $\sum_{k=0}^{K_{\max}} r_k^{2H - 1}$ in Theorem 4b eq. (4.3):
- For $H = 1/2$: equals $K_{\max} + 1$.
- For $0 < H < 1/2$: equals $\delta^{2H - 1} \frac{2^{(1 - 2H)(K_{\max} + 1)} - 1}{2^{1 - 2H} - 1}$. -/
theorem theorem_4b_dyadic_sum_closed_form {δ H : ℝ} (hδ : 0 < δ) (K_max : ℕ) :
    (H = 1 / 2 →
      ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1) = (K_max + 1 : ℝ)) ∧
    (H < 1 / 2 →
      ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1) =
        δ ^ (2 * H - 1) *
          ((2 : ℝ) ^ ((1 - 2 * H) * (K_max + 1 : ℝ)) - 1) / ((2 : ℝ) ^ (1 - 2 * H) - 1)) := by
  constructor
  · intro hH
    subst hH
    have hexp : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    simp_rw [hexp, Real.rpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  · intro hH
    have hpos_e : 0 < 1 - 2 * H := by linarith
    set r := (2 : ℝ) ^ (1 - 2 * H)
    have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos_e
    have hr_ne1 : r ≠ 1 := ne_of_gt hr_gt1
    have hterm : ∀ k : ℕ, dyadicRadius δ k ^ (2 * H - 1) = δ ^ (2 * H - 1) * r ^ k := by
      intro k
      unfold dyadicRadius
      rw [Real.mul_rpow (le_of_lt hδ) (by positivity)]
      congr 1
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - 2 * H)) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hr_ne1]
    have hr_pow : r ^ (K_max + 1) = (2 : ℝ) ^ ((1 - 2 * H) * (K_max + 1 : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - 2 * H)) (K_max + 1),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rfl
    rw [hr_pow]
    ring

/-- Divergence of the dyadic roughness sum to `+∞` as `K_max → ∞` whenever `H ≤ 1/2` (Theorem 4b(ii)):
destroying thermodynamic adhesion on every fixed positive-measure contact patch as `λ_min → 0⁺`. -/
theorem theorem_4b_dyadic_sum_diverges {δ H : ℝ} (hδ : 0 < δ) (hH : H ≤ 1 / 2) :
    Tendsto (fun K_max : ℕ => ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1))
      atTop atTop := by
  rcases eq_or_lt_of_le hH with rfl | hHlt
  · have heq : ∀ K_max : ℕ,
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * (1 / 2 : ℝ) - 1) = (K_max + 1 : ℝ) :=
      fun K_max => (theorem_4b_dyadic_sum_closed_form hδ K_max).1 rfl
    simp_rw [heq]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · -- Each term r_k^(2H - 1) ≥ δ^(2H - 1) > 0 since r_k ≤ δ and 2H - 1 < 0!
    have hc_pos : 0 < δ ^ (2 * H - 1) := Real.rpow_pos_of_pos hδ _
    have hge : ∀ K_max : ℕ,
        δ ^ (2 * H - 1) * (K_max + 1 : ℝ) ≤
          ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1) := by
      intro K_max
      have hterm : ∀ k ∈ Finset.range (K_max + 1),
          δ ^ (2 * H - 1) ≤ dyadicRadius δ k ^ (2 * H - 1) := by
        intro k _
        have hrk_pos : 0 < dyadicRadius δ k := by unfold dyadicRadius; positivity
        have hrk_le : dyadicRadius δ k ≤ δ := by
          unfold dyadicRadius
          have : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          nlinarith
        exact Real.rpow_le_rpow_of_nonpos hrk_pos hrk_le (by linarith)
      calc
        δ ^ (2 * H - 1) * (K_max + 1 : ℝ)
            = ∑ _k ∈ Finset.range (K_max + 1), δ ^ (2 * H - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]; push_cast; rfl
        _ ≤ ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1) :=
              Finset.sum_le_sum hterm
    refine tendsto_atTop_mono hge ?_
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hc_pos

/-- **Complete Adhesion Destruction (`U_roughENN = ⊤`):**
If `E* > 0`, `c0 > 0`, `H ≤ 1/2`, `δ > 0`, `0 < volume (densityCore Ω δ)`, and the dyadic
shell-averaged roughness bound holds at all scales `k : ℕ`, then `U_roughENN E_star Ω h = ⊤`. -/
theorem theorem_4b_U_rough_eq_top {E_star c0 H δ : ℝ}
    (hE : 0 < E_star) (hc0 : 0 < c0) (hH : H ≤ 1 / 2) (hδ : 0 < δ)
    {Ω : Set R2} {h : R2 → ℝ} (hΩ_meas : MeasurableSet Ω)
    (hcore_pos : 0 < volume (densityCore Ω δ))
    (h_shell_all : ∀ x ∈ densityCore Ω δ, ∀ k : ℕ,
      ENNReal.ofReal (c0 * dyadicRadius δ k ^ (2 * H)) * volume (dyadicAnnulus x δ k ∩ Ω) ≤
        ∫⁻ y in dyadicAnnulus x δ k ∩ Ω, ENNReal.ofReal ((h x - h y) ^ 2)) :
    U_roughENN E_star Ω h = ⊤ := by
  by_contra hne
  have hfin : U_roughENN E_star Ω h < ⊤ := lt_top_iff_ne_top.mpr hne
  have hdiv := theorem_4b_dyadic_sum_diverges hδ hH
  -- Pick M > U_roughENN / (volume core * E* c0 / 64)
  by_cases hctop : volume (densityCore Ω δ) = ⊤
  · have hb := theorem_4b_dyadic_lower_bound hE (le_of_lt hc0) hδ 0 hΩ_meas
      (fun x hx k _ => h_shell_all x hx k)
    rw [hctop] at hb
    have hsum_pos : 0 < (E_star * c0 / 64) * ∑ k ∈ Finset.range 1, dyadicRadius δ k ^ (2 * H - 1) := by
      simp only [Finset.range_one, Finset.sum_singleton]
      have hr0 : 0 < dyadicRadius δ 0 := by unfold dyadicRadius; positivity
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos hr0 _)
    rw [ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hsum_pos))] at hb
    exact hne (top_unique hb)
  · have hcore_toReal_pos : 0 < (volume (densityCore Ω δ)).toReal :=
      ENNReal.toReal_pos (ne_of_gt hcore_pos) hctop
    set M : ℝ := ((U_roughENN E_star Ω h).toReal + 1) /
      ((E_star * c0 / 64) * (volume (densityCore Ω δ)).toReal)
    rcases (tendsto_atTop.mp hdiv M).exists with ⟨K_max, hKM⟩
    have hb := theorem_4b_dyadic_lower_bound hE (le_of_lt hc0) hδ K_max hΩ_meas
      (fun x hx k _ => h_shell_all x hx k)
    have hle_real : ((E_star * c0 / 64) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) *
        (volume (densityCore Ω δ)).toReal ≤ (U_roughENN E_star Ω h).toReal := by
      have hto := ENNReal.toReal_mono hne hb
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal] at hto
      · exact hto
      · apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg; intro k _
        have hrk : 0 < dyadicRadius δ k := by unfold dyadicRadius; positivity
        exact Real.rpow_nonneg (le_of_lt hrk) _
    have hdenom_pos : 0 < (E_star * c0 / 64) * (volume (densityCore Ω δ)).toReal := by positivity
    have hmul : (U_roughENN E_star Ω h).toReal + 1 ≤
        ((E_star * c0 / 64) * ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) *
        (volume (densityCore Ω δ)).toReal := by
      have h1 := mul_le_mul_of_nonneg_left hKM (le_of_lt hdenom_pos)
      have h2 : (E_star * c0 / 64) * (volume (densityCore Ω δ)).toReal * M =
          (U_roughENN E_star Ω h).toReal + 1 := by
        dsimp only [M]
        rw [mul_div_cancel₀ _ (ne_of_gt hdenom_pos)]
      linarith
    linarith

/-! ### Theorem 4c — Exact Beurling–Deny Lattice Contraction & Multi-Asperity Stiffness Sandwich -/

/-- Elementary pointwise Beurling–Deny lattice contraction inequality (Theorem 4c Step 2):
`|(a₁ ⊔ a₂) - (b₁ ⊔ b₂)|^2 + |(a₁ ⊓ a₂) - (b₁ ⊓ b₂)|^2 ≤ |a₁ - b₁|^2 + |a₂ - b₂|^2`. -/
lemma pointwise_beurling_deny (a₁ a₂ b₁ b₂ : ℝ) :
    (max a₁ a₂ - max b₁ b₂) ^ 2 + (min a₁ a₂ - min b₁ b₂) ^ 2 ≤
      (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [max_eq_right ha, min_eq_left ha, max_eq_right hb, min_eq_left hb]; linarith
  · rw [max_eq_right ha, min_eq_left ha, max_eq_left hb, min_eq_right hb]
    nlinarith
  · rw [max_eq_left ha, min_eq_right ha, max_eq_right hb, min_eq_left hb]
    nlinarith
  · rw [max_eq_left ha, min_eq_right ha, max_eq_left hb, min_eq_right hb]

/-- **Beurling–Deny Lattice Contraction for `U_elENN` (Theorem 4c Step 2, unconditional):**
For *every* pair of measurable functions `v₁ v₂ : R2 → ℝ` and `E* ≥ 0`,
`U_elENN E* (max v₁ v₂) + U_elENN E* (min v₁ v₂) ≤ U_elENN E* v₁ + U_elENN E* v₂`. -/
theorem U_elENN_beurling_deny (E_star : ℝ) (v₁ v₂ : R2 → ℝ)
    (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) :
    U_elENN E_star (fun x => max (v₁ x) (v₂ x)) + U_elENN E_star (fun x => min (v₁ x) (v₂ x)) ≤
      U_elENN E_star v₁ + U_elENN E_star v₂ := by
  unfold U_elENN U_gagENN gagliardoEnergyENN
  simp only [Measure.restrict_univ]
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_right
  have hm_max : Measurable (fun x : R2 => ∫⁻ y : R2,
      ENNReal.ofReal ((max (v₁ x) (v₂ x) - max (v₁ y) (v₂ y)) ^ 2 / ‖x - y‖ ^ 3)) :=
    Measurable.lintegral_prod_right'
      (f := fun p : R2 × R2 =>
        ENNReal.ofReal ((max (v₁ p.1) (v₂ p.1) - max (v₁ p.2) (v₂ p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3))
      (((hv₁.max hv₂).comp measurable_fst |>.sub ((hv₁.max hv₂).comp measurable_snd)
        |>.pow_const 2 |>.div (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal)
  have hm1 : Measurable (fun x : R2 => ∫⁻ y : R2,
      ENNReal.ofReal ((v₁ x - v₁ y) ^ 2 / ‖x - y‖ ^ 3)) :=
    Measurable.lintegral_prod_right'
      (f := fun p : R2 × R2 => ENNReal.ofReal ((v₁ p.1 - v₁ p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3))
      (((hv₁.comp measurable_fst |>.sub (hv₁.comp measurable_snd))
        |>.pow_const 2 |>.div (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal)
  rw [← lintegral_add_left hm_max, ← lintegral_add_left hm1]
  apply lintegral_mono
  intro x
  dsimp only
  have hi_max : Measurable (fun y : R2 =>
      ENNReal.ofReal ((max (v₁ x) (v₂ x) - max (v₁ y) (v₂ y)) ^ 2 / ‖x - y‖ ^ 3)) :=
    ((measurable_const.sub (hv₁.max hv₂)).pow_const 2 |>.div
      (((measurable_const.sub measurable_id).norm).pow_const 3)).ennreal_ofReal
  have hi1 : Measurable (fun y : R2 =>
      ENNReal.ofReal ((v₁ x - v₁ y) ^ 2 / ‖x - y‖ ^ 3)) :=
    ((measurable_const.sub hv₁).pow_const 2 |>.div
      (((measurable_const.sub measurable_id).norm).pow_const 3)).ennreal_ofReal
  rw [← lintegral_add_left hi_max, ← lintegral_add_left hi1]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (pointwise_beurling_deny (v₁ x) (v₂ x) (v₁ y) (v₂ y)) (by positivity)

/-- Pointwise `max` of two `L⁴(ℝ²)` functions lies in `L⁴(ℝ²)`. -/
lemma memLp_max_four {v₁ v₂ : R2 → ℝ} (hv₁_m : Measurable v₁) (hv₂_m : Measurable v₂)
    (hv₁ : MemLp v₁ 4 volume) (hv₂ : MemLp v₂ 4 volume) :
    MemLp (fun x => max (v₁ x) (v₂ x)) 4 volume := by
  refine (hv₁.norm.add hv₂.norm).mono' (hv₁_m.max hv₂_m).aestronglyMeasurable ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total (v₁ x) (v₂ x) with h | h
  · rw [max_eq_right h]; linarith [abs_nonneg (v₁ x)]
  · rw [max_eq_left h]; linarith [abs_nonneg (v₂ x)]

/-- Pointwise `min` of two `L⁴(ℝ²)` functions lies in `L⁴(ℝ²)`. -/
lemma memLp_min_four {v₁ v₂ : R2 → ℝ} (hv₁_m : Measurable v₁) (hv₂_m : Measurable v₂)
    (hv₁ : MemLp v₁ 4 volume) (hv₂ : MemLp v₂ 4 volume) :
    MemLp (fun x => min (v₁ x) (v₂ x)) 4 volume := by
  refine (hv₁.norm.add hv₂.norm).mono' (hv₁_m.min hv₂_m).aestronglyMeasurable ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total (v₁ x) (v₂ x) with h | h
  · rw [min_eq_left h]; linarith [abs_nonneg (v₂ x)]
  · rw [min_eq_right h]; linarith [abs_nonneg (v₁ x)]

/-- **Strict Positivity of `U_elENN` on Nonzero `L⁴(ℝ²)` Fields (Theorem 4c Step 2):**
No nonzero constant lies in `L⁴(ℝ²)`, so every measurable `v ∈ L⁴(ℝ²)` that is not a.e. zero
has strictly positive Gagliardo–Slobodeckij strain energy `0 < U_elENN E_star v` for `E_star > 0`. -/
theorem U_elENN_pos_of_memLp_ne_zero {E_star : ℝ} (hE : 0 < E_star)
    {v : R2 → ℝ} (hv_m : Measurable v) (hv_lp : MemLp v 4 volume)
    (hv_nz : volume {x : R2 | v x ≠ 0} ≠ 0) :
    0 < U_elENN E_star v := by
  by_contra hnot
  have hzero : U_elENN E_star v = 0 := le_antisymm (not_lt.mp hnot) zero_le
  unfold U_elENN U_gagENN gagliardoEnergyENN at hzero
  simp only [Measure.restrict_univ] at hzero
  have hc_pos : ENNReal.ofReal (E_star / (16 * Real.pi)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hg_zero : (∫⁻ x : R2, ∫⁻ y : R2, ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hc_pos
  have houter_m : Measurable (fun x : R2 => ∫⁻ y : R2,
      ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3)) :=
    Measurable.lintegral_prod_right'
      (((hv_m.comp measurable_fst |>.sub (hv_m.comp measurable_snd))
        |>.pow_const 2 |>.div (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal)
  have hae_x : ∀ᵐ x : R2 ∂volume,
      ∫⁻ y : R2, ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3) = 0 :=
    (lintegral_eq_zero_iff houter_m).mp hg_zero
  -- Pick a point x₀ where the inner integral vanishes (volume univ = ⊤ ≠ 0)
  rcases hae_x.exists with ⟨x₀, hx₀⟩
  have hinner_m : Measurable (fun y : R2 => ENNReal.ofReal ((v x₀ - v y) ^ 2 / ‖x₀ - y‖ ^ 3)) :=
    ((measurable_const.sub hv_m).pow_const 2 |>.div
      (((measurable_const.sub measurable_id).norm).pow_const 3)).ennreal_ofReal
  have hae_y : ∀ᵐ y : R2 ∂volume, ENNReal.ofReal ((v x₀ - v y) ^ 2 / ‖x₀ - y‖ ^ 3) = 0 :=
    (lintegral_eq_zero_iff hinner_m).mp hx₀
  have hae_ne : ∀ᵐ y : R2 ∂volume, y ≠ x₀ := by
    rw [ae_iff]; simp
  have hae_const : v =ᵐ[volume] fun _ : R2 => v x₀ := by
    filter_upwards [hae_y, hae_ne] with y hy hne
    have hnorm_pos : 0 < ‖x₀ - y‖ ^ 3 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) 3
    have hle0 : (v x₀ - v y) ^ 2 / ‖x₀ - y‖ ^ 3 ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
    have hsq0 : (v x₀ - v y) ^ 2 = 0 := by
      have h1 : (v x₀ - v y) ^ 2 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hle0 (le_of_lt hnorm_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hnorm_pos)] at this
      exact le_antisymm h1 (sq_nonneg _)
    have hsub0 : v x₀ - v y = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  by_cases hc : v x₀ = 0
  · have hae0 : ∀ᵐ y : R2 ∂volume, v y = 0 := by
      filter_upwards [hae_const] with y hy; rw [hy, hc]
    exact hv_nz (ae_iff.mp hae0)
  · -- Nonzero constant cannot be in L⁴(ℝ²)!
    have hlp_const : MemLp (fun _ : R2 => v x₀) 4 volume := hv_lp.ae_eq hae_const
    have hlt : eLpNorm (fun _ : R2 => v x₀) 4 volume < ⊤ := hlp_const.eLpNorm_lt_top
    have hvol_ne0 : (volume : Measure R2) ≠ 0 := by
      intro h0
      have hb : volume (Metric.ball (0 : R2) 1) = 0 := by simp [h0]
      rw [volume_ball_R2 (0 : R2) (by norm_num)] at hb
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < Real.pi * 1 ^ 2))) hb
    rw [eLpNorm_const (v x₀) (by norm_num : (4 : ENNReal) ≠ 0) hvol_ne0] at hlt
    have hvol_top : volume (Set.univ : Set R2) = ⊤ := by simp
    have hpow_pos : (0 : ℝ) < 1 / (4 : ENNReal).toReal := by norm_num
    rw [hvol_top, ENNReal.top_rpow_of_pos hpow_pos] at hlt
    have hne0 : (‖v x₀‖ₑ : ENNReal) ≠ 0 := by
      simp [hc]
    rw [ENNReal.mul_top hne0] at hlt
    exact lt_irrefl ⊤ hlt

/-- **Theorem 4c (Strict Subadditivity via Beurling–Deny — Proving `0 < U_elENN (min v₁ v₂)`):**
If `v₁, v₂ ∈ L⁴(ℝ²)` are measurable capacitary minimizers attaining `K_varENN E* E₁` and
`K_varENN E* E₂` with finite energies and `min v₁ v₂` is not a.e. zero (guaranteed for positive-capacity
islands because the Riesz potentials `v₁, v₂` are strictly positive everywhere on `ℝ²`), then
`0 < U_elENN E* (min v₁ v₂)` and `K_varENN E* (E₁ ∪ E₂) < K_varENN E* E₁ + K_varENN E* E₂`. -/
theorem theorem_4c_strict_subadditivity {E_star : ℝ} (hE : 0 < E_star) {E₁ E₂ : Set R2}
    {v₁ v₂ : R2 → ℝ} (hv₁_m : Measurable v₁) (hv₂_m : Measurable v₂)
    (hv₁_lp : MemLp v₁ 4 volume) (hv₂_lp : MemLp v₂ 4 volume)
    (hv₁_ge : ∀ᵐ x ∂(volume.restrict E₁), 1 ≤ v₁ x)
    (hv₂_ge : ∀ᵐ x ∂(volume.restrict E₂), 1 ≤ v₂ x)
    (hK1 : K_varENN E_star E₁ = 2 * U_elENN E_star v₁)
    (hK2 : K_varENN E_star E₂ = 2 * U_elENN E_star v₂)
    (hfin1 : U_elENN E_star v₁ ≠ ⊤) (hfin2 : U_elENN E_star v₂ ≠ ⊤)
    (hmin_nz : volume {x : R2 | min (v₁ x) (v₂ x) ≠ 0} ≠ 0) :
    K_varENN E_star (E₁ ∪ E₂) < K_varENN E_star E₁ + K_varENN E_star E₂ := by
  have hmin_pos : 0 < U_elENN E_star (fun x => min (v₁ x) (v₂ x)) :=
    U_elENN_pos_of_memLp_ne_zero hE (hv₁_m.min hv₂_m) (memLp_min_four hv₁_m hv₂_m hv₁_lp hv₂_lp) hmin_nz
  have hmax_ge : ∀ᵐ x ∂(volume.restrict (E₁ ∪ E₂)), 1 ≤ max (v₁ x) (v₂ x) := by
    have h1 : ∀ᵐ x ∂(volume.restrict E₁), 1 ≤ max (v₁ x) (v₂ x) := by
      filter_upwards [hv₁_ge] with x hx; exact le_trans hx (le_max_left _ _)
    have h2 : ∀ᵐ x ∂(volume.restrict E₂), 1 ≤ max (v₁ x) (v₂ x) := by
      filter_upwards [hv₂_ge] with x hx; exact le_trans hx (le_max_right _ _)
    rw [ae_iff] at h1 h2 ⊢
    have hle := Measure.restrict_union_le (μ := (volume : Measure R2)) (s := E₁) (s' := E₂)
    have h0 : (volume.restrict E₁ + volume.restrict E₂) {x | ¬1 ≤ max (v₁ x) (v₂ x)} = 0 := by
      change volume.restrict E₁ {x | ¬1 ≤ max (v₁ x) (v₂ x)} +
          volume.restrict E₂ {x | ¬1 ≤ max (v₁ x) (v₂ x)} = 0
      rw [h1, h2, add_zero]
    exact le_antisymm (le_trans (Measure.le_iff'.mp hle _) (le_of_eq h0)) zero_le
  have hmax_m : Measurable (fun x => max (v₁ x) (v₂ x)) := hv₁_m.max hv₂_m
  have hmax_lp : MemLp (fun x => max (v₁ x) (v₂ x)) 4 volume :=
    memLp_max_four hv₁_m hv₂_m hv₁_lp hv₂_lp
  have hle_max : K_varENN E_star (E₁ ∪ E₂) ≤ 2 * U_elENN E_star (fun x => max (v₁ x) (v₂ x)) := by
    unfold K_varENN
    exact mul_le_mul_right (le_trans (iInf_le _ (fun x => max (v₁ x) (v₂ x)))
      (le_trans (iInf_le _ hmax_m) (le_trans (iInf_le _ hmax_lp) (iInf_le _ hmax_ge)))) 2
  have hbd := U_elENN_beurling_deny E_star v₁ v₂ hv₁_m hv₂_m
  have hmax_fin : U_elENN E_star (fun x => max (v₁ x) (v₂ x)) ≠ ⊤ := by
    intro htop
    have : (⊤ : ENNReal) ≤ U_elENN E_star v₁ + U_elENN E_star v₂ := by
      calc (⊤ : ENNReal) = U_elENN E_star (fun x => max (v₁ x) (v₂ x)) +
            U_elENN E_star (fun x => min (v₁ x) (v₂ x)) := by rw [htop, top_add]
        _ ≤ U_elENN E_star v₁ + U_elENN E_star v₂ := hbd
    exact (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (top_unique this)
  have hstrict : U_elENN E_star (fun x => max (v₁ x) (v₂ x)) <
      U_elENN E_star v₁ + U_elENN E_star v₂ :=
    lt_of_lt_of_le (ENNReal.lt_add_right hmax_fin (ne_of_gt hmin_pos)) hbd
  rw [hK1, hK2, ← mul_add]
  exact lt_of_le_of_lt hle_max
    (ENNReal.mul_lt_mul_right (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤) hstrict)

/-- Unconditional (non-strict) subadditivity of variational flat-punch stiffness `K_varENN`
via Beurling–Deny lattice contraction (no minimizer assumption needed!):
`K_varENN E* (E₁ ∪ E₂) ≤ K_varENN E* E₁ + K_varENN E* E₂`. -/
theorem K_varENN_subadditive (E_star : ℝ) (E₁ E₂ : Set R2) :
    K_varENN E_star (E₁ ∪ E₂) ≤ K_varENN E_star E₁ + K_varENN E_star E₂ := by
  -- Use le_iInf via Ennreal: K(E1 ∪ E2) ≤ 2 U(v1) + 2 U(v2) for all feasible v1, v2
  have hpair : ∀ (v₁ : R2 → ℝ), Measurable v₁ → MemLp v₁ 4 volume →
      (∀ᵐ x ∂(volume.restrict E₁), 1 ≤ v₁ x) →
      ∀ (v₂ : R2 → ℝ), Measurable v₂ → MemLp v₂ 4 volume →
      (∀ᵐ x ∂(volume.restrict E₂), 1 ≤ v₂ x) →
      K_varENN E_star (E₁ ∪ E₂) ≤ 2 * U_elENN E_star v₁ + 2 * U_elENN E_star v₂ := by
    intro v₁ hv₁_m hv₁_lp hv₁_ge v₂ hv₂_m hv₂_lp hv₂_ge
    have hmax_ge : ∀ᵐ x ∂(volume.restrict (E₁ ∪ E₂)), 1 ≤ max (v₁ x) (v₂ x) := by
      have h1 : ∀ᵐ x ∂(volume.restrict E₁), 1 ≤ max (v₁ x) (v₂ x) := by
        filter_upwards [hv₁_ge] with x hx; exact le_trans hx (le_max_left _ _)
      have h2 : ∀ᵐ x ∂(volume.restrict E₂), 1 ≤ max (v₁ x) (v₂ x) := by
        filter_upwards [hv₂_ge] with x hx; exact le_trans hx (le_max_right _ _)
      rw [ae_iff] at h1 h2 ⊢
      have hle := Measure.restrict_union_le (μ := (volume : Measure R2)) (s := E₁) (s' := E₂)
      have h0 : (volume.restrict E₁ + volume.restrict E₂) {x | ¬1 ≤ max (v₁ x) (v₂ x)} = 0 := by
        change volume.restrict E₁ {x | ¬1 ≤ max (v₁ x) (v₂ x)} +
            volume.restrict E₂ {x | ¬1 ≤ max (v₁ x) (v₂ x)} = 0
        rw [h1, h2, add_zero]
      exact le_antisymm (le_trans (Measure.le_iff'.mp hle _) (le_of_eq h0)) zero_le
    have hle_max : K_varENN E_star (E₁ ∪ E₂) ≤ 2 * U_elENN E_star (fun x => max (v₁ x) (v₂ x)) := by
      unfold K_varENN
      exact mul_le_mul_right (le_trans (iInf_le _ (fun x => max (v₁ x) (v₂ x)))
        (le_trans (iInf_le _ (hv₁_m.max hv₂_m))
          (le_trans (iInf_le _ (memLp_max_four hv₁_m hv₂_m hv₁_lp hv₂_lp)) (iInf_le _ hmax_ge)))) 2
    have hbd : U_elENN E_star (fun x => max (v₁ x) (v₂ x)) ≤ U_elENN E_star v₁ + U_elENN E_star v₂ :=
      le_trans le_self_add (U_elENN_beurling_deny E_star v₁ v₂ hv₁_m hv₂_m)
    rw [← mul_add]
    exact le_trans hle_max (mul_le_mul_right hbd 2)
  -- Take infimum over v₂ then v₁ using ENNReal.add_iInf and ENNReal.mul_iInf_of_ne
  have h1 : ∀ (v₁ : R2 → ℝ), Measurable v₁ → MemLp v₁ 4 volume →
      (∀ᵐ x ∂(volume.restrict E₁), 1 ≤ v₁ x) →
      K_varENN E_star (E₁ ∪ E₂) ≤ 2 * U_elENN E_star v₁ + K_varENN E_star E₂ := by
    intro v₁ hv₁_m hv₁_lp hv₁_ge
    conv_rhs => unfold K_varENN
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.add_iInf]
    refine le_iInf fun v₂ => ?_
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.add_iInf]
    refine le_iInf fun hv₂_m => ?_
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.add_iInf]
    refine le_iInf fun hv₂_lp => ?_
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.add_iInf]
    refine le_iInf fun hv₂_ge => ?_
    exact hpair v₁ hv₁_m hv₁_lp hv₁_ge v₂ hv₂_m hv₂_lp hv₂_ge
  conv_rhs => arg 1; unfold K_varENN
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.iInf_add]
  refine le_iInf fun v₁ => ?_
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.iInf_add]
  refine le_iInf fun hv₁_m => ?_
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.iInf_add]
  refine le_iInf fun hv₁_lp => ?_
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.iInf_add]
  refine le_iInf fun hv₁_ge => ?_
  exact h1 v₁ hv₁_m hv₁_lp hv₁_ge

/-- Finite-union subadditivity of `K_varENN` over any `Finset` of islands (induction via `K_varENN_subadditive`). -/
theorem K_varENN_biUnion_le {ι : Type*} [DecidableEq ι] (E_star : ℝ) (s : Finset ι) (E : ι → Set R2) :
    K_varENN E_star (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, K_varENN E_star (E i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    unfold K_varENN
    have h0 : (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
        (_ : ∀ᵐ x ∂(volume.restrict (∅ : Set R2)), 1 ≤ v x), U_elENN E_star v) ≤
        U_elENN E_star (fun _ => 0) :=
      le_trans (iInf_le _ (fun _ => (0 : ℝ)))
        (le_trans (iInf_le _ measurable_const)
          (le_trans (iInf_le _ (MemLp.zero)) (iInf_le _ (by simp))))
    have hU0 : U_elENN E_star (fun _ => 0) = 0 := by
      unfold U_elENN U_gagENN gagliardoEnergyENN; simp
    rw [hU0] at h0
    have hle0 := mul_le_mul_right h0 2
    simpa using hle0
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (K_varENN_subadditive E_star (E a) (⋃ i ∈ t, E i)) (add_le_add le_rfl ih)

/-- **Theorem 4c ($N$-Island Strict Capacity Subadditivity, $N \ge 2$):**
For $N \ge 2$ contact islands $E_0, \dots, E_{N-1} \subset \mathbb{R}^2$ with finite isolated
capacities and capacitary minimizers $v_0, v_1 \in L^4(\mathbb{R}^2)$ on the first two islands
whose minimum is not a.e. zero:
$$K_{\mathrm{var}}\!\left(\bigcup_{i=0}^{N-1} E_i\right) < \sum_{i=0}^{N-1} K_{\mathrm{var}}(E_i).$$ -/
theorem theorem_4c_N_island_strict_subadditivity {N : ℕ}
    {E_star : ℝ} (hE : 0 < E_star) (E : Fin N → Set R2)
    (i0 i1 : Fin N) (h01 : i0 ≠ i1)
    {v₀ v₁ : R2 → ℝ}
    (hv₀_m : Measurable v₀) (hv₁_m : Measurable v₁)
    (hv₀_lp : MemLp v₀ 4 volume) (hv₁_lp : MemLp v₁ 4 volume)
    (hv₀_ge : ∀ᵐ x ∂(volume.restrict (E i0)), 1 ≤ v₀ x)
    (hv₁_ge : ∀ᵐ x ∂(volume.restrict (E i1)), 1 ≤ v₁ x)
    (hK₀ : K_varENN E_star (E i0) = 2 * U_elENN E_star v₀)
    (hK₁ : K_varENN E_star (E i1) = 2 * U_elENN E_star v₁)
    (hfin₀ : U_elENN E_star v₀ ≠ ⊤) (hfin₁ : U_elENN E_star v₁ ≠ ⊤)
    (hfin_all : ∀ i : Fin N, K_varENN E_star (E i) ≠ ⊤)
    (hmin_nz : volume {x : R2 | min (v₀ x) (v₁ x) ≠ 0} ≠ 0) :
    K_varENN E_star (⋃ i : Fin N, E i) < ∑ i : Fin N, K_varENN E_star (E i) := by
  let rest : Finset (Fin N) := (Finset.univ.erase i0).erase i1
  have hunion : (⋃ i : Fin N, E i) = (E i0 ∪ E i1) ∪ (⋃ i ∈ rest, E i) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union, rest, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h0 : i = i0
      · exact Or.inl (Or.inl (h0 ▸ hi))
      · by_cases h1 : i = i1
        · exact Or.inl (Or.inr (h1 ▸ hi))
        · exact Or.inr ⟨i, ⟨h1, h0⟩, hi⟩
    · rintro ((h | h) | ⟨i, _, hi⟩)
      · exact ⟨i0, h⟩
      · exact ⟨i1, h⟩
      · exact ⟨i, hi⟩
  have hsum : ∑ i : Fin N, K_varENN E_star (E i) =
      (K_varENN E_star (E i0) + K_varENN E_star (E i1)) + ∑ i ∈ rest, K_varENN E_star (E i) := by
    have h1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun i => K_varENN E_star (E i)) (Finset.mem_univ i0)
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => K_varENN E_star (E i)) h1
    rw [← hsplit1, ← hsplit2, add_assoc]
  have hstrict01 : K_varENN E_star (E i0 ∪ E i1) < K_varENN E_star (E i0) + K_varENN E_star (E i1) :=
    theorem_4c_strict_subadditivity hE hv₀_m hv₁_m hv₀_lp hv₁_lp hv₀_ge hv₁_ge hK₀ hK₁ hfin₀ hfin₁ hmin_nz
  have hrest_fin : (∑ i ∈ rest, K_varENN E_star (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => hfin_all i
  rw [hunion, hsum]
  calc K_varENN E_star ((E i0 ∪ E i1) ∪ ⋃ i ∈ rest, E i)
      ≤ K_varENN E_star (E i0 ∪ E i1) + K_varENN E_star (⋃ i ∈ rest, E i) :=
        K_varENN_subadditive E_star _ _
    _ ≤ K_varENN E_star (E i0 ∪ E i1) + ∑ i ∈ rest, K_varENN E_star (E i) :=
        add_le_add le_rfl (K_varENN_biUnion_le E_star rest E)
    _ < (K_varENN E_star (E i0) + K_varENN E_star (E i1)) + ∑ i ∈ rest, K_varENN E_star (E i) :=
        ENNReal.add_lt_add_right hrest_fin hstrict01

/-! ### Corollary 2 — Exact Two-Sided Spectral-Moment Sandwich for Full-Contact Roughness Energy -/

/-- **Corollary 2 (Exact Spectral-Moment Sandwich for Full-Contact Roughness Energy, eq. (4.5)):**
For any nonnegative wavenumber measure $\mu$ supported on $[0, \infty)$ with finite moments
$m_0 = h_{\mathrm{rms}}^2$, $m_1 = \int q\,d\mu$, $m_2 = (h'_{\mathrm{rms}})^2 > 0$,
$m_4 = \kappa_\Delta^2 = 4 (h''_{\mathrm{rms,JJP}})^2 > 0$, and $E^* > 0$:
$$\frac{E^*}{4}\frac{(h'_{\mathrm{rms}})^3}{\kappa_\Delta} = \frac{E^*}{8}\frac{(h'_{\mathrm{rms}})^3}{h''_{\mathrm{rms,JJP}}}
  \le \frac{E^*}{4} m_1 \le \frac{E^*}{4} h_{\mathrm{rms}} h'_{\mathrm{rms}}.$$ -/
theorem cor2_spectral_moment_sandwich {E_star : ℝ} (hE : 0 < E_star)
    {μ : Measure ℝ}
    (h_supp : ∀ᵐ q ∂μ, 0 ≤ q)
    (hm0 : Integrable (fun q : ℝ => q ^ 0) μ)
    (hm1 : Integrable (fun q : ℝ => q ^ 1) μ)
    (hm2 : Integrable (fun q : ℝ => q ^ 2) μ)
    (hm4 : Integrable (fun q : ℝ => q ^ 4) μ)
    (hm1_pos : 0 < spectralMoment μ 1)
    (hm4_pos : 0 < spectralMoment μ 4) :
    let h_rms := Real.sqrt (spectralMoment μ 0)
    let h'_rms := Real.sqrt (spectralMoment μ 2)
    let κ_Δ := Real.sqrt (spectralMoment μ 4)
    let h''_jjp := κ_Δ / 2
    (E_star / 4) * (h'_rms ^ 3 / κ_Δ) = (E_star / 8) * (h'_rms ^ 3 / h''_jjp) ∧
    (E_star / 4) * (h'_rms ^ 3 / κ_Δ) ≤ (E_star / 4) * spectralMoment μ 1 ∧
    (E_star / 4) * spectralMoment μ 1 ≤ (E_star / 4) * h_rms * h'_rms := by
  intro h_rms h'_rms κ_Δ h''_jjp
  have hm0_nn : 0 ≤ spectralMoment μ 0 :=
    integral_nonneg_of_ae (by filter_upwards [h_supp] with q _; positivity)
  have hm2_nn : 0 ≤ spectralMoment μ 2 :=
    integral_nonneg_of_ae (by filter_upwards [h_supp] with q _; positivity)
  have hκ_pos : 0 < κ_Δ := Real.sqrt_pos.mpr hm4_pos
  -- Part 1: exact JJP convention factor 1/8 vs 1/4
  have hconv : (E_star / 4) * (h'_rms ^ 3 / κ_Δ) = (E_star / 8) * (h'_rms ^ 3 / h''_jjp) := by
    dsimp only [h''_jjp]
    field_simp [ne_of_gt hκ_pos]
    ring
  -- Part 2 (Upper bound via Cauchy–Schwarz: m_1^2 ≤ m_0 * m_2 via quadratic discriminant)
  have hcs : spectralMoment μ 1 ^ 2 ≤ spectralMoment μ 0 * spectralMoment μ 2 := by
    have hquad : ∀ t : ℝ, 0 ≤ spectralMoment μ 0 + 2 * t * spectralMoment μ 1 + t ^ 2 * spectralMoment μ 2 := by
      intro t
      have h0 : 0 ≤ ∫ q : ℝ, (1 + t * q) ^ 2 ∂μ := integral_nonneg (fun q => sq_nonneg _)
      have hrew : ∀ q : ℝ, (1 + t * q) ^ 2 = (q ^ 0 + (2 * t) * q ^ 1) + t ^ 2 * q ^ 2 := by
        intro q; ring
      simp_rw [hrew] at h0
      have h01 : Integrable (fun q : ℝ => q ^ 0 + (2 * t) * q ^ 1) μ :=
        hm0.add (hm1.const_mul (2 * t))
      rw [integral_add h01 (hm2.const_mul (t ^ 2)),
          integral_add hm0 (hm1.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
      exact h0
    by_cases h2z : spectralMoment μ 2 = 0
    · rw [h2z, mul_zero]
      have hm1z : spectralMoment μ 1 = 0 := by
        by_contra hne
        have h := hquad (-(spectralMoment μ 0 + 1) / (2 * spectralMoment μ 1))
        rw [h2z, mul_zero, add_zero] at h
        have hcancel : 2 * (-(spectralMoment μ 0 + 1) / (2 * spectralMoment μ 1)) * spectralMoment μ 1 =
            -(spectralMoment μ 0 + 1) := by field_simp [hne]
        linarith
      simp [hm1z]
    · have hm2_pos : 0 < spectralMoment μ 2 := lt_of_le_of_ne hm2_nn (Ne.symm h2z)
      have h := hquad (-spectralMoment μ 1 / spectralMoment μ 2)
      have hmul := mul_nonneg (le_of_lt hm2_pos) h
      have halg : spectralMoment μ 2 *
          (spectralMoment μ 0 + 2 * (-spectralMoment μ 1 / spectralMoment μ 2) * spectralMoment μ 1 +
            (-spectralMoment μ 1 / spectralMoment μ 2) ^ 2 * spectralMoment μ 2) =
          spectralMoment μ 0 * spectralMoment μ 2 - spectralMoment μ 1 ^ 2 := by
        field_simp [ne_of_gt hm2_pos]; ring
      linarith
  have hupper : (E_star / 4) * spectralMoment μ 1 ≤ (E_star / 4) * h_rms * h'_rms := by
    have hm1_le : spectralMoment μ 1 ≤ h_rms * h'_rms := by
      dsimp only [h_rms, h'_rms]
      rw [← Real.sqrt_mul hm0_nn, ← Real.sqrt_sq (le_of_lt hm1_pos)]
      exact Real.sqrt_le_sqrt hcs
    have hE4 : 0 ≤ E_star / 4 := by positivity
    calc
      (E_star / 4) * spectralMoment μ 1 ≤ (E_star / 4) * (h_rms * h'_rms) :=
        mul_le_mul_of_nonneg_left hm1_le hE4
      _ = (E_star / 4) * h_rms * h'_rms := by ring
  -- Part 3 (Lower bound via Young's inequality (2/3, 1/3): m_2^3 ≤ m_1^2 * m_4)
  have hholder : spectralMoment μ 2 ^ 3 ≤ spectralMoment μ 1 ^ 2 * spectralMoment μ 4 := by
    set t := (spectralMoment μ 4 / spectralMoment μ 1) ^ ((1 / 3 : ℝ))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hm4_pos hm1_pos) _
    -- Pointwise Young's inequality: q^2 ≤ (2/3) * t * q + (1/3) * t^(-2) * q^4 for q ≥ 0!
    -- Elementary algebraic proof: (2/3) t q + (1/3) t^(-2) q^4 - q^2 = (q / (3 t^2)) * (q - t)^2 * (q + 2 t) ≥ 0!!
    have hpt : ∀ᵐ q ∂μ, q ^ 2 ≤ (2 / 3 : ℝ) * t * q ^ 1 + (1 / 3 : ℝ) * t⁻¹ ^ 2 * q ^ 4 := by
      filter_upwards [h_supp] with q hq
      have hdiff : (2 / 3 : ℝ) * t * q ^ 1 + (1 / 3 : ℝ) * t⁻¹ ^ 2 * q ^ 4 - q ^ 2 =
          (q / (3 * t ^ 2)) * (q - t) ^ 2 * (q + 2 * t) := by
        field_simp [ne_of_gt ht_pos]; ring
      have hnn : 0 ≤ (q / (3 * t ^ 2)) * (q - t) ^ 2 * (q + 2 * t) := by positivity
      linarith
    have hint_rhs : Integrable (fun q : ℝ => (2 / 3 : ℝ) * t * q ^ 1 + (1 / 3 : ℝ) * t⁻¹ ^ 2 * q ^ 4) μ :=
      (hm1.const_mul ((2 / 3 : ℝ) * t)).add (hm4.const_mul ((1 / 3 : ℝ) * t⁻¹ ^ 2))
    have hle := integral_mono_ae hm2 hint_rhs hpt
    rw [integral_add (hm1.const_mul _) (hm4.const_mul _), integral_const_mul, integral_const_mul] at hle
    change spectralMoment μ 2 ≤ (2 / 3 : ℝ) * t * spectralMoment μ 1 + (1 / 3 : ℝ) * t⁻¹ ^ 2 * spectralMoment μ 4 at hle
    have ht3 : t ^ 3 = spectralMoment μ 4 / spectralMoment μ 1 := by
      dsimp only [t]
      rw [← Real.rpow_natCast ((spectralMoment μ 4 / spectralMoment μ 1) ^ ((1 / 3 : ℝ))) 3,
          ← Real.rpow_mul (le_of_lt (div_pos hm4_pos hm1_pos))]
      norm_num
    have hsimp : (2 / 3 : ℝ) * t * spectralMoment μ 1 + (1 / 3 : ℝ) * t⁻¹ ^ 2 * spectralMoment μ 4 =
        t * spectralMoment μ 1 := by
      have hm4_eq : spectralMoment μ 4 = t ^ 3 * spectralMoment μ 1 := by
        rw [ht3, div_mul_cancel₀ _ (ne_of_gt hm1_pos)]
      rw [hm4_eq]
      field_simp [ne_of_gt ht_pos]
      ring
    rw [hsimp] at hle
    have hpow3 : spectralMoment μ 2 ^ 3 ≤ (t * spectralMoment μ 1) ^ 3 :=
      pow_le_pow_left₀ hm2_nn hle 3
    rw [mul_pow, ht3] at hpow3
    have hrhs_eq : spectralMoment μ 4 / spectralMoment μ 1 * spectralMoment μ 1 ^ 3 =
        spectralMoment μ 1 ^ 2 * spectralMoment μ 4 := by
      field_simp [ne_of_gt hm1_pos]
    rwa [hrhs_eq] at hpow3
  have hlower : (E_star / 4) * (h'_rms ^ 3 / κ_Δ) ≤ (E_star / 4) * spectralMoment μ 1 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hκ_pos]
    have hsq : (h'_rms ^ 3) ^ 2 ≤ (spectralMoment μ 1 * κ_Δ) ^ 2 := by
      dsimp only [h'_rms, κ_Δ]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hm4_pos), ← pow_mul, mul_comm 3 2, pow_mul,
          Real.sq_sqrt hm2_nn]
      exact hholder
    nlinarith [pow_nonneg (Real.sqrt_nonneg (spectralMoment μ 2)) 3,
               mul_nonneg (le_of_lt hm1_pos) (le_of_lt hκ_pos)]
  exact ⟨hconv, hlower, hupper⟩

/-- Exact linear dilation scaling of variational flat-punch stiffness `K_varENN`:
for every `E_star`, set `Ω : Set R2`, and scale factor `c > 0`,
`K_varENN E_star ((fun x : R2 => c • x) '' Ω) = ENNReal.ofReal c * K_varENN E_star Ω`. -/
theorem K_varENN_scale (E_star : ℝ) (Ω : Set R2) {c : ℝ} (hc : 0 < c) :
    K_varENN E_star ((fun x : R2 => c • x) '' Ω) = ENNReal.ofReal c * K_varENN E_star Ω := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hbc_iff : ∀ (v : R2 → ℝ), Measurable v →
      ((∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ v x) ↔
       (∀ᵐ y ∂(volume.restrict Ω), 1 ≤ dilate c v y)) := by
    intro v hv_m
    let e : R2 ≃ᵐ R2 := Homeomorph.toMeasurableEquiv (Homeomorph.smulOfNeZero c hcne)
    have hmap : Measure.map e (volume.restrict Ω) =
        ENNReal.ofReal (c⁻¹ ^ 2) • volume.restrict ((fun y : R2 => c • y) '' Ω) := by
      ext s hs
      rw [Measure.map_apply e.measurable hs, Measure.restrict_apply (e.measurable hs),
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
      have hpre : e ⁻¹' s ∩ Ω = c⁻¹ • (s ∩ (fun y : R2 => c • y) '' Ω) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_smul_set, Set.mem_image]
        change (c • x ∈ s ∧ x ∈ Ω) ↔ ∃ y, (y ∈ s ∧ ∃ z ∈ Ω, c • z = y) ∧ c⁻¹ • y = x
        constructor
        · rintro ⟨hx1, hx2⟩
          exact ⟨c • x, ⟨hx1, x, hx2, rfl⟩, inv_smul_smul₀ hcne x⟩
        · rintro ⟨y, ⟨hy1, z, hz, rfl⟩, hinv⟩
          rw [inv_smul_smul₀ hcne] at hinv
          subst hinv
          exact ⟨hy1, hz⟩
      rw [hpre, Measure.addHaar_smul (volume : Measure R2) c⁻¹]
      simp only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos (inv_pos.mpr hc) 2)]
    have hsmul_ae : (∀ᵐ x ∂(Measure.map e (volume.restrict Ω)), 1 ≤ v x) ↔
        (∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ v x) := by
      rw [hmap, ae_iff, ae_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero]
      simp [hcne]
    rw [← hsmul_ae, ae_map_iff e.measurable.aemeasurable (measurableSet_le measurable_const hv_m)]
    rfl
  unfold K_varENN
  have hinf_eq :
      (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
          (_ : ∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ v x), U_elENN E_star v) =
      ENNReal.ofReal c *
        (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
          (_ : ∀ᵐ y ∂(volume.restrict Ω), 1 ≤ w y), U_elENN E_star w) := by
    have h1 : ENNReal.ofReal c⁻¹ *
        (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
            (_ : ∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ v x), U_elENN E_star v) ≤
        (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
            (_ : ∀ᵐ y ∂(volume.restrict Ω), 1 ≤ w y), U_elENN E_star w) := by
      apply le_iInf; intro w; apply le_iInf; intro hw_m; apply le_iInf; intro hw_lp; apply le_iInf; intro hw
      have hv_m : Measurable (dilate c⁻¹ w) := measurable_dilate hw_m
      have hv_lp : MemLp (dilate c⁻¹ w) 4 volume := memLp_dilate (inv_pos.mpr hc) hw_m hw_lp
      have hv_bc : ∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ dilate c⁻¹ w x := by
        rw [hbc_iff _ hv_m]
        have heq : dilate c (dilate c⁻¹ w) = w := by ext y; simp [dilate, inv_smul_smul₀ hcne]
        rwa [heq]
      calc
        ENNReal.ofReal c⁻¹ *
            (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
                (_ : ∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ v x), U_elENN E_star v)
            ≤ ENNReal.ofReal c⁻¹ * U_elENN E_star (dilate c⁻¹ w) :=
            mul_le_mul_right (le_trans (iInf_le _ (dilate c⁻¹ w))
              (le_trans (iInf_le _ hv_m) (le_trans (iInf_le _ hv_lp) (iInf_le _ hv_bc)))) _
        _ = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (c⁻¹)⁻¹ * U_elENN E_star w) := by
            rw [U_elENN_dilate E_star w (inv_pos.mpr hc)]
        _ = (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c) * U_elENN E_star w := by rw [inv_inv, mul_assoc]
        _ = U_elENN E_star w := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hc)), inv_mul_cancel₀ hcne,
              ENNReal.ofReal_one, one_mul]
    apply le_antisymm
    · calc
        (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
            (_ : ∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ v x), U_elENN E_star v)
            = (ENNReal.ofReal c * ENNReal.ofReal c⁻¹) *
                (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
                  (_ : ∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ v x), U_elENN E_star v) := by
              rw [← ENNReal.ofReal_mul (le_of_lt hc), mul_inv_cancel₀ hcne, ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ *
                (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
                  (_ : ∀ᵐ x ∂(volume.restrict ((fun y : R2 => c • y) '' Ω)), 1 ≤ v x), U_elENN E_star v)) := by
              rw [mul_assoc]
        _ ≤ ENNReal.ofReal c *
              (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
                (_ : ∀ᵐ y ∂(volume.restrict Ω), 1 ≤ w y), U_elENN E_star w) :=
              mul_le_mul_right h1 _
    · apply le_iInf; intro v; apply le_iInf; intro hv_m; apply le_iInf; intro hv_lp; apply le_iInf; intro hv
      have hw_m : Measurable (dilate c v) := measurable_dilate hv_m
      have hw_lp : MemLp (dilate c v) 4 volume := memLp_dilate hc hv_m hv_lp
      have hw_bc : ∀ᵐ y ∂(volume.restrict Ω), 1 ≤ dilate c v y := (hbc_iff v hv_m).mp hv
      calc
        ENNReal.ofReal c *
            (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
              (_ : ∀ᵐ y ∂(volume.restrict Ω), 1 ≤ w y), U_elENN E_star w)
            ≤ ENNReal.ofReal c * U_elENN E_star (dilate c v) :=
            mul_le_mul_right (le_trans (iInf_le _ (dilate c v))
              (le_trans (iInf_le _ hw_m) (le_trans (iInf_le _ hw_lp) (iInf_le _ hw_bc)))) _
        _ = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * U_elENN E_star v) := by
            rw [U_elENN_dilate E_star v hc]
        _ = (ENNReal.ofReal c * ENNReal.ofReal c⁻¹) * U_elENN E_star v := by rw [mul_assoc]
        _ = U_elENN E_star v := by
            rw [← ENNReal.ofReal_mul (le_of_lt hc), mul_inv_cancel₀ hcne, ENNReal.ofReal_one, one_mul]
  rw [hinf_eq]
  ring

/-- Unconditional $N$-island non-strict capacity subadditivity:
`K_varENN E_star (⋃ i : Fin N, E i) ≤ ∑ i : Fin N, K_varENN E_star (E i)` for every `N : ℕ`. -/
theorem K_varENN_N_subadditive (E_star : ℝ) :
    ∀ (N : ℕ) (E : Fin N → Set R2),
      K_varENN E_star (⋃ i : Fin N, E i) ≤ ∑ i : Fin N, K_varENN E_star (E i)
  | 0, E => by
      simp only [Set.iUnion_of_empty, Finset.univ_eq_empty, Finset.sum_empty]
      unfold K_varENN
      have h0 : (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
          (_ : ∀ᵐ x ∂(volume.restrict (∅ : Set R2)), 1 ≤ v x), U_elENN E_star v) ≤
          U_elENN E_star (fun _ => 0) :=
        le_trans (iInf_le _ (fun _ => 0)) (le_trans (iInf_le _ measurable_const)
          (le_trans (iInf_le _ (MemLp.zero)) (iInf_le _ (by simp))))
      have hz : U_elENN E_star (fun _ => 0) = 0 := by
        unfold U_elENN U_gagENN gagliardoEnergyENN; simp
      rw [hz] at h0
      have heq0 : (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
          (_ : ∀ᵐ x ∂(volume.restrict (∅ : Set R2)), 1 ≤ v x), U_elENN E_star v) = 0 :=
        le_antisymm h0 zero_le
      rw [heq0, mul_zero]
  | n + 1, E => by
      rw [Fin.sum_univ_castSucc]
      have hunion : (⋃ i : Fin (n + 1), E i) = (⋃ i : Fin n, E i.castSucc) ∪ E (Fin.last n) := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ ?_ i hi
          · intro h; exact Or.inr h
          · intro j h; exact Or.inl ⟨j, h⟩
        · rintro (⟨j, hj⟩ | h)
          · exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last n, h⟩
      rw [hunion]
      exact le_trans (K_varENN_subadditive E_star _ _)
        (add_le_add_left (K_varENN_N_subadditive E_star n (fun j => E j.castSucc)) _)

end AdhesionContactLaw
