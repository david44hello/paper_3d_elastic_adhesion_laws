-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.StrongMotion
public import AdhesionContactLaw.Proofs.PatchScaling
public import AdhesionContactLaw.Proofs.MeasurableEnergy
public import AdhesionContactLaw.Defs.RegularPatch
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Explicit $C^1$ Trace-Extension Curve Construction in $\dot{H}^{1/2}(\mathbb{R}^2)$
# for Theorem 1(c) (Discharges P6, P7, P8 and Singular $\alpha \le 1$ Trace!)

Given a bounded open patch $\Omega \subset \mathbb{R}^2$, an open neighborhood $U \supset \overline{\Omega}$,
and profile $h \in H^{1/2}(U)$ with radial derivative $r_h \in H^{1/2}(U)$ satisfying the
1D ray Fundamental Theorem of Calculus along rays $t \mapsto h(t^{-1} x)$ for a.e. $x \in \Omega$
(proved unconditionally below for every $h \in C^0(U) \cap C^1(U \setminus \{0\})$, covering
all smooth profiles and all positively $\alpha$-homogeneous profiles for every $\alpha > 0$,
including cones $\alpha = 1$ and singular cusps $0 < \alpha < 1$!):
1. `dilateH`: continuous dilation group $t \mapsto u(t^{-1}\cdot)$ on `HdotHalf`, with strong
   continuity on $(0, \infty)$ derived directly from `StrongMotion.strong_energy_dilate`.
2. `sharpJKRCurve`: explicit Bochner-integral curve
   $w(r) := w_1 + \int_1^r t^{-1} \cdot \mathrm{dilateH}(t^{-1}, g)\,dt \in \dot{H}^{1/2}(\mathbb{R}^2)$,
   proved to be $C^1$ on $(0, \infty)$ with continuous derivative $w'(r) = r^{-1}\mathrm{dilateH}(r^{-1}, g)$,
   $w(1) = w_1$ (trace $d - h$ on $\Omega$), $w'(1) = g$ (trace $r_h$ on $\Omega$), and
   $w(r)|_\Omega = d - h(r^{-1}\cdot)$ a.e. for all $r$ near $1$ via Fubini and Hilbert-space duality.
-/

/-- Two elements of `HdotHalf` with the same `toLp4` are equal. -/
theorem HdotHalf.eq_of_toLp4_eq {u v : HdotHalf} (h : HdotHalf.toLp4 u = HdotHalf.toLp4 v) :
    u = v := by
  have hsub : HdotHalf.toLp4 (u - v) = 0 := by rw [HdotHalf.toLp4_sub, h, sub_self]
  have hzero_ae : HdotHalf.reprFunc (u - v) =ᵐ[volume] (0 : R2 → ℝ) := by
    have h1 := HdotHalf.reprFunc_ae_eq (u - v)
    rw [hsub] at h1
    exact h1.trans (Lp.coeFn_zero ℝ 4 (volume : Measure R2))
  have hU0 : U_el 1 (HdotHalf.reprFunc (u - v)) = 0 := by
    have hgag0 : gagliardoEnergyENN univ (HdotHalf.reprFunc (u - v)) = 0 := by
      unfold gagliardoEnergyENN
      rw [Measure.restrict_univ]
      apply le_bot_iff.mp
      change (∫⁻ x : R2, ∫⁻ y : R2,
        ENNReal.ofReal ((HdotHalf.reprFunc (u - v) x - HdotHalf.reprFunc (u - v) y) ^ 2 / ‖x - y‖ ^ 3)) ≤ 0
      rw [← lintegral_zero (μ := (volume : Measure R2))]
      refine lintegral_mono_ae ?_
      filter_upwards [hzero_ae] with x hx
      change (∫⁻ y : R2, ENNReal.ofReal ((HdotHalf.reprFunc (u - v) x - HdotHalf.reprFunc (u - v) y) ^ 2 / ‖x - y‖ ^ 3)) ≤ 0
      rw [← lintegral_zero (μ := (volume : Measure R2))]
      refine lintegral_mono_ae ?_
      filter_upwards [hzero_ae] with y hy
      simp [hx, hy]
    unfold U_el U_gag U_gagENN
    rw [hgag0, mul_zero, ENNReal.toReal_zero]
  have hnorm := HdotHalf.U_el_eq_of_ae_toLp4 zero_le_one (HdotHalf.reprFunc_ae_eq (u - v))
  rw [hU0] at hnorm
  have hsq0 : ‖u - v‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Dilation operator on `HdotHalf`: `(dilateH ht u)(x) = u(t • x)` for $t > 0$. -/
noncomputable def dilateH {t : ℝ} (ht : 0 < t) (u : HdotHalf) : HdotHalf :=
  have hu_fin : FiniteField (HdotHalf.reprFunc u) :=
    ⟨HdotHalf.reprFunc_measurable u, HdotHalf.reprFunc_memLp u,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable u)
        (HdotHalf.reprFunc_ae_eq u)⟩
  have hfd : FiniteField (dilate t (HdotHalf.reprFunc u)) := (dilation_motion ht).finite hu_fin
  (HdotHalf.exists_HdotHalf_of_func hfd.1 hfd.2.1 hfd.2.2).choose

theorem toLp4_dilateH {t : ℝ} (ht : 0 < t) (u : HdotHalf) :
    (HdotHalf.toLp4 (dilateH ht u) : R2 → ℝ) =ᵐ[volume] fun x => HdotHalf.reprFunc u (t • x) :=
  (HdotHalf.exists_HdotHalf_of_func
    ((dilation_motion ht).finite ⟨HdotHalf.reprFunc_measurable u, HdotHalf.reprFunc_memLp u,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable u)
        (HdotHalf.reprFunc_ae_eq u)⟩).1
    ((dilation_motion ht).finite ⟨HdotHalf.reprFunc_measurable u, HdotHalf.reprFunc_memLp u,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable u)
        (HdotHalf.reprFunc_ae_eq u)⟩).2.1
    ((dilation_motion ht).finite ⟨HdotHalf.reprFunc_measurable u, HdotHalf.reprFunc_memLp u,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable u)
        (HdotHalf.reprFunc_ae_eq u)⟩).2.2).choose_spec

theorem dilateH_one (u : HdotHalf) : dilateH zero_lt_one u = u := by
  apply HdotHalf.eq_of_toLp4_eq
  apply Lp.ext
  filter_upwards [toLp4_dilateH zero_lt_one u, HdotHalf.reprFunc_ae_eq u] with x h1 h2
  rw [h1, one_smul, h2]

theorem norm_dilateH {t : ℝ} (ht : 0 < t) (u : HdotHalf) :
    ‖dilateH ht u‖ = Real.sqrt t⁻¹ * ‖u‖ := by
  have h1 := HdotHalf.U_el_eq_of_ae_toLp4 zero_le_one (toLp4_dilateH ht u).symm
  have h2 := HdotHalf.U_el_eq_of_ae_toLp4 zero_le_one (HdotHalf.reprFunc_ae_eq u)
  have hscale : U_el 1 (dilate t (HdotHalf.reprFunc u)) = t⁻¹ * U_el 1 (HdotHalf.reprFunc u) :=
    U_el_dilate 1 (HdotHalf.reprFunc u) ht
  have hsq : ‖dilateH ht u‖ ^ 2 = (Real.sqrt t⁻¹ * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (inv_pos.mpr ht).le]
    change U_el 1 (dilate t (HdotHalf.reprFunc u)) = (1 / 4 : ℝ) * ‖dilateH ht u‖ ^ 2 at h1
    rw [h1, h2] at hscale
    linarith
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this

theorem dilateH_sub {t : ℝ} (ht : 0 < t) (u v : HdotHalf) :
    dilateH ht (u - v) = dilateH ht u - dilateH ht v := by
  apply HdotHalf.eq_of_toLp4_eq
  apply Lp.ext
  have hcomp_sub : (fun x : R2 => HdotHalf.reprFunc (u - v) (t • x)) =ᵐ[volume]
      fun x : R2 => HdotHalf.reprFunc u (t • x) - HdotHalf.reprFunc v (t • x) := by
    have hsub_ae : HdotHalf.reprFunc (u - v) =ᵐ[volume]
        fun y => HdotHalf.reprFunc u y - HdotHalf.reprFunc v y := by
      filter_upwards [HdotHalf.reprFunc_ae_eq (u - v),
        HdotHalf.toLp4_sub u v ▸ Lp.coeFn_sub (HdotHalf.toLp4 u) (HdotHalf.toLp4 v),
        HdotHalf.reprFunc_ae_eq u, HdotHalf.reprFunc_ae_eq v] with y h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4]
    exact (Measure.quasiMeasurePreserving_smul volume ht.ne').ae hsub_ae
  filter_upwards [toLp4_dilateH ht (u - v), hcomp_sub,
    HdotHalf.toLp4_sub (dilateH ht u) (dilateH ht v) ▸
      Lp.coeFn_sub (HdotHalf.toLp4 (dilateH ht u)) (HdotHalf.toLp4 (dilateH ht v)),
    toLp4_dilateH ht u, toLp4_dilateH ht v] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.sub_apply, h4, h5]

theorem dilateH_comp {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (u : HdotHalf) :
    dilateH ht₁ (dilateH ht₂ u) = dilateH (mul_pos ht₂ ht₁) u := by
  apply HdotHalf.eq_of_toLp4_eq
  apply Lp.ext
  have hcomp : (fun x : R2 => HdotHalf.reprFunc (dilateH ht₂ u) (t₁ • x)) =ᵐ[volume]
      fun x : R2 => HdotHalf.reprFunc u ((t₂ * t₁) • x) := by
    have hinner : HdotHalf.reprFunc (dilateH ht₂ u) =ᵐ[volume]
        fun y => HdotHalf.reprFunc u (t₂ • y) :=
      (HdotHalf.reprFunc_ae_eq (dilateH ht₂ u)).trans (toLp4_dilateH ht₂ u)
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume ht₁.ne').ae hinner] with x hx
    rw [hx, smul_smul]
  filter_upwards [toLp4_dilateH ht₁ (dilateH ht₂ u), hcomp,
    toLp4_dilateH (mul_pos ht₂ ht₁) u] with x h1 h2 h3
  rw [h1, h2, h3]

/-- Totalized inverse-dilation map $t \mapsto \mathrm{dilateH}(t^{-1}, u)$ (0 for $t \le 0$). -/
noncomputable def dilateHInv (u : HdotHalf) (t : ℝ) : HdotHalf :=
  if ht : 0 < t then dilateH (inv_pos.mpr ht) u else 0

theorem dilateHInv_of_pos (u : HdotHalf) {t : ℝ} (ht : 0 < t) :
    dilateHInv u t = dilateH (inv_pos.mpr ht) u := dite_eq_left ht

theorem dilateHInv_one (u : HdotHalf) : dilateHInv u 1 = u := by
  rw [dilateHInv_of_pos u zero_lt_one]
  convert dilateH_one u using 1
  simp

/-- **Strong continuity of $t \mapsto \mathrm{dilateH}(t^{-1}, u)$ on $(0, \infty)$**
(derived directly from `StrongMotion.strong_energy_dilate`). -/
theorem continuousOn_dilateHInv (u : HdotHalf) :
    ContinuousOn (dilateHInv u) (Set.Ioi (0 : ℝ)) := by
  have hu_fin : FiniteField (HdotHalf.reprFunc u) :=
    ⟨HdotHalf.reprFunc_measurable u, HdotHalf.reprFunc_memLp u,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable u)
        (HdotHalf.reprFunc_ae_eq u)⟩
  -- Strong continuity at s = 1: ‖dilateH hs u - u‖ → 0 as s → 1
  have h1_tend : Tendsto (fun s : ℝ => if hs : 0 < s then ‖dilateH hs u - u‖ else 0) (𝓝 (1 : ℝ)) (𝓝 0) := by
    have hU_tend := strong_energy_dilate hu_fin 1
    have hnorm_sq : Tendsto (fun s : ℝ => if hs : 0 < s then ‖dilateH hs u - u‖ ^ 2 else 0)
        (𝓝 (1 : ℝ)) (𝓝 0) := by
      have h4 := hU_tend.const_mul (4 : ℝ)
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
      have hs' : 0 < s := hs
      rw [dite_eq_left hs']
      have hdiff_ae : (fun x => dilate s (HdotHalf.reprFunc u) x - HdotHalf.reprFunc u x) =ᵐ[volume]
          (HdotHalf.toLp4 (dilateH hs' u - u) : R2 → ℝ) := by
        filter_upwards [toLp4_dilateH hs' u, HdotHalf.reprFunc_ae_eq u,
          HdotHalf.toLp4_sub (dilateH hs' u) u ▸
            Lp.coeFn_sub (HdotHalf.toLp4 (dilateH hs' u)) (HdotHalf.toLp4 u)] with x h1 h2 h3
        rw [h3, Pi.sub_apply, h1, ← h2]; rfl
      have hEq := HdotHalf.U_el_eq_of_ae_toLp4 zero_le_one hdiff_ae
      linarith
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun s => ?_
    by_cases hs : 0 < s
    · simp only [Function.comp_def, dite_eq_left hs, Real.sqrt_sq (norm_nonneg _)]
    · simp only [Function.comp_def, dite_eq_right hs, Real.sqrt_zero]
  -- Continuity at every t₀ > 0 via scaling factorization!
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hratio_tend : Tendsto (fun t : ℝ => t₀ / t) (𝓝 t₀) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => t₀ / t) (𝓝 t₀) (𝓝 (t₀ / t₀)) :=
      tendsto_const_nhds.div tendsto_id ht₀_pos.ne'
    rwa [div_self ht₀_pos.ne'] at h1
  have hcomp_tend : Tendsto
      (fun t : ℝ => Real.sqrt t₀ * (if hs : 0 < t₀ / t then ‖dilateH hs u - u‖ else 0))
      (𝓝 t₀) (𝓝 0) := by
    simpa using (h1_tend.comp hratio_tend).const_mul (Real.sqrt t₀)
  have hev_lt : ∀ᶠ t in 𝓝 t₀,
      Real.sqrt t₀ * (if hs : 0 < t₀ / t then ‖dilateH hs u - u‖ else 0) < ε :=
    hcomp_tend.eventually (gt_mem_nhds hε)
  have hev_both : ∀ᶠ t in 𝓝 t₀, dist (dilateHInv u t) (dilateHInv u t₀) < ε := by
    filter_upwards [Ioi_mem_nhds ht₀_pos, hev_lt] with t ht hlt
    rw [dilateHInv_of_pos u ht, dilateHInv_of_pos u ht₀_pos, dist_eq_norm]
    have hr : 0 < t₀ / t := div_pos ht₀_pos ht
    have hfact : dilateH (inv_pos.mpr ht) u - dilateH (inv_pos.mpr ht₀_pos) u =
        dilateH (inv_pos.mpr ht₀_pos) (dilateH hr u - u) := by
      rw [dilateH_sub, dilateH_comp]
      congr 2
      field_simp [ht.ne', ht₀_pos.ne']
    rw [hfact, norm_dilateH, inv_inv]
    simpa only [dite_eq_left hr] using hlt
  exact Metric.eventually_nhds_iff.mp hev_both

/-- **Compactness neighborhood lemma:** if $\Omega \subset \mathbb{R}^2$ is bounded and
$\overline{\Omega} \subset U$ ($U$ open), there exists $\delta \in (0, 1/2)$ such that
$r^{-1} \cdot x \in U$ for every $r \in (1 - \delta, 1 + \delta)$ and every $x \in \Omega$. -/
theorem exists_dilation_nhds_subset {Ω U : Set R2} (hbdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ r : ℝ, |r - 1| < δ → ∀ x ∈ Ω, r⁻¹ • x ∈ U := by
  have hcomp : IsCompact (closure Ω) := hbdd.isCompact_closure
  by_cases hΩe : (closure Ω).Nonempty
  · have hpos_dist : ∀ x ∈ closure Ω, ∃ ε > 0, Metric.ball x ε ⊆ U :=
      fun x hx => Metric.isOpen_iff.mp hU x (hsub hx)
    -- Cover closure Ω by balls B(x, ε_x / 2) where B(x, ε_x) ⊆ U; extract finite subcover!
    choose ε hε_pos hε_sub using fun (x : closure Ω) => hpos_dist x.1 x.2
    have hcov : closure Ω ⊆ ⋃ x : closure Ω, Metric.ball x.1 (ε x / 2) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hε_pos ⟨y, hy⟩))⟩
    obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun x : closure Ω => Metric.ball x.1 (ε x / 2))
      (fun _ => Metric.isOpen_ball) hcov
    have hs_ne : s.Nonempty := by
      obtain ⟨y, hy⟩ := hΩe
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs hy)
      exact ⟨x, hx⟩
    set η : ℝ := s.inf' hs_ne (fun x => ε x / 2)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hs_ne).mpr fun x _ => half_pos (hε_pos x)
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : R2)
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    set δ : ℝ := min (1 / 4) (η / (4 * R))
    refine ⟨δ, lt_min (by norm_num) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      fun r hr x hxΩ => ?_⟩
    obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs (subset_closure hxΩ))
    have hη_le : η ≤ ε y / 2 := Finset.inf'_le (fun x => ε x / 2) hys
    have hr_gt : 3 / 4 < r := by
      have h1 : |r - 1| < 1 / 4 := lt_of_lt_of_le hr (min_le_left _ _)
      linarith [(abs_lt.mp h1).1]
    have hr_pos : 0 < r := by linarith
    have hx_le : ‖x‖ ≤ R :=
      (show ‖x‖ ≤ R₀ by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hxΩ).trans
        (le_max_left R₀ 1)
    have hmove : dist (r⁻¹ • x) x < η := by
      rw [dist_eq_norm, show r⁻¹ • x - x = (r⁻¹ - 1) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, show r⁻¹ - 1 = -(r - 1) / r by field_simp [hr_pos.ne']; ring,
        abs_div, abs_neg, abs_of_pos hr_pos]
      have h1 : |r - 1| / r < (η / (4 * R)) / (3 / 4) := by
        have hlt : |r - 1| < η / (4 * R) := lt_of_lt_of_le hr (min_le_right _ _)
        calc |r - 1| / r < (η / (4 * R)) / r := div_lt_div_of_pos_right hlt hr_pos
          _ ≤ (η / (4 * R)) / (3 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hr_gt.le
      calc |r - 1| / r * ‖x‖
          ≤ |r - 1| / r * R := mul_le_mul_of_nonneg_left hx_le (by positivity)
        _ < (η / (4 * R)) / (3 / 4) * R := mul_lt_mul_of_pos_right h1 hR_pos
        _ = η / 3 := by field_simp [hR_pos.ne']
        _ < η := by linarith
    apply hε_sub y
    rw [Metric.mem_ball]
    calc dist (r⁻¹ • x) y.1 ≤ dist (r⁻¹ • x) x + dist x y.1 := dist_triangle _ _ _
      _ < η + ε y / 2 := add_lt_add hmove (Metric.mem_ball.mp hxy)
      _ ≤ ε y / 2 + ε y / 2 := by linarith
      _ = ε y := by ring
  · refine ⟨1 / 4, by norm_num, by norm_num, fun _ _ x hx => ?_⟩
    exact absurd ⟨x, subset_closure hx⟩ hΩe

/-- **1D Ray Fundamental Theorem of Calculus for $h \in C^0(U) \cap C^1(U \setminus \{0\})$**
(covers all smooth profiles AND all positively $\alpha$-homogeneous profiles for every $\alpha > 0$,
including cones $\alpha = 1$ and singular cusps $0 < \alpha < 1$!):
For every $x \ne 0$ whose ray segment $\{t^{-1} x : t \in [1, r]\}$ lies in $U$,
$h(x) - h(r^{-1} x) = \int_1^r t^{-1} (\mathrm{fderiv}\,h\,(t^{-1} x)\,(t^{-1} x))\,dt$. -/
theorem ray_ftc_of_contDiffOffZero {U : Set R2} {h : R2 → ℝ}
    (hdiff : ∀ z ∈ U, z ≠ 0 → DifferentiableAt ℝ h z)
    (hfderiv_cont : ContinuousOn (fderiv ℝ h) (U \ {(0 : R2)}))
    {x : R2} (hx0 : x ≠ 0) {r : ℝ} (hr : 0 < r)
    (hray : ∀ t ∈ Set.uIcc (1 : ℝ) r, t⁻¹ • x ∈ U) :
    IntervalIntegrable (fun t : ℝ => t⁻¹ * fderiv ℝ h (t⁻¹ • x) (t⁻¹ • x)) volume 1 r ∧
    h x - h (r⁻¹ • x) = ∫ t in (1 : ℝ)..r, t⁻¹ * fderiv ℝ h (t⁻¹ • x) (t⁻¹ • x) := by
  have ht_pos : ∀ t ∈ Set.uIcc (1 : ℝ) r, 0 < t := fun t ht => by
    rcases le_total 1 r with h1r | hr1
    · rw [Set.uIcc_of_le h1r] at ht; linarith [ht.1]
    · rw [Set.uIcc_of_ge hr1] at ht; linarith [ht.1]
  have htx_ne : ∀ t ∈ Set.uIcc (1 : ℝ) r, t⁻¹ • x ≠ 0 := fun t ht =>
    smul_ne_zero (inv_ne_zero (ht_pos t ht).ne') hx0
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) r,
      HasDerivAt (fun s : ℝ => -h (s⁻¹ • x)) (t⁻¹ * fderiv ℝ h (t⁻¹ • x) (t⁻¹ • x)) t := by
    intro t ht
    have htp : 0 < t := ht_pos t ht
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htp.ne'
    have hsmul : HasDerivAt (fun s : ℝ => s⁻¹ • x) ((-(t ^ 2)⁻¹) • x) t := hinv.smul_const x
    have hf : HasFDerivAt h (fderiv ℝ h (t⁻¹ • x)) (t⁻¹ • x) :=
      (hdiff _ (hray t ht) (htx_ne t ht)).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => -h (s⁻¹ • x))
        (-(fderiv ℝ h (t⁻¹ • x) ((-(t ^ 2)⁻¹) • x))) t :=
      (hf.comp_hasDerivAt t hsmul).neg
    convert hcomp using 1
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp [htp.ne']
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹ * fderiv ℝ h (t⁻¹ • x) (t⁻¹ • x)) (Set.uIcc 1 r) := by
    have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 1 r) :=
      continuousOn_inv₀.mono fun t ht => (ht_pos t ht).ne'
    have hpt_c : ContinuousOn (fun t : ℝ => t⁻¹ • x) (Set.uIcc 1 r) :=
      hinv_c.smul continuousOn_const
    have hmaps : Set.MapsTo (fun t : ℝ => t⁻¹ • x) (Set.uIcc 1 r) (U \ {(0 : R2)}) :=
      fun t ht => ⟨hray t ht, fun hmem => htx_ne t ht (Set.mem_singleton_iff.mp hmem)⟩
    have hfd_c : ContinuousOn (fun t : ℝ => fderiv ℝ h (t⁻¹ • x)) (Set.uIcc 1 r) :=
      hfderiv_cont.comp hpt_c hmaps
    exact hinv_c.mul (hfd_c.clm_apply hpt_c)
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ * fderiv ℝ h (t⁻¹ • x) (t⁻¹ • x)) volume 1 r :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  refine ⟨hint, ?_⟩
  rw [hftc, inv_one, one_smul]
  ring

/-- **Almost-every-ray avoidance of an arbitrary singular point `p₀` from any shifted origin `x₀`:**
For any $x_0, p_0 \in \mathbb{R}^2$, the set of shifted points $y \in \mathbb{R}^2$ whose open ray
$\{x_0 + t^{-1} y : t > 0\}$ hits $p_0$ lies inside the 1D subspace $\mathrm{span}_{\mathbb{R}}\{p_0 - x_0\}$
(or $\{0\}$ when $p_0 = x_0$), which has 2D Lebesgue measure zero!
Consequently, for any $h \in C^0(U) \cap C^1(U \setminus \{p_0\})$ (including shifted cones
$h(\mathbf{x}) = |\mathbf{x}|$ with $p_0 = 0$ and ANY origin $x_0 \ne 0$!), the 1D ray FTC
for $h_0(y) := h(y + x_0)$ holds for a.e. $y \in \Omega_0 := (\cdot - x_0) '' \Omega$! -/
theorem ray_ftc_of_contDiffOffPoint {Ω U : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) (x₀ p₀ : R2) {h : R2 → ℝ}
    (hdiff : ∀ z ∈ U, z ≠ p₀ → DifferentiableAt ℝ h z)
    (hfderiv_cont : ContinuousOn (fderiv ℝ h) (U \ {p₀})) :
    let Ω₀ : Set R2 := (fun x : R2 => x - x₀) '' Ω
    let h₀ : R2 → ℝ := fun y => h (y + x₀)
    ∃ δ₀ > 0, ∀ r : ℝ, |r - 1| < δ₀ →
      ∀ᵐ y ∂volume.restrict Ω₀,
        IntervalIntegrable (fun t : ℝ => t⁻¹ * fderiv ℝ h (t⁻¹ • y + x₀) (t⁻¹ • y)) volume 1 r ∧
        h₀ y - h₀ (r⁻¹ • y) = ∫ t in (1 : ℝ)..r, t⁻¹ * fderiv ℝ h (t⁻¹ • y + x₀) (t⁻¹ • y) := by
  intro Ω₀ h₀
  let U₀ : Set R2 := (fun x : R2 => x - x₀) '' U
  have hΩ₀_open : IsOpen Ω₀ := (Homeomorph.subRight x₀).isOpenMap Ω ho
  have hU₀_open : IsOpen U₀ := (Homeomorph.subRight x₀).isOpenMap U hU
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : R2)
    rw [Metric.isBounded_iff_subset_closedBall (0 : R2)]
    refine ⟨R + ‖x₀‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    simpa [Metric.mem_closedBall, dist_zero_right] using (norm_sub_le x x₀).trans (by linarith)
  have hsub₀ : closure Ω₀ ⊆ U₀ := by
    have hcl : closure Ω₀ = (fun x : R2 => x - x₀) '' closure Ω :=
      (Homeomorph.subRight x₀).image_closure Ω |>.symm
    rw [hcl]; exact Set.image_mono hsub
  obtain ⟨δ₁, hδ₁_pos, hδ₁_half, hδ₁_sub⟩ := exists_dilation_nhds_subset hΩ₀_bdd hU₀_open hsub₀
  -- Show the line L := Submodule.span ℝ {p₀ - x₀} is a proper submodule of R2, hence volume L = 0!
  let L : Submodule ℝ R2 := Submodule.span ℝ ({p₀ - x₀} : Set R2)
  have hL_proper : L ≠ ⊤ := by
    intro htop
    set d : R2 := p₀ - x₀
    let w : R2 := if d = 0 then WithLp.toLp 2 ![(1 : ℝ), 0] else WithLp.toLp 2 ![-(d 1), d 0]
    have hw_ne : w ≠ 0 := by
      by_cases hd : d = 0
      · simp only [w, ite_eq_left hd]
        intro h0
        have := congrArg (fun v : R2 => v 0) h0
        simp at this
      · simp only [w, ite_eq_right hd]
        intro h0
        apply hd
        ext i; fin_cases i
        · have := congrArg (fun v : R2 => v 1) h0; simpa using this
        · have := congrArg (fun v : R2 => v 0) h0; simpa using this
    have hw_orth : inner ℝ w d = 0 := by
      by_cases hd : d = 0
      · rw [hd, inner_zero_right]
      · simp only [w, ite_eq_right hd, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_two]
        simp; ring
    have hw_mem : w ∈ L := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem
    have hnorm0 : ‖w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => arg 3; rw [← hc]
      rw [inner_smul_right]
      change c * inner ℝ w d = 0
      rw [hw_orth, mul_zero]
    exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hL_null : volume (L : Set R2) = 0 := Measure.addHaar_submodule volume L hL_proper
  have havoid : ∀ᵐ y ∂volume, y ∉ (L : Set R2) := by
    rw [ae_iff]; simpa using hL_null
  refine ⟨δ₁, hδ₁_pos, fun r hr => ?_⟩
  have hr_pos : 0 < r := by
    have h1 : |r - 1| < 1 / 2 := lt_trans hr hδ₁_half
    linarith [(abs_lt.mp h1).1]
  have ht_pos : ∀ t ∈ Set.uIcc (1 : ℝ) r, 0 < t := fun t ht => by
    rcases le_total 1 r with h1r | hr1
    · rw [Set.uIcc_of_le h1r] at ht; linarith [ht.1]
    · rw [Set.uIcc_of_ge hr1] at ht; linarith [ht.1]
  filter_upwards [ae_restrict_mem hΩ₀_open.measurableSet, ae_restrict_of_ae havoid] with y hyΩ hyL
  have hray_U : ∀ t ∈ Set.uIcc (1 : ℝ) r, t⁻¹ • y + x₀ ∈ U := by
    intro t ht
    have ht_dist : |t - 1| < δ₁ := by
      have hle : |t - 1| ≤ |r - 1| := by
        rcases le_total 1 r with h1r | hr1
        · rw [Set.uIcc_of_le h1r] at ht
          rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]
        · rw [Set.uIcc_of_ge hr1] at ht
          rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]
      exact lt_of_le_of_lt hle hr
    obtain ⟨z, hzU, hz_eq⟩ := hδ₁_sub t ht_dist y hyΩ
    have : t⁻¹ • y + x₀ = z := by rw [← hz_eq, sub_add_cancel]
    rwa [this]
  have hray_ne : ∀ t ∈ Set.uIcc (1 : ℝ) r, t⁻¹ • y + x₀ ≠ p₀ := by
    intro t ht heq
    have htp : 0 < t := ht_pos t ht
    have hy_eq : y = t • (p₀ - x₀) := by
      have h1 : t⁻¹ • y = p₀ - x₀ := eq_sub_of_add_eq heq
      calc y = t • (t⁻¹ • y) := (smul_inv_smul₀ htp.ne' y).symm
        _ = t • (p₀ - x₀) := by rw [h1]
    exact hyL (hy_eq ▸ Submodule.smul_mem L t (Submodule.subset_span rfl))
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) r,
      HasDerivAt (fun s : ℝ => -h (s⁻¹ • y + x₀)) (t⁻¹ * fderiv ℝ h (t⁻¹ • y + x₀) (t⁻¹ • y)) t := by
    intro t ht
    have htp : 0 < t := ht_pos t ht
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htp.ne'
    have hsmul : HasDerivAt (fun s : ℝ => s⁻¹ • y + x₀) ((-(t ^ 2)⁻¹) • y) t :=
      (hinv.smul_const y).add_const x₀
    have hf : HasFDerivAt h (fderiv ℝ h (t⁻¹ • y + x₀)) (t⁻¹ • y + x₀) :=
      (hdiff _ (hray_U t ht) (hray_ne t ht)).hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => -h (s⁻¹ • y + x₀))
        (-(fderiv ℝ h (t⁻¹ • y + x₀) ((-(t ^ 2)⁻¹) • y))) t :=
      (hf.comp_hasDerivAt t hsmul).neg
    convert hcomp using 1
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp [htp.ne']
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹ * fderiv ℝ h (t⁻¹ • y + x₀) (t⁻¹ • y)) (Set.uIcc 1 r) := by
    have hinv_c : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 1 r) :=
      continuousOn_inv₀.mono fun t ht => (ht_pos t ht).ne'
    have hpt_c : ContinuousOn (fun t : ℝ => t⁻¹ • y) (Set.uIcc 1 r) :=
      hinv_c.smul continuousOn_const
    have hshift_c : ContinuousOn (fun t : ℝ => t⁻¹ • y + x₀) (Set.uIcc 1 r) :=
      hpt_c.add continuousOn_const
    have hmaps : Set.MapsTo (fun t : ℝ => t⁻¹ • y + x₀) (Set.uIcc 1 r) (U \ {p₀}) :=
      fun t ht => ⟨hray_U t ht, fun hmem => hray_ne t ht (Set.mem_singleton_iff.mp hmem)⟩
    have hfd_c : ContinuousOn (fun t : ℝ => fderiv ℝ h (t⁻¹ • y + x₀)) (Set.uIcc 1 r) :=
      hfderiv_cont.comp hshift_c hmaps
    exact hinv_c.mul (hfd_c.clm_apply hpt_c)
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ * fderiv ℝ h (t⁻¹ • y + x₀) (t⁻¹ • y)) volume 1 r :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  refine ⟨hint, ?_⟩
  dsimp only [h₀]
  rw [hftc, inv_one, one_smul]
  ring

/-- Ray integral formula. The distributional derivative implies this
formula by `shifted_ray_identity` in `Proofs/DistributionalRadial.lean`. -/
def RayACProperty (Ω : Set R2) (x₀ : R2) (h r_h : R2 → ℝ) : Prop :=
  let Ω₀ : Set R2 := (fun x : R2 => x - x₀) '' Ω
  ∃ δ₀ > 0, ∀ r : ℝ, |r - 1| < δ₀ →
    ∀ᵐ y ∂volume.restrict Ω₀,
      IntervalIntegrable (fun t : ℝ => t⁻¹ * r_h (t⁻¹ • y + x₀)) volume 1 r ∧
      h (y + x₀) - h (r⁻¹ • y + x₀) = ∫ t in (1 : ℝ)..r, t⁻¹ * r_h (t⁻¹ • y + x₀)

/-- **Explicit $C^1$ Trace-Extension Curve in `HdotHalf` (discharges P6, P7, P8 and singular $\alpha \le 1$!):**
Given bounded open $\Omega \subset \mathbb{R}^2$, open $U \supset \overline{\Omega}$,
`ExtensionInput U`, $h \in H^{1/2}(U)$, and radial derivative $r_h \in H^{1/2}(U)$ satisfying the
1D ray FTC on $\Omega$ near $r = 1$, constructs the explicit Bochner-integral curve
$w(r) = w_1 + \int_1^r t^{-1} \mathrm{dilateH}(t^{-1}, g)\,dt \in \dot{H}^{1/2}$ with:
1. `hw_tr`: $w(r)|_\Omega = d - h(r^{-1}\cdot)$ a.e. for $r$ near $1$,
2. `hw_deriv`: `HasDerivAt w (w' r) r` for $r$ near $1$,
3. `hw'_cont`: `ContinuousAt w' 1`,
4. `hw'_tr`: $w'(1)|_\Omega = r_h$ a.e. on $\Omega$ (NO $h \in C^1(\mathbb{R}^2)$ needed!). -/
theorem exists_C1_trace_curve {E d : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω U : Set R2} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U) (X : ExtensionInput U)
    {h r_h : R2 → ℝ}
    (hh_L2 : MemLp h 2 (volume.restrict U)) (hh_gag : gagliardoEnergyENN U h < ⊤)
    (hrh_meas : Measurable r_h)
    (hrh_L2 : MemLp r_h 2 (volume.restrict U)) (hrh_gag : gagliardoEnergyENN U r_h < ⊤)
    (hU_fin : volume U < ⊤)
    (hray_ftc : ∃ δ₀ > 0, ∀ r : ℝ, |r - 1| < δ₀ →
      ∀ᵐ x ∂volume.restrict Ω,
        IntervalIntegrable (fun t : ℝ => t⁻¹ * r_h (t⁻¹ • x)) volume 1 r ∧
        h x - h (r⁻¹ • x) = ∫ t in (1 : ℝ)..r, t⁻¹ * r_h (t⁻¹ • x)) :
    ∃ w w' : ℝ → HdotHalf,
      (∀ᶠ r in 𝓝 (1 : ℝ),
        (HdotHalf.toLp4 (w r) : R2 → ℝ) =ᵐ[volume.restrict Ω] fun x => d - h (r⁻¹ • x)) ∧
      (∀ᶠ r in 𝓝 (1 : ℝ), HasDerivAt w (w' r) r) ∧
      ContinuousAt w' 1 ∧
      HdotHalf.reprFunc (w' 1) =ᵐ[volume.restrict Ω] r_h := by
  have : CompleteSpace HdotHalf := HdotHalf.completeSpace_HdotHalf D
  have hfin_U : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin⟩
  have hfin_Ω : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  -- Step 1: Extend d - h and r_h from U to global FiniteFields, then lift to w₁, g ∈ HdotHalf!
  have hdh_L2 : MemLp (fun x => d - h x) 2 (volume.restrict U) :=
    (memLp_const d).sub hh_L2
  have hdh_gag : gagliardoEnergyENN U (fun x => d - h x) < ⊤ := by
    have heq : gagliardoEnergyENN U (fun x => d - h x) = gagliardoEnergyENN U h := by
      unfold gagliardoEnergyENN
      refine setLIntegral_congr_fun hU.measurableSet (fun x _ => ?_)
      refine setLIntegral_congr_fun hU.measurableSet (fun y _ => ?_)
      congr 2; ring
    rwa [heq]
  obtain ⟨v₁, hv₁_fin, hv₁_tr⟩ := X (fun x => d - h x) hdh_L2 hdh_gag
  obtain ⟨vg, hvg_fin, hvg_tr⟩ := X r_h hrh_L2 hrh_gag
  obtain ⟨w₁, hw₁⟩ := HdotHalf.exists_HdotHalf_of_func hv₁_fin.1 hv₁_fin.2.1 hv₁_fin.2.2
  obtain ⟨g, hg⟩ := HdotHalf.exists_HdotHalf_of_func hvg_fin.1 hvg_fin.2.1 hvg_fin.2.2
  have hg_repr_U : HdotHalf.reprFunc g =ᵐ[volume.restrict U] r_h :=
    EventuallyEq.trans (ae_restrict_of_ae (EventuallyEq.trans (HdotHalf.reprFunc_ae_eq g) hg)) hvg_tr
  have hw₁_U : (HdotHalf.toLp4 w₁ : R2 → ℝ) =ᵐ[volume.restrict U] fun x => d - h x :=
    EventuallyEq.trans (ae_restrict_of_ae hw₁) hv₁_tr
  -- Step 2: Define w'(t) = t⁻¹ • dilateHInv g t and w(r) = w₁ + ∫ t in 1..r, w'(t)
  let w' : ℝ → HdotHalf := fun t => t⁻¹ • dilateHInv g t
  let w : ℝ → HdotHalf := fun r => w₁ + ∫ t in (1 : ℝ)..r, w' t
  have hw'_contOn : ContinuousOn w' (Set.Ioi (0 : ℝ)) :=
    (continuousOn_inv₀.mono fun _ ht => (show (0 : ℝ) < _ from ht).ne').smul
      (continuousOn_dilateHInv g)
  have hw_deriv : ∀ᶠ r in 𝓝 (1 : ℝ), HasDerivAt w (w' r) r := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    have hint : IntervalIntegrable w' volume 1 r := by
      refine (hw'_contOn.mono ?_).intervalIntegrable
      intro t ht
      rcases le_total 1 r with h1r | hr1
      · rw [Set.uIcc_of_le h1r] at ht; exact lt_of_lt_of_le zero_lt_one ht.1
      · rw [Set.uIcc_of_ge hr1] at ht; exact lt_of_lt_of_le hr ht.1
    have hcont_r : ContinuousAt w' r := hw'_contOn.continuousAt (Ioi_mem_nhds hr)
    have hsm : StronglyMeasurableAtFilter w' (𝓝 r) volume :=
      hw'_contOn.stronglyMeasurableAtFilter isOpen_Ioi r hr
    have hd := intervalIntegral.integral_hasDerivAt_right hint hsm hcont_r
    simpa [w] using hd.const_add w₁
  have hw'_cont : ContinuousAt w' 1 := hw'_contOn.continuousAt (Ioi_mem_nhds zero_lt_one)
  have hw'1_tr : HdotHalf.reprFunc (w' 1) =ᵐ[volume.restrict Ω] r_h := by
    have heq1 : w' 1 = g := by simp [w', dilateHInv_one]
    rw [heq1]
    exact ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hsub) hg_repr_U
  -- Step 3: Trace identification w(r)|_Ω = d - h(r⁻¹ • ·) a.e. for r near 1 via Fubini + L² duality!
  obtain ⟨δ₁, hδ₁_pos, hδ₁_half, hδ₁_sub⟩ := exists_dilation_nhds_subset hbdd hU hsub
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ftc⟩ := hray_ftc
  set δ : ℝ := min δ₁ δ₀
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₀_pos
  have hw_tr : ∀ᶠ r in 𝓝 (1 : ℝ),
      (HdotHalf.toLp4 (w r) : R2 → ℝ) =ᵐ[volume.restrict Ω] fun x => d - h (r⁻¹ • x) := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ_pos] with r hr_ball
    have hr_dist : |r - 1| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr_ball
    have hr_dist1 : |r - 1| < δ₁ := lt_of_lt_of_le hr_dist (min_le_left _ _)
    have hr_dist0 : |r - 1| < δ₀ := lt_of_lt_of_le hr_dist (min_le_right _ _)
    have hr_pos : 0 < r := by
      have h1 : |r - 1| < 1 / 2 := lt_trans hr_dist1 hδ₁_half
      linarith [(abs_lt.mp h1).1]
    have ht_close : ∀ t ∈ Set.uIcc (1 : ℝ) r, |t - 1| < δ₁ ∧ 0 < t := fun t ht => by
      have hle : |t - 1| ≤ |r - 1| := by
        rcases le_total 1 r with h1r | hr1
        · rw [Set.uIcc_of_le h1r] at ht
          rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]
        · rw [Set.uIcc_of_ge hr1] at ht
          rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]
      have hlt1 : |t - 1| < δ₁ := lt_of_le_of_lt hle hr_dist1
      have hlt_half : |t - 1| < 1 / 2 := lt_trans hlt1 hδ₁_half
      exact ⟨hlt1, by linarith [(abs_lt.mp hlt_half).1]⟩
    -- Target in L²(Ω) is simply R_op (dilateHInv w₁ r)!
    let R_op := HdotHalf.restrictLp2CLM D hf
    let target : Lp ℝ 2 (volume.restrict Ω) := R_op (dilateHInv w₁ r)
    have htarget_ae : (target : R2 → ℝ) =ᵐ[volume.restrict Ω] fun x => d - h (r⁻¹ • x) := by
      have h1 := HdotHalf.restrictLp2CLM_coeFn D hf (dilateHInv w₁ r)
      have h2 : (HdotHalf.toLp4 (dilateHInv w₁ r) : R2 → ℝ) =ᵐ[volume]
          fun x => HdotHalf.reprFunc w₁ (r⁻¹ • x) := by
        rw [dilateHInv_of_pos w₁ hr_pos]
        exact toLp4_dilateH (inv_pos.mpr hr_pos) w₁
      have hw₁_repr_U : HdotHalf.reprFunc w₁ =ᵐ[volume.restrict U] fun y => d - h y :=
        EventuallyEq.trans (ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq w₁)) hw₁_U
      have hpull : (fun x : R2 => HdotHalf.reprFunc w₁ (r⁻¹ • x)) =ᵐ[volume.restrict Ω]
          fun x => d - h (r⁻¹ • x) := by
        apply (ae_restrict_iff' hΩ.measurableSet).mpr
        filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr hr_pos).ne').ae
          ((ae_restrict_iff' hU.measurableSet).mp hw₁_repr_U)] with x hx hxΩ
        exact hx (hδ₁_sub r hr_dist1 x hxΩ)
      exact EventuallyEq.trans h1 (EventuallyEq.trans (ae_restrict_of_ae h2) hpull)
    -- Show R_op (w r) = target by inner product duality against ψ := R_op (w r) - target!
    have hR_eq : R_op (w r) = target := by
      suffices hinner : ∀ ψ : Lp ℝ 2 (volume.restrict Ω),
          inner ℝ (R_op (w r) - R_op w₁) ψ = inner ℝ (target - R_op w₁) ψ by
        have h0 := hinner (R_op (w r) - target)
        have hdiff : inner ℝ (R_op (w r) - target) (R_op (w r) - target) = 0 := by
          have : R_op (w r) - target = (R_op (w r) - R_op w₁) - (target - R_op w₁) := by abel
          conv_lhs => arg 2; rw [this]
          rw [inner_sub_left, h0, sub_self]
        rw [real_inner_self_eq_norm_sq] at hdiff
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
      intro ψ
      have hint_w' : IntervalIntegrable w' volume 1 r := by
        refine (hw'_contOn.mono ?_).intervalIntegrable
        intro t ht; exact (ht_close t ht).2
      let L_ψ : HdotHalf →L[ℝ] ℝ := (innerSL ℝ ψ).comp R_op
      have hLHS : inner ℝ (R_op (w r) - R_op w₁) ψ =
          ∫ t in (1 : ℝ)..r, inner ℝ (R_op (w' t)) ψ := by
        have hsub_w : R_op (w r) - R_op w₁ = R_op (∫ t in (1 : ℝ)..r, w' t) := by
          dsimp only [w]; rw [map_add, add_sub_cancel_left]
        rw [hsub_w, real_inner_comm ψ (R_op (∫ t in (1 : ℝ)..r, w' t))]
        simp_rw [real_inner_comm ψ (R_op (w' _))]
        exact (L_ψ.intervalIntegral_comp_comm hint_w').symm
      -- Express inner (R_op (w' t)) ψ as ∫ x in Ω, (t⁻¹ * reprFunc g (t⁻¹ • x)) * ψ x
      let F : ℝ → R2 → ℝ := fun t x => (t⁻¹ * HdotHalf.reprFunc g (t⁻¹ • x)) * ψ x
      have hF_inner : ∀ t ∈ Set.uIcc (1 : ℝ) r,
          inner ℝ (R_op (w' t)) ψ = ∫ x in Ω, F t x := by
        intro t ht
        have htp : 0 < t := (ht_close t ht).2
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        have h1 := HdotHalf.restrictLp2CLM_coeFn D hf (w' t)
        have h2 : (HdotHalf.toLp4 (w' t) : R2 → ℝ) =ᵐ[volume]
            fun x => t⁻¹ * HdotHalf.reprFunc g (t⁻¹ • x) := by
          dsimp only [w']
          rw [HdotHalf.toLp4_smul, dilateHInv_of_pos g htp]
          filter_upwards [Lp.coeFn_smul t⁻¹ (HdotHalf.toLp4 (dilateH (inv_pos.mpr htp) g)),
            toLp4_dilateH (inv_pos.mpr htp) g] with x hsm hdl
          rw [hsm, Pi.smul_apply, smul_eq_mul, hdl]
        filter_upwards [h1, ae_restrict_of_ae h2] with x hx1 hx2
        rw [RCLike.inner_apply, conj_trivial, hx1, hx2]
        dsimp only [F]; ring
      -- Joint integrability of F on Ioc (min 1 r) (max 1 r) × Ω for Fubini
      set a := min (1 : ℝ) r
      set b := max (1 : ℝ) r
      have hF_meas : AEStronglyMeasurable (Function.uncurry F)
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict Ω)) := by
        have hm1 : Measurable (fun p : ℝ × R2 => p.1⁻¹ * HdotHalf.reprFunc g (p.1⁻¹ • p.2)) :=
          (measurable_fst.inv).mul
            ((HdotHalf.reprFunc_measurable g).comp (measurable_fst.inv.smul measurable_snd))
        have hm2 : AEStronglyMeasurable (fun p : ℝ × R2 => (ψ : R2 → ℝ) p.2)
            ((volume.restrict (Set.Ioc a b)).prod (volume.restrict Ω)) :=
          (Lp.aestronglyMeasurable ψ).comp_snd
        exact hm1.aestronglyMeasurable.mul hm2
      -- Bound ‖R_op (w' t)‖ on compact uIcc 1 r
      have hnorm_cont : ContinuousOn (fun t : ℝ => ‖R_op (w' t)‖) (Set.Icc a b) := by
        have hsub_pos : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht =>
          (ht_close t (by simpa [a, b, Set.uIcc] using ht)).2
        exact (R_op.continuous.comp_continuousOn (hw'_contOn.mono hsub_pos)).norm
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hnorm_cont
      set M : ℝ := max M₀ 0
      have hM_nn : 0 ≤ M := le_max_right M₀ 0
      have hF_int : Integrable (Function.uncurry F)
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict Ω)) := by
        rw [integrable_prod_iff hF_meas]
        have hslice : ∀ t ∈ Set.Ioc a b,
            Integrable (F t) (volume.restrict Ω) ∧
            (∫ x in Ω, ‖F t x‖) ≤ M * ‖ψ‖ := by
          intro t ht
          have ht_u : t ∈ Set.uIcc (1 : ℝ) r := by
            have : Set.Ioc a b ⊆ Set.Icc a b := Set.Ioc_subset_Icc_self
            simpa [a, b, Set.uIcc] using this ht
          have htp : 0 < t := (ht_close t ht_u).2
          have hRw_ae : (R_op (w' t) : R2 → ℝ) =ᵐ[volume.restrict Ω]
              fun x => t⁻¹ * HdotHalf.reprFunc g (t⁻¹ • x) := by
            have h1 := HdotHalf.restrictLp2CLM_coeFn D hf (w' t)
            have h2 : (HdotHalf.toLp4 (w' t) : R2 → ℝ) =ᵐ[volume]
                fun x => t⁻¹ * HdotHalf.reprFunc g (t⁻¹ • x) := by
              dsimp only [w']
              rw [HdotHalf.toLp4_smul, dilateHInv_of_pos g htp]
              filter_upwards [Lp.coeFn_smul t⁻¹ (HdotHalf.toLp4 (dilateH (inv_pos.mpr htp) g)),
                toLp4_dilateH (inv_pos.mpr htp) g] with x hsm hdl
              rw [hsm, Pi.smul_apply, smul_eq_mul, hdl]
            exact h1.trans (ae_restrict_of_ae h2)
          have hmem1 : MemLp (fun x => t⁻¹ * HdotHalf.reprFunc g (t⁻¹ • x)) 2 (volume.restrict Ω) :=
            (Lp.memLp (R_op (w' t))).ae_eq hRw_ae
          have hint_t : Integrable (F t) (volume.restrict Ω) :=
            hmem1.integrable_mul (Lp.memLp ψ)
          refine ⟨hint_t, ?_⟩
          have hnorm_eq : ∫ x in Ω, ‖F t x‖ = ∫ x in Ω, |(R_op (w' t) : R2 → ℝ) x| * |(ψ : R2 → ℝ) x| := by
            refine integral_congr_ae ?_
            filter_upwards [hRw_ae] with x hx
            dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, hx]
          rw [hnorm_eq]
          have hcs : (∫ x in Ω, |(R_op (w' t) : R2 → ℝ) x| * |(ψ : R2 → ℝ) x|) ≤
              ‖R_op (w' t)‖ * ‖ψ‖ := by
            have h1 := abs_real_inner_le_norm (Lp.memLp (R_op (w' t))).abs.toLp (Lp.memLp ψ).abs.toLp
            have hlhs : inner ℝ ((Lp.memLp (R_op (w' t))).abs.toLp) ((Lp.memLp ψ).abs.toLp) =
                ∫ x in Ω, |(R_op (w' t) : R2 → ℝ) x| * |(ψ : R2 → ℝ) x| := by
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [(Lp.memLp (R_op (w' t))).abs.coeFn_toLp,
                (Lp.memLp ψ).abs.coeFn_toLp] with x h1' h2'
              rw [RCLike.inner_apply, conj_trivial, h1', h2']
              simp only [Pi.abs_apply]; ring
            have hn1 : ‖(Lp.memLp (R_op (w' t))).abs.toLp‖ = ‖R_op (w' t)‖ := by
              rw [Lp.norm_toLp, Lp.norm_def]
              congr 1
              rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.memLp (R_op (w' t))).abs.aestronglyMeasurable,
                eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _),
                eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
              congr 1; refine lintegral_congr fun x => ?_
              simp [Pi.abs_apply, Real.eNorm_eq_ofReal_abs]
            have hn2 : ‖(Lp.memLp ψ).abs.toLp‖ = ‖ψ‖ := by
              rw [Lp.norm_toLp, Lp.norm_def]
              congr 1
              rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.memLp ψ).abs.aestronglyMeasurable,
                eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _),
                eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
              congr 1; refine lintegral_congr fun x => ?_
              simp [Pi.abs_apply, Real.eNorm_eq_ofReal_abs]
            rw [hlhs, abs_of_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
              hn1, hn2] at h1
            exact h1
          have hMb : ‖R_op (w' t)‖ ≤ M := by
            have := hM₀ t (Set.Ioc_subset_Icc_self ht)
            rw [Real.norm_of_nonneg (norm_nonneg _)] at this
            exact this.trans (le_max_left M₀ 0)
          exact hcs.trans (mul_le_mul_of_nonneg_right hMb (norm_nonneg _))
        refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hslice t ht).1, ?_⟩
        have hfin_Ioc : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        refine (integrable_const (M * ‖ψ‖)).mono' ?_ ?_
        · exact hF_meas.norm.integral_prod_right'
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact (hslice t ht).2
      -- Swap integrals via Fubini on Ioc a b × Ω!
      have hswap : (∫ t in (1 : ℝ)..r, ∫ x in Ω, F t x) =
          ∫ x in Ω, ∫ t in (1 : ℝ)..r, F t x := by
        rcases le_total 1 r with h1r | hr1
        · have ha1 : a = 1 := min_eq_left h1r
          have hbr : b = r := max_eq_right h1r
          rw [intervalIntegral.integral_of_le h1r]
          simp_rw [intervalIntegral.integral_of_le h1r]
          rw [← ha1, ← hbr]
          exact integral_integral_swap hF_int
        · have har : a = r := min_eq_right hr1
          have hb1 : b = 1 := max_eq_left hr1
          rw [intervalIntegral.integral_of_ge hr1]
          simp_rw [intervalIntegral.integral_of_ge hr1]
          rw [← har, ← hb1, integral_neg, integral_integral_swap hF_int]
      -- Identify reprFunc g (t⁻¹ • x) = r_h (t⁻¹ • x) for a.e. (t, x) ∈ Ioc a b × Ω!
      have hg_eq_rh_ae : ∀ᵐ x ∂volume.restrict Ω,
          ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
            HdotHalf.reprFunc g (t⁻¹ • x) = r_h (t⁻¹ • x) := by
        have hprod0 : ∀ᵐ p ∂((volume.restrict (Set.Ioc a b)).prod (volume.restrict Ω)),
            HdotHalf.reprFunc g (p.1⁻¹ • p.2) = r_h (p.1⁻¹ • p.2) := by
          rw [Measure.ae_prod_iff_ae_ae]
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            have ht_u : t ∈ Set.uIcc (1 : ℝ) r := by
              simpa [a, b, Set.uIcc] using Set.Ioc_subset_Icc_self ht
            obtain ⟨ht_d1, ht_pos⟩ := ht_close t ht_u
            apply (ae_restrict_iff' hΩ.measurableSet).mpr
            filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr ht_pos).ne').ae
              ((ae_restrict_iff' hU.measurableSet).mp hg_repr_U)] with x hx hxΩ
            exact hx (hδ₁_sub t ht_d1 x hxΩ)
          · exact measurableSet_eq_fun
              ((HdotHalf.reprFunc_measurable g).comp (measurable_fst.inv.smul measurable_snd))
              (hrh_meas.comp (measurable_fst.inv.smul measurable_snd))
        have hswap_ae := (Measure.measurePreserving_swap
          (μ := volume.restrict Ω) (ν := volume.restrict (Set.Ioc a b))).quasiMeasurePreserving.ae hprod0
        exact Measure.ae_ae_of_ae_prod hswap_ae
      -- Combine hLHS, hF_inner, hswap, hg_eq_rh_ae, and hray_ftc!
      rw [hLHS, intervalIntegral.integral_congr hF_inner, hswap, L2.inner_def]
      refine integral_congr_ae ?_
      have hw₁_Ω : (R_op w₁ : R2 → ℝ) =ᵐ[volume.restrict Ω] fun x => d - h x :=
        (HdotHalf.restrictLp2CLM_coeFn D hf w₁).trans
          (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hsub) hw₁_U)
      filter_upwards [hg_eq_rh_ae, hδ₀_ftc r hr_dist0,
        Lp.coeFn_sub target (R_op w₁), htarget_ae, hw₁_Ω] with x hgx hftc hsub_x ht_x hw₁_x
      have hint_eq : (∫ t in (1 : ℝ)..r, F t x) =
          (∫ t in (1 : ℝ)..r, t⁻¹ * r_h (t⁻¹ • x)) * (ψ : R2 → ℝ) x := by
        dsimp only [F]
        rw [intervalIntegral.integral_mul_const]
        congr 1
        refine intervalIntegral.integral_congr_ae ?_
        have hsym : ∀ᵐ t ∂volume.restrict (Set.uIoc 1 r),
            HdotHalf.reprFunc g (t⁻¹ • x) = r_h (t⁻¹ • x) := by
          simpa [a, b, Set.uIoc] using hgx
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsym] with t ht hmem
        rw [ht hmem]
      rw [hint_eq, ← hftc.2, RCLike.inner_apply, conj_trivial, hsub_x, Pi.sub_apply, ht_x, hw₁_x]
      ring
    -- Deduce toLp4 (w r) =ᵐ fun x => d - h(r⁻¹ • x) on Ω from R_op (w r) = target!
    have h1 := HdotHalf.restrictLp2CLM_coeFn D hf (w r)
    rw [hR_eq] at h1
    exact h1.symm.trans htarget_ae
  exact ⟨w, w', hw_tr, hw_deriv, hw'_cont, hw'1_tr⟩

end AdhesionContactLaw
