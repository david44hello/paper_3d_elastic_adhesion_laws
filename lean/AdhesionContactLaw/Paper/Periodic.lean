-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.TorusSobolev

@[expose] public section

open MeasureTheory Set Filter Topology Real UnitAddTorus

namespace AdhesionContactLaw

attribute [local instance] instMeasureSpaceUnitAddCircle

/-!
# Theorem 1(d): Complete Real Periodic-Cell Virial Law on $\mathbb{T}_L^2 = [0, L]^2$

Proves Theorem 1(d) directly in pure Mathlib (zero cited inputs, zero custom axioms) on the
**real-valued** periodic fractional Sobolev space $H^{1/2}(\mathbb{T}_1^2; \mathbb{R})$ with
an **extended-real repulsive wall** ($\phi(g) = +\infty$ for $g \le g_{\mathrm{wall}}$,
$g_{\mathrm{wall}} \in [-\infty, \infty)$):
1. **Real $H^{1/2}$ space & mean control:** `IsRealTorus`, `InHhalfTorus`, `torusMean`,
   exact identity `mFourierCoeff u 0 = torusMean u`, full $H^{1/2}$ bound
   `torusHhalfNormSq u ≤ (torusMean u)^2 + (1 + (2π)⁻¹) * (4 / E*) * U_el_1[u]`,
   and Poincaré variance bound `∫ (u - ū)^2 ≤ (4 / (2π E*)) * U_el_1[u]`.
2. **Extended-real coercive wall (`phiShift`):** handles both finite $g_{\mathrm{wall}} \in \mathbb{R}$
   and $g_{\mathrm{wall}} = -\infty$ (`⊥ : EReal`), proves `LowerSemicontinuous (phiShift ...)` on all
   of $\mathbb{R}$, and automatically enforces $u + \tilde{h} - d > g_{\mathrm{wall}}$ a.e.
3. **Concavity & Regularity:** for any nonempty admissible class, $\Pi^*(L)/L^2 = g(1/L)$ is
   concave in $1/L$, has finite one-sided derivatives everywhere on $(0, \infty)$, and is
   differentiable off a countable set (see also `Paper.thm_1d_periodic_torus` in `Statements.lean`
   for the general virial sandwich $L D^+\Pi^*(L) \le U_{\mathrm{el},L}[u_L] - 2 U_{\mathrm{adh},L}[u_L] \le L D^-\Pi^*(L)$).
4. **Case (i) Prescribed mean $\bar{u}$ ($\bar{u} + \int \tilde{h} - d > g_{\mathrm{wall}}$):**
   explicitly constructs the constant-gap trial field $\tilde{u}_0 = \bar{u} + \int \tilde{h} - \tilde{h}$,
   proves attainment at every $L > 0$, proves that uniqueness among **real** minimizers
   forces differentiability of $\Pi^*(L)$ and the exact periodic virial law, and derives
   $\tilde{h} \in H^{1/2}(\mathbb{T}_1^2)$ automatically from $C^1$ regularity (`inHhalfTorus_of_C1`).
5. **Case (ii) Unconstrained mean ($\Pi^*(L_0) < 0$):**
   excludes mean escape $\bar{u}_n \to \pm\infty$ by Chebyshev + Fatou + coercive wall, proves
   uniform $H^{1/2}$ bounds for all $s$ near $1/L_0$, proves attainment at $L_0$, proves that
   uniqueness among **real** minimizers forces differentiability of $\Pi^*(L_0)$, and (under
   gap clearance and $L^1$ domination) proves the **zero net load** stationarity condition
   $\int_{\mathbb{T}_1^2} \phi'(u^* + \tilde{h} - d) = 0$.
-/

/-- Real-valued $L^2(\mathbb{T}_1^2)$ displacement: imaginary part vanishes a.e. -/
def IsRealTorus (u : TorusL2) : Prop :=
  ∀ᵐ x : Torus2 ∂volume, ((u : Torus2 → ℂ) x).im = 0

/-- Membership in $H^{1/2}(\mathbb{T}_1^2)$: summability of $(1 + |\mathbf{q}_{\mathbf{m}}|)|\hat{u}(\mathbf{m})|^2$. -/
def InHhalfTorus (u : TorusL2) : Prop :=
  Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2)

/-- Mean displacement $\bar{u} = \int_{\mathbb{T}_1^2} \mathrm{Re}\,u$ on the unit 2-torus. -/
noncomputable def torusMean (u : TorusL2) : ℝ :=
  ∫ x : Torus2, ((u : Torus2 → ℂ) x).re

private lemma torus_prob : IsProbabilityMeasure (volume : Measure Torus2) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
  exact Measure.pi.instIsProbabilityMeasure _

local instance : IsProbabilityMeasure (volume : Measure Torus2) := torus_prob

/-- Constant real displacement $c \in L^2(\mathbb{T}_1^2)$. -/
noncomputable def torusConst (c : ℝ) : TorusL2 :=
  (memLp_const (c : ℂ)).toLp (fun _ => (c : ℂ))

theorem memLp_ofReal_torus {f : Torus2 → ℝ} (hf : MemLp f 2 (volume : Measure Torus2)) :
    MemLp (fun x => (f x : ℂ)) 2 (volume : Measure Torus2) :=
  hf.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [Complex.norm_real])

/-- Embed a real-valued $L^2(\mathbb{T}_1^2)$ function into `TorusL2`. -/
noncomputable def realToTorusL2 {f : Torus2 → ℝ} (hf : MemLp f 2 (volume : Measure Torus2)) :
    TorusL2 :=
  (memLp_ofReal_torus hf).toLp (fun x => (f x : ℂ))

theorem torusConst_isReal (c : ℝ) : IsRealTorus (torusConst c) := by
  unfold IsRealTorus torusConst
  filter_upwards [MemLp.coeFn_toLp (memLp_const (p := 2) (μ := (volume : Measure Torus2)) (c : ℂ))] with x hx
  rw [hx]; simp

theorem torusMean_torusConst (c : ℝ) : torusMean (torusConst c) = c := by
  unfold torusMean torusConst
  have h1 : (fun x : Torus2 => (((memLp_const (p := 2) (μ := (volume : Measure Torus2)) (c : ℂ)).toLp
      (fun _ => (c : ℂ)) : Torus2 → ℂ) x).re) =ᵐ[volume] fun _ => c := by
    filter_upwards [MemLp.coeFn_toLp (memLp_const (p := 2) (μ := (volume : Measure Torus2)) (c : ℂ))] with x hx
    rw [hx]; simp
  rw [integral_congr_ae h1, integral_const]
  simp [Measure.real]

theorem realToTorusL2_coeFn {f : Torus2 → ℝ} (hf : MemLp f 2 (volume : Measure Torus2)) :
    (realToTorusL2 hf : Torus2 → ℂ) =ᵐ[volume] fun x => (f x : ℂ) :=
  MemLp.coeFn_toLp (memLp_ofReal_torus hf)

theorem realToTorusL2_isReal {f : Torus2 → ℝ} (hf : MemLp f 2 (volume : Measure Torus2)) :
    IsRealTorus (realToTorusL2 hf) := by
  filter_upwards [realToTorusL2_coeFn hf] with x hx
  rw [hx]; simp

theorem torusMean_realToTorusL2 {f : Torus2 → ℝ} (hf : MemLp f 2 (volume : Measure Torus2)) :
    torusMean (realToTorusL2 hf) = ∫ x : Torus2, f x := by
  unfold torusMean
  apply integral_congr_ae
  filter_upwards [realToTorusL2_coeFn hf] with x hx
  rw [hx]; simp

theorem isRealTorus_add {u v : TorusL2} (hu : IsRealTorus u) (hv : IsRealTorus v) :
    IsRealTorus (u + v) := by
  filter_upwards [Lp.coeFn_add u v, hu, hv] with x hadd h1 h2
  rw [hadd, Pi.add_apply, Complex.add_im]
  simp [h1, h2]

theorem isRealTorus_sub {u v : TorusL2} (hu : IsRealTorus u) (hv : IsRealTorus v) :
    IsRealTorus (u - v) := by
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, Complex.sub_im]
  simp [h1, h2]

theorem torusMean_add (u v : TorusL2) : torusMean (u + v) = torusMean u + torusMean v := by
  unfold torusMean
  have h1 : (fun x : Torus2 => (((u + v : TorusL2) : Torus2 → ℂ) x).re) =ᵐ[volume]
      fun x => ((u : Torus2 → ℂ) x).re + ((v : Torus2 → ℂ) x).re := by
    filter_upwards [Lp.coeFn_add u v] with x hx
    rw [hx, Pi.add_apply, Complex.add_re]
  rw [integral_congr_ae h1, integral_add]
  · exact Complex.reCLM.integrable_comp ((Lp.memLp u).integrable one_le_two)
  · exact Complex.reCLM.integrable_comp ((Lp.memLp v).integrable one_le_two)

theorem torusMean_sub (u v : TorusL2) : torusMean (u - v) = torusMean u - torusMean v := by
  unfold torusMean
  have h1 : (fun x : Torus2 => (((u - v : TorusL2) : Torus2 → ℂ) x).re) =ᵐ[volume]
      fun x => ((u : Torus2 → ℂ) x).re - ((v : Torus2 → ℂ) x).re := by
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx, Pi.sub_apply, Complex.sub_re]
  rw [integral_congr_ae h1, integral_sub]
  · exact Complex.reCLM.integrable_comp ((Lp.memLp u).integrable one_le_two)
  · exact Complex.reCLM.integrable_comp ((Lp.memLp v).integrable one_le_two)

theorem isRealTorus_of_ae_tendsto {u : ℕ → TorusL2} {u_star : TorusL2}
    (hr : ∀ n, IsRealTorus (u n))
    (h_ae : ∀ᵐ x : Torus2 ∂volume, Tendsto (fun n => (u n : Torus2 → ℂ) x) atTop (𝓝 ((u_star : Torus2 → ℂ) x))) :
    IsRealTorus u_star := by
  have hall : ∀ᵐ x : Torus2 ∂volume, ∀ n, ((u n : Torus2 → ℂ) x).im = 0 :=
    ae_all_iff.mpr hr
  filter_upwards [hall, h_ae] with x hx hlim
  have him : Tendsto (fun n => ((u n : Torus2 → ℂ) x).im) atTop (𝓝 (((u_star : Torus2 → ℂ) x).im)) :=
    (Complex.continuous_im.continuousAt.tendsto).comp hlim
  have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (((u_star : Torus2 → ℂ) x).im)) :=
    him.congr fun n => hx n
  exact tendsto_nhds_unique h0 tendsto_const_nhds

theorem torusMean_tendsto_of_L2 {u : ℕ → TorusL2} {u_star : TorusL2}
    (hL2 : Tendsto u atTop (𝓝 u_star)) :
    Tendsto (fun n => torusMean (u n)) atTop (𝓝 (torusMean u_star)) := by
  have hcont : Continuous (fun v : TorusL2 => torusMean v) := by
    have h1 : Continuous (fun v : TorusL2 => inner ℂ (torusConst 1) v) :=
      Continuous.inner continuous_const continuous_id
    have h2 : Continuous (fun v : TorusL2 => (inner ℂ (torusConst 1) v).re) :=
      Complex.continuous_re.comp h1
    refine h2.congr fun v => ?_
    rw [L2.inner_def]
    have heq : (fun x : Torus2 => inner ℂ ((torusConst 1 : Torus2 → ℂ) x) ((v : Torus2 → ℂ) x)) =ᵐ[volume]
        (v : Torus2 → ℂ) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℂ))] with x hx
      change inner ℂ (((memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ)) : Torus2 → ℂ) x) ((v : Torus2 → ℂ) x) = _
      rw [hx]; simp
    rw [integral_congr_ae heq]
    have hint : Integrable (v : Torus2 → ℂ) volume := (Lp.memLp v).integrable one_le_two
    exact (Complex.reCLM.integral_comp_comm hint).symm
  exact (hcont.tendsto u_star).comp hL2

theorem mFourierCoeff_zero_eq_mean {u : TorusL2} (hu : IsRealTorus u) :
    mFourierCoeff (u : Torus2 → ℂ) 0 = (torusMean u : ℂ) := by
  have hdef : mFourierCoeff (u : Torus2 → ℂ) 0 = ∫ x : Torus2, (u : Torus2 → ℂ) x := by
    unfold mFourierCoeff
    simp [mFourier]
  rw [hdef]
  have heq : (u : Torus2 → ℂ) =ᵐ[volume] fun x => (((u : Torus2 → ℂ) x).re : ℂ) := by
    filter_upwards [hu] with x hx
    exact Complex.ext rfl (by simp [hx])
  rw [integral_congr_ae heq]
  have hint : Integrable (fun x : Torus2 => ((u : Torus2 → ℂ) x).re) volume :=
    Complex.reCLM.integrable_comp ((Lp.memLp u).integrable one_le_two)
  exact Complex.ofRealCLM.integral_comp_comm hint

theorem mFourierCoeff_torusConst (c : ℝ) (m : TorusIdx) :
    mFourierCoeff (torusConst c : Torus2 → ℂ) m = if m = 0 then (c : ℂ) else 0 := by
  have hrepr : mFourierCoeff (torusConst c : Torus2 → ℂ) m =
      inner ℂ (mFourierBasis m) (torusConst c) := by
    rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  rw [hrepr]
  have hc_eq : torusConst c = (c : ℂ) • mFourierBasis 0 := by
    apply Lp.ext
    have hbasis0 : (mFourierBasis (0 : TorusIdx) : Torus2 → ℂ) =ᵐ[volume] fun _ => (1 : ℂ) := by
      rw [coe_mFourierBasis]
      filter_upwards [coeFn_mFourierLp (d := Fin 2) 2 (0 : TorusIdx)] with x hx
      rw [hx]; simp [mFourier]
    filter_upwards [MemLp.coeFn_toLp (memLp_const (p := 2) (μ := (volume : Measure Torus2)) (c : ℂ)),
      Lp.coeFn_smul (c : ℂ) (mFourierBasis 0), hbasis0] with x h1 h2 h3
    change ((memLp_const (p := 2) (μ := (volume : Measure Torus2)) (c : ℂ)).toLp (fun _ => (c : ℂ)) : Torus2 → ℂ) x =
      ((c : ℂ) • mFourierBasis 0 : Torus2 → ℂ) x
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
  rw [hc_eq, inner_smul_right]
  have horth := orthonormal_iff_ite.mp mFourierBasis.orthonormal m 0
  rw [horth]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

theorem torusFreq_zero : torusFreq 0 = 0 := by
  unfold torusFreq; simp

theorem torusFreq_ge_two_pi_of_ne_zero {m : TorusIdx} (hm : m ≠ 0) :
    2 * Real.pi ≤ torusFreq m := by
  have hnot : m ∉ torusBox 0 := by
    rw [mem_torusBox_iff]
    intro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    apply hm
    ext i; fin_cases i
    · change m 0 = 0; omega
    · change m 1 = 0; omega
  have h := torusFreq_ge_of_not_mem_torusBox hnot
  simpa using h

theorem U_el_torusL2_add_const (E : ℝ) (u : TorusL2) (c : ℝ) :
    U_el_torusL2 E (u + torusConst c) = U_el_torusL2 E u := by
  unfold U_el_torusL2
  congr 1
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm; simp [torusFreq_zero]
  · have hc_add : mFourierCoeff ((u + torusConst c : TorusL2) : Torus2 → ℂ) m =
        mFourierCoeff (u : Torus2 → ℂ) m + mFourierCoeff (torusConst c : Torus2 → ℂ) m := by
      have h1 := mFourierBasis_repr (u + torusConst c) m
      have h2 := mFourierBasis_repr u m
      have h3 := mFourierBasis_repr (torusConst c) m
      rw [← h1, ← h2, ← h3, map_add, lp.coeFn_add, Pi.add_apply]
    rw [hc_add, mFourierCoeff_torusConst, if_neg hm, add_zero]

theorem inHhalfTorus_add_const {u : TorusL2} (hu : InHhalfTorus u) (c : ℝ) :
    InHhalfTorus (u + torusConst c) := by
  have hdiff : ∀ m : TorusIdx, m ≠ 0 →
      (1 + torusFreq m) * ‖mFourierCoeff ((u + torusConst c : TorusL2) : Torus2 → ℂ) m‖ ^ 2 =
        (1 + torusFreq m) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 := by
    intro m hm
    have hc_add : mFourierCoeff ((u + torusConst c : TorusL2) : Torus2 → ℂ) m =
        mFourierCoeff (u : Torus2 → ℂ) m + mFourierCoeff (torusConst c : Torus2 → ℂ) m := by
      have h1 := mFourierBasis_repr (u + torusConst c) m
      have h2 := mFourierBasis_repr u m
      have h3 := mFourierBasis_repr (torusConst c) m
      rw [← h1, ← h2, ← h3, map_add, lp.coeFn_add, Pi.add_apply]
    rw [hc_add, mFourierCoeff_torusConst, if_neg hm, add_zero]
  exact (summable_congr_cofinite (Filter.eventually_cofinite.mpr
    ((Set.finite_singleton (0 : TorusIdx)).subset fun m hm => by
      by_contra hne; exact hm (hdiff m hne)))).mpr hu

theorem inHhalfTorus_neg {u : TorusL2} (hu : InHhalfTorus u) : InHhalfTorus (-u) := by
  refine hu.congr fun m => ?_
  have h1 := mFourierBasis_repr (-u) m
  have h2 := mFourierBasis_repr u m
  rw [← h1, ← h2, map_neg, lp.coeFn_neg, Pi.neg_apply, norm_neg]

theorem inHhalfTorus_sub_const {u : TorusL2} (hu : InHhalfTorus u) (c : ℝ) :
    InHhalfTorus (torusConst c - u) := by
  rw [sub_eq_add_neg, add_comm]
  exact inHhalfTorus_add_const (inHhalfTorus_neg hu) c

/-- **Full $H^{1/2}$ bound from mean and elastic energy (discharges P11):**
For any real $u \in H^{1/2}(\mathbb{T}_1^2)$,
$\|u\|_{H^{1/2}}^2 \le \bar{u}^2 + (1 + (2\pi)^{-1})(4 / E^*) U_{\mathrm{el},1}[u]$. -/
theorem torusHhalfNormSq_le_mean_sq_add_U_el {E : ℝ} (hE : 0 < E) {u : TorusL2}
    (hr : IsRealTorus u) (hh : InHhalfTorus u) :
    torusHhalfNormSq u ≤
      (torusMean u) ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) * U_el_torusL2 E u := by
  have hfreq_summ : Summable (fun m : TorusIdx => torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => by positivity [torusFreq_nonneg m])
      (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hh
  let f : TorusIdx → ℝ := fun m => (1 + torusFreq m) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2
  let g : TorusIdx → ℝ := fun m =>
    if m = 0 then (torusMean u) ^ 2
    else (1 + (2 * Real.pi)⁻¹) * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2)
  have hg_summ : Summable g := by
    have hbase : Summable (fun m : TorusIdx =>
        (1 + (2 * Real.pi)⁻¹) * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2)) :=
      hfreq_summ.mul_left _
    exact (summable_congr_cofinite (Filter.eventually_cofinite.mpr
      ((Set.finite_singleton (0 : TorusIdx)).subset fun m hm => by
        by_contra hne; exact hm (if_neg hne)))).mpr hbase
  have hle : ∀ m : TorusIdx, f m ≤ g m := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp only [f, g, if_pos rfl, torusFreq_zero, add_zero, one_mul, mFourierCoeff_zero_eq_mean hr,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, le_refl]
    · simp only [f, g, if_neg hm]
      have h2pi := torusFreq_ge_two_pi_of_ne_zero hm
      have h1 : 1 + torusFreq m ≤ (1 + (2 * Real.pi)⁻¹) * torusFreq m := by
        have hpi : 0 < 2 * Real.pi := by positivity
        have : 1 ≤ (2 * Real.pi)⁻¹ * torusFreq m := by
          rw [inv_mul_eq_div, one_le_div hpi]; exact h2pi
        linarith
      calc (1 + torusFreq m) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2
          ≤ ((1 + (2 * Real.pi)⁻¹) * torusFreq m) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (1 + (2 * Real.pi)⁻¹) * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by
            ring
  have htsum : ∑' m : TorusIdx, f m ≤ ∑' m : TorusIdx, g m := hh.tsum_le_tsum hle hg_summ
  have hg_eq : ∑' m : TorusIdx, g m =
      (torusMean u) ^ 2 + (1 + (2 * Real.pi)⁻¹) * ∑' m : TorusIdx,
        torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 := by
    have hsplit : ∀ m : TorusIdx, g m =
        (if m = 0 then (torusMean u) ^ 2 else 0) +
        (1 + (2 * Real.pi)⁻¹) * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by
      intro m
      by_cases hm : m = 0
      · subst hm; simp [g, torusFreq_zero]
      · simp [g, hm]
    simp_rw [hsplit]
    have h0_summ : Summable (fun m : TorusIdx => if m = 0 then (torusMean u) ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun m hm => if_neg (by simpa using hm))
    rw [Summable.tsum_add h0_summ (hfreq_summ.mul_left _), tsum_ite_eq, tsum_mul_left]
  calc torusHhalfNormSq u = ∑' m, f m := rfl
    _ ≤ ∑' m, g m := htsum
    _ = (torusMean u) ^ 2 + (1 + (2 * Real.pi)⁻¹) * ∑' m,
          torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 := hg_eq
    _ = (torusMean u) ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) * U_el_torusL2 E u := by
        unfold U_el_torusL2; field_simp [hE.ne']

/-- **Poincaré variance bound on $\mathbb{T}_1^2$:**
$\int_{\mathbb{T}_1^2} (u - \bar{u})^2 \le \frac{4}{2\pi E^*} U_{\mathrm{el},1}[u]$. -/
theorem variance_le_U_el_torusL2 {E : ℝ} (hE : 0 < E) {u : TorusL2}
    (hr : IsRealTorus u) (hh : InHhalfTorus u) :
    ∫ x : Torus2, (((u : Torus2 → ℂ) x).re - torusMean u) ^ 2 ≤
      (4 / (2 * Real.pi * E)) * U_el_torusL2 E u := by
  let v : TorusL2 := u - torusConst (torusMean u)
  have hparseval : ‖v‖ ^ 2 = ∑' m : TorusIdx, ‖mFourierCoeff (v : Torus2 → ℂ) m‖ ^ 2 := by
    have hnorm := mFourierBasis.repr.norm_map v
    have hsum := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (mFourierBasis.repr v)
    have hts := hsum.tsum_eq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hts
    rw [← hnorm, ← hts]
    congr 1; ext m
    rw [mFourierBasis_repr]
  have hL2_eq : ‖v‖ ^ 2 = ∫ x : Torus2, (((u : Torus2 → ℂ) x).re - torusMean u) ^ 2 := by
    have hinner : ‖v‖ ^ 2 = (inner ℂ v v).re := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [hinner, L2.inner_def]
    have hint : Integrable (fun x : Torus2 => inner ℂ ((v : Torus2 → ℂ) x) ((v : Torus2 → ℂ) x)) volume :=
      L2.integrable_inner v v
    rw [show (∫ x : Torus2, inner ℂ ((v : Torus2 → ℂ) x) ((v : Torus2 → ℂ) x)).re =
        Complex.reCLM (∫ x : Torus2, inner ℂ ((v : Torus2 → ℂ) x) ((v : Torus2 → ℂ) x)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u (torusConst (torusMean u)),
      MemLp.coeFn_toLp (memLp_const (torusMean u : ℂ)), hr] with x hsub hc him
    change (inner ℂ ((v : Torus2 → ℂ) x) ((v : Torus2 → ℂ) x)).re = _
    rw [hsub, Pi.sub_apply]
    change (inner ℂ ((u : Torus2 → ℂ) x - ((memLp_const (torusMean u : ℂ)).toLp (fun _ => (torusMean u : ℂ)) : Torus2 → ℂ) x)
      ((u : Torus2 → ℂ) x - ((memLp_const (torusMean u : ℂ)).toLp (fun _ => (torusMean u : ℂ)) : Torus2 → ℂ) x)).re = _
    rw [hc, RCLike.inner_apply, Complex.mul_re]
    simp [him, sq]
  have hv_coeff : ∀ m : TorusIdx,
      mFourierCoeff (v : Torus2 → ℂ) m = if m = 0 then 0 else mFourierCoeff (u : Torus2 → ℂ) m := by
    intro m
    have hsub : mFourierCoeff (v : Torus2 → ℂ) m =
        mFourierCoeff (u : Torus2 → ℂ) m - mFourierCoeff (torusConst (torusMean u) : Torus2 → ℂ) m := by
      have h1 := mFourierBasis_repr v m
      have h2 := mFourierBasis_repr u m
      have h3 := mFourierBasis_repr (torusConst (torusMean u)) m
      rw [← h1, ← h2, ← h3]; simp [v]
    rw [hsub, mFourierCoeff_torusConst]
    by_cases hm : m = 0
    · subst hm; simp [mFourierCoeff_zero_eq_mean hr]
    · simp [hm]
  have hfreq_summ : Summable (fun m : TorusIdx => torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => by positivity [torusFreq_nonneg m])
      (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hh
  have hv_summ : Summable (fun m : TorusIdx => ‖mFourierCoeff (v : Torus2 → ℂ) m‖ ^ 2) := by
    have hsum := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (mFourierBasis.repr v)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, mFourierBasis_repr] using hsum.summable
  have hle : ∀ m : TorusIdx,
      ‖mFourierCoeff (v : Torus2 → ℂ) m‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by
    intro m
    rw [hv_coeff m]
    by_cases hm : m = 0
    · subst hm; simp [torusFreq_zero]
    · simp only [if_neg hm]
      have h2pi := torusFreq_ge_two_pi_of_ne_zero hm
      have hpi : 0 < 2 * Real.pi := by positivity
      have h1 : 1 ≤ (2 * Real.pi)⁻¹ * torusFreq m := by
        rw [inv_mul_eq_div, one_le_div hpi]; exact h2pi
      calc ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2
          = 1 * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 := (one_mul _).symm
        _ ≤ ((2 * Real.pi)⁻¹ * torusFreq m) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (2 * Real.pi)⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by ring
  rw [← hL2_eq, hparseval]
  calc ∑' m, ‖mFourierCoeff (v : Torus2 → ℂ) m‖ ^ 2
      ≤ ∑' m, (2 * Real.pi)⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) :=
        hv_summ.tsum_le_tsum hle (hfreq_summ.mul_left _)
    _ = (2 * Real.pi)⁻¹ * ∑' m, torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 :=
        tsum_mul_left
    _ = (4 / (2 * Real.pi * E)) * U_el_torusL2 E u := by
        unfold U_el_torusL2; field_simp [hE.ne', Real.pi_ne_zero]

/-! ### Extended-real coercive cohesive potential on $(g_{\mathrm{wall}}, \infty)$ -/

/-- Extended-real shifted cohesive potential: $\phi(g) + w \in [0, \infty)$ for $g > g_{\mathrm{wall}}$,
and $+\infty$ for $g \le g_{\mathrm{wall}}$ (handles both finite $g_{\mathrm{wall}} \in \mathbb{R}$
and $g_{\mathrm{wall}} = -\infty = \bot$). -/
noncomputable def phiShift (g_wall : EReal) (w : ℝ) (φ : ℝ → ℝ) (g : ℝ) : ENNReal :=
  if g_wall < (g : EReal) then ENNReal.ofReal (φ g + w) else ⊤

/-- Coercive repulsive wall: $\lim_{g \to g_{\mathrm{wall}}^+} \phi(g) = +\infty$
(uniform formulation covering both finite $g_{\mathrm{wall}} \in \mathbb{R}$ and $g_{\mathrm{wall}} = \bot$). -/
def HasCoerciveWall (g_wall : EReal) (φ : ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ c : ℝ, g_wall < (c : EReal) ∧ ∀ g : ℝ, g_wall < (g : EReal) → g < c → M ≤ φ g

theorem lowerSemicontinuous_phiShift {g_wall : EReal} {w : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ) :
    LowerSemicontinuous (phiShift g_wall w φ) := by
  intro g₀ a ha
  by_cases hg : g_wall < (g₀ : EReal)
  · -- Inside the open region {g | g_wall < g}, φ is continuous
    have hopen : IsOpen {g : ℝ | g_wall < (g : EReal)} :=
      isOpen_lt continuous_const continuous_coe_real_ereal
    have hca : ContinuousAt (fun g => ENNReal.ofReal (φ g + w)) g₀ :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (hcont.add continuousOn_const)).continuousAt (hopen.mem_nhds hg)
    have hlt : a < ENNReal.ofReal (φ g₀ + w) := by
      simpa [phiShift, hg] using ha
    filter_upwards [hopen.mem_nhds hg, hca.eventually (Ioi_mem_nhds hlt)] with g hg' hval
    simpa [phiShift, hg'] using hval
  · -- At or below the wall (phiShift = ⊤), use coercivity
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
    obtain ⟨c, hc_gt, hc_bound⟩ := hwall (a.toReal + 1 - w)
    have hlt_c : g₀ < c := by
      by_contra hge
      push Not at hge
      exact hg (lt_of_lt_of_le hc_gt (EReal.coe_le_coe_iff.mpr hge))
    filter_upwards [Iio_mem_nhds hlt_c] with g hg_lt
    by_cases hgw : g_wall < (g : EReal)
    · simp only [phiShift, if_pos hgw]
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      have hge := hc_bound g hgw hg_lt
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := a)])).mpr (by linarith)
    · simp only [phiShift, if_neg hgw]
      exact lt_top_iff_ne_top.mpr ha_ne_top

/-- Extended-real shifted cohesive energy $\int_{\mathbb{T}_1^2} (\phi(u + \tilde{h} - d) + w)$
in $\mathbb{R}_{\ge 0} \cup \{+\infty\}$. -/
noncomputable def Phi1ENN (g_wall : EReal) (w : ℝ) (φ : ℝ → ℝ)
    (h_tilde : Torus2 → ℝ) (d : ℝ) (u : TorusL2) : ENNReal :=
  ∫⁻ x : Torus2, phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d)

/-- Real cohesive energy $\Phi_1[u] = \int_{\mathbb{T}_1^2} \phi(u + \tilde{h} - d)$
for any finite-energy field (`Phi1ENN < ⊤`). -/
noncomputable def Phi1 (g_wall : EReal) (w : ℝ) (φ : ℝ → ℝ)
    (h_tilde : Torus2 → ℝ) (d : ℝ) (u : TorusL2) : ℝ :=
  (Phi1ENN g_wall w φ h_tilde d u).toReal - w

theorem Phi1_ge_neg_w (g_wall : EReal) (w : ℝ) (φ : ℝ → ℝ)
    (h_tilde : Torus2 → ℝ) (d : ℝ) (u : TorusL2) :
    -w ≤ Phi1 g_wall w φ h_tilde d u := by
  unfold Phi1
  linarith [ENNReal.toReal_nonneg (a := Phi1ENN g_wall w φ h_tilde d u)]

theorem ae_gt_wall_of_Phi1ENN_lt_top {g_wall : EReal} {w : ℝ} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ} {d : ℝ} {u : TorusL2}
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hh_meas : Measurable h_tilde)
    (hfin : Phi1ENN g_wall w φ h_tilde d u < ⊤) :
    ∀ᵐ x : Torus2 ∂volume, g_wall < ((((u : Torus2 → ℂ) x).re + h_tilde x - d) : EReal) := by
  have hlsc := lowerSemicontinuous_phiShift (w := w) hcont hwall
  have hgap_meas : AEMeasurable (fun x : Torus2 => ((u : Torus2 → ℂ) x).re + h_tilde x - d) volume :=
    ((Complex.continuous_re.measurable.comp_aemeasurable (Lp.aestronglyMeasurable u).aemeasurable).add
      hh_meas.aemeasurable).sub aemeasurable_const
  have hphi_meas : AEMeasurable (fun x : Torus2 =>
      phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d)) volume :=
    hlsc.measurable.comp_aemeasurable hgap_meas
  filter_upwards [ae_lt_top' hphi_meas hfin.ne] with x hx
  by_contra hle
  have htop : phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) = ⊤ := by
    unfold phiShift; exact if_neg hle
  rw [htop] at hx
  exact lt_irrefl ⊤ hx

theorem Phi1_eq_integral {g_wall : EReal} {w : ℝ} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ} {d : ℝ} {u : TorusL2}
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hφ_lb : ∀ g : ℝ, g_wall < (g : EReal) → -w ≤ φ g)
    (hh_meas : Measurable h_tilde)
    (hfin : Phi1ENN g_wall w φ h_tilde d u < ⊤) :
    Integrable (fun x : Torus2 => φ (((u : Torus2 → ℂ) x).re + h_tilde x - d)) volume ∧
    Phi1 g_wall w φ h_tilde d u =
      ∫ x : Torus2, φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) := by
  have hgt := ae_gt_wall_of_Phi1ENN_lt_top hcont hwall hh_meas hfin
  have hlsc := lowerSemicontinuous_phiShift (w := w) hcont hwall
  have hgap_meas : AEMeasurable (fun x : Torus2 => ((u : Torus2 → ℂ) x).re + h_tilde x - d) volume :=
    ((Complex.continuous_re.measurable.comp_aemeasurable (Lp.aestronglyMeasurable u).aemeasurable).add
      hh_meas.aemeasurable).sub aemeasurable_const
  have hshift_ae : (fun x : Torus2 =>
      phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d)) =ᵐ[volume]
      (fun x : Torus2 => ENNReal.ofReal (φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) + w)) := by
    filter_upwards [hgt] with x hx
    unfold phiShift; exact if_pos hx
  have hshift_meas : AEStronglyMeasurable
      (fun x : Torus2 => φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) + w) volume := by
    have h1 : AEStronglyMeasurable (fun x : Torus2 =>
        (phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d)).toReal) volume :=
      (ENNReal.measurable_toReal.comp hlsc.measurable).comp_aemeasurable hgap_meas |>.aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [hgt] with x hx
    have hx' : g_wall < ((((u : Torus2 → ℂ) x).re + h_tilde x - d : ℝ) : EReal) := by exact_mod_cast hx
    have hnn : 0 ≤ φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) + w := by
      linarith [hφ_lb (((u : Torus2 → ℂ) x).re + h_tilde x - d) hx']
    unfold phiShift
    rw [if_pos hx', ENNReal.toReal_ofReal hnn]
  have hshift_nonneg : 0 ≤ᵐ[volume]
      (fun x : Torus2 => φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) + w) := by
    filter_upwards [hgt] with x hx
    have hx' : g_wall < ((((u : Torus2 → ℂ) x).re + h_tilde x - d : ℝ) : EReal) := by exact_mod_cast hx
    change 0 ≤ φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) + w
    linarith [hφ_lb (((u : Torus2 → ℂ) x).re + h_tilde x - d) hx']
  have hlint_eq : ∫⁻ x : Torus2, ENNReal.ofReal (φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) + w) =
      Phi1ENN g_wall w φ h_tilde d u :=
    lintegral_congr_ae hshift_ae.symm
  have hshift_int : Integrable (fun x : Torus2 => φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) + w) volume := by
    refine ⟨hshift_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hshift_nonneg, hlint_eq]
    exact hfin
  have hφ_int : Integrable (fun x : Torus2 => φ (((u : Torus2 → ℂ) x).re + h_tilde x - d)) volume :=
    (hshift_int.sub (integrable_const w)).congr (Eventually.of_forall fun x => by simp)
  refine ⟨hφ_int, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hshift_int hshift_nonneg
  rw [hlint_eq] at h1
  unfold Phi1
  rw [← h1, ENNReal.toReal_ofReal (integral_nonneg_of_ae hshift_nonneg),
    integral_add hφ_int (integrable_const w), integral_const]
  simp [Measure.real]

theorem Phi1ENN_lsc_of_ae_tendsto {g_wall : EReal} {w : ℝ} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ} {d : ℝ}
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hh_meas : Measurable h_tilde)
    {u : ℕ → TorusL2} {u_star : TorusL2}
    (h_ae : ∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u k : Torus2 → ℂ) x) atTop (𝓝 ((u_star : Torus2 → ℂ) x))) :
    Phi1ENN g_wall w φ h_tilde d u_star ≤
      liminf (fun k => Phi1ENN g_wall w φ h_tilde d (u k)) atTop := by
  have hlsc := lowerSemicontinuous_phiShift (w := w) hcont hwall
  have hF_meas : ∀ k, AEMeasurable
      (fun x : Torus2 => phiShift g_wall w φ (((u k : Torus2 → ℂ) x).re + h_tilde x - d)) volume :=
    fun k => hlsc.measurable.comp_aemeasurable
      (((Complex.continuous_re.measurable.comp_aemeasurable (Lp.aestronglyMeasurable (u k)).aemeasurable).add
        hh_meas.aemeasurable).sub aemeasurable_const)
  have hpt : ∀ᵐ x : Torus2 ∂volume,
      phiShift g_wall w φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) ≤
        liminf (fun k => phiShift g_wall w φ (((u k : Torus2 → ℂ) x).re + h_tilde x - d)) atTop := by
    filter_upwards [h_ae] with x hx
    have hgap : Tendsto (fun k => ((u k : Torus2 → ℂ) x).re + h_tilde x - d) atTop
        (𝓝 (((u_star : Torus2 → ℂ) x).re + h_tilde x - d)) :=
      ((Complex.continuous_re.continuousAt.tendsto.comp hx).add tendsto_const_nhds).sub tendsto_const_nhds
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    have hev : ∀ᶠ k in atTop, a < phiShift g_wall w φ (((u k : Torus2 → ℂ) x).re + h_tilde x - d) :=
      hgap.eventually (hlsc _ a ha)
    exact Filter.le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ hk => hk.le)
  exact (lintegral_mono_ae hpt).trans (lintegral_liminf_le' hF_meas)

/-- Case (i) admissible class: real $H^{1/2}(\mathbb{T}_1^2)$ fields with prescribed mean $\bar{u}$
and finite extended-wall cohesive energy. -/
def AdmPrescribed (g_wall : EReal) (w : ℝ) (φ : ℝ → ℝ)
    (h_tilde : Torus2 → ℝ) (d ubar : ℝ) : Set TorusL2 :=
  {u : TorusL2 | IsRealTorus u ∧ InHhalfTorus u ∧ torusMean u = ubar ∧
    Phi1ENN g_wall w φ h_tilde d u < ⊤}

/-- Case (ii) admissible class: real $H^{1/2}(\mathbb{T}_1^2)$ fields with unconstrained mean
and finite extended-wall cohesive energy. -/
def AdmFree (g_wall : EReal) (w : ℝ) (φ : ℝ → ℝ)
    (h_tilde : Torus2 → ℝ) (d : ℝ) : Set TorusL2 :=
  {u : TorusL2 | IsRealTorus u ∧ InHhalfTorus u ∧ Phi1ENN g_wall w φ h_tilde d u < ⊤}

/-- **Case (i) explicit constant-gap trial field (discharges P10):**
$\tilde{u}_0 = \bar{u} + \int_{\mathbb{T}_1^2} \tilde{h} - \tilde{h}$ belongs to `AdmPrescribed`
whenever $\bar{u} + \int \tilde{h} - d > g_{\mathrm{wall}}$. -/
theorem admPrescribed_nonempty {g_wall : EReal} {w : ℝ} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ} {d ubar : ℝ}
    (hh_L2 : MemLp h_tilde 2 (volume : Measure Torus2))
    (hh_Hhalf : InHhalfTorus (realToTorusL2 hh_L2))
    (hclear : g_wall < ((ubar + (∫ x : Torus2, h_tilde x) - d) : EReal)) :
    (torusConst (ubar + ∫ x : Torus2, h_tilde x) - realToTorusL2 hh_L2) ∈
      AdmPrescribed g_wall w φ h_tilde d ubar := by
  haveI := torus_prob
  let u₀ := torusConst (ubar + ∫ x : Torus2, h_tilde x) - realToTorusL2 hh_L2
  refine ⟨isRealTorus_sub (torusConst_isReal _) (realToTorusL2_isReal hh_L2),
    inHhalfTorus_sub_const hh_Hhalf _, ?_, ?_⟩
  · rw [torusMean_sub, torusMean_torusConst, torusMean_realToTorusL2]
    ring
  · unfold Phi1ENN
    have hgap : ∀ᵐ x : Torus2 ∂volume,
        ((u₀ : Torus2 → ℂ) x).re + h_tilde x - d = ubar + (∫ y : Torus2, h_tilde y) - d := by
      filter_upwards [Lp.coeFn_sub (torusConst (ubar + ∫ y : Torus2, h_tilde y)) (realToTorusL2 hh_L2),
        MemLp.coeFn_toLp (memLp_const (p := 2) (μ := (volume : Measure Torus2)) ((ubar + ∫ y : Torus2, h_tilde y : ℝ) : ℂ)),
        realToTorusL2_coeFn hh_L2] with x hsub hc hr
      change (((torusConst (ubar + ∫ y : Torus2, h_tilde y) - realToTorusL2 hh_L2 : TorusL2) : Torus2 → ℂ) x).re +
          h_tilde x - d = _
      rw [hsub, Pi.sub_apply, Complex.sub_re]
      change (((memLp_const (p := 2) (μ := (volume : Measure Torus2)) ((ubar + ∫ y : Torus2, h_tilde y : ℝ) : ℂ)).toLp
        (fun _ => _) : Torus2 → ℂ) x).re - ((realToTorusL2 hh_L2 : Torus2 → ℂ) x).re + h_tilde x - d = _
      rw [hc, hr]; simp
    have heq : ∫⁻ x : Torus2, phiShift g_wall w φ (((u₀ : Torus2 → ℂ) x).re + h_tilde x - d) =
        ∫⁻ _ : Torus2, phiShift g_wall w φ (ubar + (∫ y : Torus2, h_tilde y) - d) := by
      apply lintegral_congr_ae
      filter_upwards [hgap] with x hx
      rw [hx]
    rw [heq, lintegral_const, measure_univ, mul_one]
    have hclear' : g_wall < ((ubar + (∫ x : Torus2, h_tilde x) - d : ℝ) : EReal) := by exact_mod_cast hclear
    unfold phiShift
    rw [if_pos hclear']
    exact ENNReal.ofReal_lt_top

/-- **Case (ii) mean-escape exclusion (discharges P11 & P12 for unconstrained mean):**
Under a coercive repulsive wall and $\lim_{g \to +\infty} \phi(g) = 0$, every admissible field
with $s U_{\mathrm{el},1}[u] + \Phi_1[u] \le -\eta < 0$ (for $s \ge s_{\min} > 0$) has its mean
$|\bar{u}|$ uniformly bounded! -/
theorem torusMean_abs_le_of_energy_neg {E w s_min η H_max d : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    (hE : 0 < E) (hs_min : 0 < s_min) (hη : 0 < η) (hH : 0 ≤ H_max)
    (hwall : HasCoerciveWall g_wall φ)
    (hlim_top : Tendsto φ atTop (𝓝 0))
    {h_tilde : Torus2 → ℝ} (hh_bdd : ∀ x : Torus2, |h_tilde x| ≤ H_max) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, s_min ≤ s → ∀ u ∈ AdmFree g_wall w φ h_tilde d,
      s * U_el_torusL2 E u + Phi1 g_wall w φ h_tilde d u ≤ -η →
      |torusMean u| ≤ B := by
  haveI := torus_prob
  have hw_pos : 0 < max w 1 := lt_of_lt_of_le zero_lt_one (le_max_right w 1)
  -- Variance upper bound V for all such u
  set V : ℝ := (4 / (2 * Real.pi * E)) * ((max w 0) / s_min)
  have hV_nonneg : 0 ≤ V := by positivity
  -- Upper bound parameters (excluding ū → +∞)
  set ε : ℝ := min (1 / 4) (η / (4 * max w 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 4 := min_le_left _ _
  have hεw : ε * (max w 0) ≤ η / 4 := by
    have h1 : ε ≤ η / (4 * max w 1) := min_le_right _ _
    have h2 : max w 0 ≤ max w 1 := max_le_max_left w (by norm_num)
    calc ε * max w 0 ≤ (η / (4 * max w 1)) * max w 1 :=
          mul_le_mul h1 h2 (le_max_right w 0) (by positivity)
      _ = η / 4 := by field_simp [hw_pos.ne']
  set M₁ : ℝ := Real.sqrt (V / ε) + 1
  have hM1_pos : 0 < M₁ := by positivity
  have hM1_sq : V / M₁ ^ 2 < ε := by
    have h1 : Real.sqrt (V / ε) < M₁ := by unfold M₁; linarith
    have h2 : V / ε < M₁ ^ 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (V / ε)]) h1
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε_pos).mp h2
    linarith
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim_top (η / 4) (by positivity)
  obtain ⟨c_low, hc_gt, hc_bound⟩ := hwall (2 * max w 0 + 2)
  set R₁ : ℝ := max R₀ (c_low + 1)
  -- Lower bound parameters (excluding ū → -∞)
  set M₂ : ℝ := Real.sqrt (2 * V) + 1
  have hM2_pos : 0 < M₂ := by positivity
  have hM2_sq : V / M₂ ^ 2 < 1 / 2 := by
    have h1 : Real.sqrt (2 * V) < M₂ := by unfold M₂; linarith
    have h2 : 2 * V < M₂ ^ 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * V)]) h1
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set B_hi : ℝ := R₁ + M₁ + H_max + d
  set B_lo : ℝ := c_low - M₂ - H_max + d
  refine ⟨max |B_hi| |B_lo|, le_trans (abs_nonneg _) (le_max_left _ _), ?_⟩
  intro s hs u hu henergy
  obtain ⟨hr, hh, hfin⟩ := hu
  have hU_nonneg : 0 ≤ U_el_torusL2 E u :=
    mul_nonneg (by positivity) (tsum_nonneg fun m => by positivity [torusFreq_nonneg m])
  have hPhi_le : Phi1 g_wall w φ h_tilde d u ≤ -η := by
    have : 0 ≤ s * U_el_torusL2 E u := mul_nonneg (le_trans hs_min.le hs) hU_nonneg
    linarith
  have hw_ge_eta : η ≤ w := by linarith [Phi1_ge_neg_w g_wall w φ h_tilde d u]
  have hw_pos' : 0 < w := lt_of_lt_of_le hη hw_ge_eta
  have hU_le : U_el_torusL2 E u ≤ (max w 0) / s_min := by
    have hsU : s * U_el_torusL2 E u ≤ w := by linarith [Phi1_ge_neg_w g_wall w φ h_tilde d u]
    have hle_max : w ≤ max w 0 := le_max_left w 0
    have hs_pos : 0 < s := lt_of_lt_of_le hs_min hs
    calc U_el_torusL2 E u ≤ w / s := (le_div_iff₀ hs_pos).mpr (by linarith)
      _ ≤ (max w 0) / s := div_le_div_of_nonneg_right hle_max hs_pos.le
      _ ≤ (max w 0) / s_min := div_le_div_of_nonneg_left (le_max_right w 0) hs_min hs
  have hvar : ∫ x : Torus2, (((u : Torus2 → ℂ) x).re - torusMean u) ^ 2 ≤ V := by
    calc ∫ x : Torus2, (((u : Torus2 → ℂ) x).re - torusMean u) ^ 2
        ≤ (4 / (2 * Real.pi * E)) * U_el_torusL2 E u := variance_le_U_el_torusL2 hE hr hh
      _ ≤ (4 / (2 * Real.pi * E)) * ((max w 0) / s_min) :=
          mul_le_mul_of_nonneg_left hU_le (by positivity)
  -- Chebyshev helper via measurable representative u_m of u
  let u_m : Torus2 → ℂ := (Lp.aestronglyMeasurable u).mk (u : Torus2 → ℂ)
  have hu_m : Measurable u_m := (Lp.aestronglyMeasurable u).measurable_mk
  have hu_ae : (u : Torus2 → ℂ) =ᵐ[volume] u_m := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hcheb : ∀ M : ℝ, 0 < M →
      ENNReal.ofReal (1 - V / M ^ 2) ≤
        volume {x : Torus2 | |(u_m x).re - torusMean u| < M} := by
    intro M hM
    let f : Torus2 → ℝ := fun x => ((u_m x).re - torusMean u) ^ 2
    let bad : Set Torus2 := {x : Torus2 | M ≤ |(u_m x).re - torusMean u|}
    let good : Set Torus2 := {x : Torus2 | |(u_m x).re - torusMean u| < M}
    have hf_meas : Measurable (fun x : Torus2 => |(u_m x).re - torusMean u|) :=
      continuous_abs.measurable.comp ((Complex.continuous_re.measurable.comp hu_m).sub measurable_const)
    have hbad_meas : MeasurableSet bad := measurableSet_le measurable_const hf_meas
    have hgood_meas : MeasurableSet good := measurableSet_lt hf_meas measurable_const
    have hcompl : bad = goodᶜ := by ext x; simp [bad, good, not_lt]
    have hf_int : Integrable f volume := by
      have hu_re : MemLp (fun x : Torus2 => ((u : Torus2 → ℂ) x).re) 2 volume :=
        (Lp.memLp u).norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      have hv_L2 : MemLp (fun x : Torus2 => ((u : Torus2 → ℂ) x).re - torusMean u) 2 volume :=
        hu_re.sub (memLp_const _)
      refine hv_L2.integrable_sq.congr ?_
      filter_upwards [hu_ae] with x hx
      simp [f, hx]
    have hf_var : ∫ x : Torus2, f x ≤ V := by
      refine (integral_congr_ae ?_).le.trans hvar
      filter_upwards [hu_ae] with x hx
      simp [f, hx]
    have hmarkov : ENNReal.ofReal (M ^ 2) * volume bad ≤ ENNReal.ofReal V := by
      calc ENNReal.ofReal (M ^ 2) * volume bad
          = ∫⁻ _ in bad, ENNReal.ofReal (M ^ 2) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in bad, ENNReal.ofReal (f x) := by
              apply setLIntegral_mono' hbad_meas
              intro x hx
              apply ENNReal.ofReal_le_ofReal
              have h1 : M ^ 2 ≤ |(u_m x).re - torusMean u| ^ 2 :=
                sq_le_sq' (by linarith [abs_nonneg ((u_m x).re - torusMean u)]) hx
              simpa [f, sq_abs] using h1
        _ ≤ ∫⁻ x : Torus2, ENNReal.ofReal (f x) :=
              setLIntegral_le_lintegral bad _
        _ = ENNReal.ofReal (∫ x : Torus2, f x) :=
              (ofReal_integral_eq_lintegral_ofReal hf_int
                (Eventually.of_forall fun x => sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal V := ENNReal.ofReal_le_ofReal hf_var
    have hbad_le : volume bad ≤ ENNReal.ofReal (V / M ^ 2) := by
      have hM2 : ENNReal.ofReal (M ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hM2_top : ENNReal.ofReal (M ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_div_of_pos (by positivity)]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hM2) (Or.inl hM2_top)).mpr
        (by rwa [mul_comm])
    have hsum1 : volume good + volume bad = 1 := by
      rw [hcompl, measure_add_measure_compl hgood_meas, measure_univ]
    have hbad_ne_top : volume bad ≠ ⊤ := measure_ne_top volume bad
    have hgood_eq : volume good = 1 - volume bad := by
      rw [← hsum1, ENNReal.add_sub_cancel_right hbad_ne_top]
    rw [hgood_eq]
    calc ENNReal.ofReal (1 - V / M ^ 2)
        = ENNReal.ofReal 1 - ENNReal.ofReal (V / M ^ 2) := ENNReal.ofReal_sub 1 (by positivity)
      _ = 1 - ENNReal.ofReal (V / M ^ 2) := by rw [ENNReal.ofReal_one]
      _ ≤ 1 - volume bad := tsub_le_tsub_left hbad_le 1
  -- Proof of torusMean u ≤ B_hi
  have hupper : torusMean u ≤ B_hi := by
    by_contra hgt
    push Not at hgt
    let good₁ : Set Torus2 := {x : Torus2 | |(u_m x).re - torusMean u| < M₁}
    have hgood₁_meas : MeasurableSet good₁ :=
      measurableSet_lt
        (continuous_abs.measurable.comp ((Complex.continuous_re.measurable.comp hu_m).sub measurable_const))
        measurable_const
    have hvol₁ : ENNReal.ofReal (1 - ε) ≤ volume good₁ :=
      (ENNReal.ofReal_le_ofReal (by linarith [hM1_sq])).trans (hcheb M₁ hM1_pos)
    have hPhi_ge : ENNReal.ofReal (w - η / 4) * volume good₁ ≤ Phi1ENN g_wall w φ h_tilde d u := by
      unfold Phi1ENN
      calc ENNReal.ofReal (w - η / 4) * volume good₁
          = ∫⁻ _ in good₁, ENNReal.ofReal (w - η / 4) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in good₁, phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_of_ae hu_ae, ae_restrict_mem hgood₁_meas] with x hux hxgood
              have hre_eq : ((u : Torus2 → ℂ) x).re = (u_m x).re := congrArg Complex.re hux
              have hsub_lt : |(u_m x).re - torusMean u| < M₁ := hxgood
              have hlower_g : R₁ < ((u : Torus2 → ℂ) x).re + h_tilde x - d := by
                have h1 : torusMean u - M₁ < (u_m x).re := by linarith [(abs_lt.mp hsub_lt).1]
                have h2 : -H_max ≤ h_tilde x := (abs_le.mp (hh_bdd x)).1
                unfold B_hi at hgt
                linarith
              have hge_R0 : R₀ ≤ ((u : Torus2 → ℂ) x).re + h_tilde x - d :=
                le_trans (le_max_left _ _) hlower_g.le
              have hgt_wall : g_wall < ((((u : Torus2 → ℂ) x).re + h_tilde x - d : ℝ) : EReal) :=
                lt_of_lt_of_le hc_gt (EReal.coe_le_coe_iff.mpr
                  (le_trans (by linarith [le_max_right R₀ (c_low + 1)]) hlower_g.le))
              have hφ_small : |φ (((u : Torus2 → ℂ) x).re + h_tilde x - d)| < η / 4 := by
                simpa [Real.dist_eq] using hR₀ _ hge_R0
              unfold phiShift
              rw [if_pos hgt_wall]
              apply ENNReal.ofReal_le_ofReal
              linarith [(abs_lt.mp hφ_small).1]
        _ ≤ ∫⁻ x : Torus2, phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) :=
              setLIntegral_le_lintegral good₁ _
    have hlow : ENNReal.ofReal ((w - η / 4) * (1 - ε)) ≤ Phi1ENN g_wall w φ h_tilde d u := by
      have h1 : ENNReal.ofReal (w - η / 4) * ENNReal.ofReal (1 - ε) ≤
          ENNReal.ofReal (w - η / 4) * volume good₁ :=
        mul_le_mul_of_nonneg_left hvol₁ bot_le
      rw [← ENNReal.ofReal_mul (by linarith)] at h1
      exact h1.trans hPhi_ge
    have htoReal : (w - η / 4) * (1 - ε) ≤ (Phi1ENN g_wall w φ h_tilde d u).toReal := by
      have h := ENNReal.toReal_mono hfin.ne hlow
      rwa [ENNReal.toReal_ofReal (by nlinarith)] at h
    have hPhi_gt : -η < Phi1 g_wall w φ h_tilde d u := by
      unfold Phi1
      have hw_max : w ≤ max w 0 := le_max_left w 0
      have hprod : ε * w ≤ η / 4 := (mul_le_mul_of_nonneg_left hw_max hε_pos.le).trans hεw
      nlinarith
    linarith
  -- Proof of B_lo ≤ torusMean u
  have hlower : B_lo ≤ torusMean u := by
    by_contra hlt
    push Not at hlt
    let good₂ : Set Torus2 := {x : Torus2 | |(u_m x).re - torusMean u| < M₂}
    have hgood₂_meas : MeasurableSet good₂ :=
      measurableSet_lt
        (continuous_abs.measurable.comp ((Complex.continuous_re.measurable.comp hu_m).sub measurable_const))
        measurable_const
    have hvol₂ : ENNReal.ofReal (1 / 2) ≤ volume good₂ :=
      (ENNReal.ofReal_le_ofReal (by linarith [hM2_sq])).trans (hcheb M₂ hM2_pos)
    have hPhi_ge : ENNReal.ofReal (3 * max w 0 + 2) * volume good₂ ≤ Phi1ENN g_wall w φ h_tilde d u := by
      unfold Phi1ENN
      calc ENNReal.ofReal (3 * max w 0 + 2) * volume good₂
          = ∫⁻ _ in good₂, ENNReal.ofReal (3 * max w 0 + 2) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in good₂, phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_of_ae hu_ae, ae_restrict_mem hgood₂_meas] with x hux hxgood
              have hre_eq : ((u : Torus2 → ℂ) x).re = (u_m x).re := congrArg Complex.re hux
              have hsub_lt : |(u_m x).re - torusMean u| < M₂ := hxgood
              have hupper_g : ((u : Torus2 → ℂ) x).re + h_tilde x - d < c_low := by
                have h1 : (u_m x).re < torusMean u + M₂ := by linarith [(abs_lt.mp hsub_lt).2]
                have h2 : h_tilde x ≤ H_max := (abs_le.mp (hh_bdd x)).2
                have hlt' : torusMean u < c_low - M₂ - H_max + d := hlt
                rw [hre_eq]
                linarith [h1, h2, hlt']
              by_cases hgw : g_wall < ((((u : Torus2 → ℂ) x).re + h_tilde x - d : ℝ) : EReal)
              · unfold phiShift
                rw [if_pos hgw]
                apply ENNReal.ofReal_le_ofReal
                have hge := hc_bound _ hgw hupper_g
                have hw_eq : max w 0 = w := max_eq_left hw_pos'.le
                rw [hw_eq] at hge ⊢
                linarith
              · unfold phiShift
                rw [if_neg hgw]
                exact le_top
        _ ≤ ∫⁻ x : Torus2, phiShift g_wall w φ (((u : Torus2 → ℂ) x).re + h_tilde x - d) :=
              setLIntegral_le_lintegral good₂ _
    have hlow : ENNReal.ofReal ((3 * max w 0 + 2) * (1 / 2)) ≤ Phi1ENN g_wall w φ h_tilde d u := by
      have h1 : ENNReal.ofReal (3 * max w 0 + 2) * ENNReal.ofReal (1 / 2) ≤
          ENNReal.ofReal (3 * max w 0 + 2) * volume good₂ :=
        mul_le_mul_of_nonneg_left hvol₂ bot_le
      rw [← ENNReal.ofReal_mul (by positivity)] at h1
      exact h1.trans hPhi_ge
    have htoReal : (3 * max w 0 + 2) * (1 / 2) ≤ (Phi1ENN g_wall w φ h_tilde d u).toReal := by
      have h := ENNReal.toReal_mono hfin.ne hlow
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    unfold Phi1 at hPhi_le
    have hw_max : w ≤ max w 0 := le_max_left w 0
    linarith
  rw [abs_le]
  constructor
  · exact le_trans (neg_le_neg (le_max_right |B_hi| |B_lo|)) (le_trans (neg_abs_le B_lo) hlower)
  · exact le_trans hupper (le_trans (le_abs_self B_hi) (le_max_left |B_hi| |B_lo|))

/-! ### Unified Real Attainment, Concavity, Differentiability, and Zero-Load Theorems (Theorem 1(d)) -/

/-- Estimates used by the periodic direct method and the uniqueness
argument. The lower comparison controls the mean and the upper one
controls varying periods. Compactness includes lower semicontinuity
of the weighted elastic energy along the extracted subsequence. -/
structure TorusElasticControl (E C : ℝ) (W : TorusL2 → ℝ) : Prop where
  upper_nonneg : 0 ≤ C
  nonneg : ∀ u, 0 ≤ W u
  lower : ∀ u, InHhalfTorus u → U_el_torusL2 E u ≤ W u
  upper : ∀ {M : ℝ} u, InHhalfTorus u → torusHhalfNormSq u ≤ M → W u ≤ C * M
  compact : ∀ {s M : ℝ}, 0 < s → 0 ≤ M → ∀ (u : ℕ → TorusL2),
    (∀ n, InHhalfTorus (u n)) → (∀ n, torusHhalfNormSq (u n) ≤ M) →
    ∃ (v : TorusL2) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => u (φ k)) atTop (𝓝 v) ∧
      (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u (φ k) : Torus2 → ℂ) x) atTop (𝓝 ((v : Torus2 → ℂ) x))) ∧
      InHhalfTorus v ∧ torusHhalfNormSq v ≤ M ∧
      s * W v ≤ liminf (fun k => s * W (u (φ k))) atTop

theorem torusElasticControl_iso {E : ℝ} (hE : 0 < E) :
    TorusElasticControl E (E / 4) (U_el_torusL2 E) := by
  refine ⟨by positivity, fun _ =>
    mul_nonneg (by positivity) (tsum_nonneg fun m => by positivity [torusFreq_nonneg m]),
    fun _ _ => le_rfl, ?_, ?_⟩
  · intro M u hu hb
    unfold U_el_torusL2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hfreq : Summable (fun m : TorusIdx => torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun m => by positivity [torusFreq_nonneg m])
        (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hu
    exact (hfreq.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hu).trans hb
  · intro s M hs hM u hu hb
    obtain ⟨v, φ, hφ, hl, hae, hv, hbound, hlim⟩ :=
      torus_rellich_kondrachov (E_star := s * E) (mul_nonneg hs.le hE.le) hM u hu hb
    have he : ∀ v, U_el_torusL2 (s * E) v = s * U_el_torusL2 E v := fun _ => by
      unfold U_el_torusL2; ring
    exact ⟨v, φ, hφ, hl, hae, hv, hbound, by simpa only [he] using hlim⟩

theorem TorusElasticControl.norm_bound {E C : ℝ} {W : TorusL2 → ℝ}
    (ctrl : TorusElasticControl E C W) (hE : 0 < E) {u : TorusL2}
    (hr : IsRealTorus u) (hu : InHhalfTorus u) :
    torusHhalfNormSq u ≤ (torusMean u) ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) * W u :=
  (torusHhalfNormSq_le_mean_sq_add_U_el hE hr hu).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ctrl.lower u hu) (by positivity)))

/-- General real periodic attainment from any uniformly $H^{1/2}$-bounded minimizing sequence. -/
theorem weighted_periodic_attainment_of_bounded {E s w M : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ} {d : ℝ} {Adm : Set TorusL2}
    {C : ℝ} {W : TorusL2 → ℝ} (ctrl : TorusElasticControl E C W)
    (hE : 0 < E) (hs : 0 < s) (hM : 0 ≤ M)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hh_meas : Measurable h_tilde)
    (hAdm_sub : ∀ u ∈ Adm, IsRealTorus u ∧ InHhalfTorus u ∧ Phi1ENN g_wall w φ h_tilde d u < ⊤)
    (hAdm_closed : ∀ (u : ℕ → TorusL2) (u_star : TorusL2),
      (∀ k, u k ∈ Adm) → Tendsto u atTop (𝓝 u_star) →
      (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u k : Torus2 → ℂ) x) atTop (𝓝 ((u_star : Torus2 → ℂ) x))) →
      InHhalfTorus u_star → Phi1ENN g_wall w φ h_tilde d u_star < ⊤ → u_star ∈ Adm)
    (u_seq : ℕ → TorusL2) (hu_mem : ∀ n, u_seq n ∈ Adm)
    (hu_bdd : ∀ n, torusHhalfNormSq (u_seq n) ≤ M)
    (g_inf : ℝ)
    (hmin : Tendsto (fun n => s * W (u_seq n) + Phi1 g_wall w φ h_tilde d (u_seq n))
      atTop (𝓝 g_inf)) :
    ∃ u_star ∈ Adm,
      torusHhalfNormSq u_star ≤ M ∧
      s * W u_star + Phi1 g_wall w φ h_tilde d u_star ≤ g_inf := by
  let U : TorusL2 → ℝ := fun v => W v
  let Phi : TorusL2 → ℝ := fun v => Phi1 g_wall w φ h_tilde d v
  obtain ⟨u_star, φ_sub, hφ_mono, hL2, h_ae, hsumm_star, hbound_star, hsU_lsc⟩ :=
    ctrl.compact hs hM u_seq (fun n => (hAdm_sub _ (hu_mem n)).2.1) hu_bdd
  have hFatou := Phi1ENN_lsc_of_ae_tendsto (w := w) (d := d) hcont hwall hh_meas h_ae
  have hsub_lim : Tendsto (fun k => s * U (u_seq (φ_sub k)) + Phi (u_seq (φ_sub k))) atTop (𝓝 g_inf) :=
    hmin.comp hφ_mono.tendsto_atTop
  have hU_nonneg : ∀ n, 0 ≤ U (u_seq n) := fun n => ctrl.nonneg _
  have hPhi_le : ∀ᶠ k in atTop, Phi (u_seq (φ_sub k)) + w ≤ g_inf + w + 1 := by
    filter_upwards [hsub_lim.eventually (eventually_lt_nhds (show g_inf < g_inf + 1 by linarith))] with k hk
    nlinarith [hU_nonneg (φ_sub k)]
  have hPhiENN_eq : ∀ n, Phi1ENN g_wall w φ h_tilde d (u_seq n) =
      ENNReal.ofReal (Phi (u_seq n) + w) := fun n => by
    unfold Phi Phi1
    rw [sub_add_cancel, ENNReal.ofReal_toReal (hAdm_sub _ (hu_mem n)).2.2.ne]
  have hFstar_fin : Phi1ENN g_wall w φ h_tilde d u_star < ⊤ := by
    refine lt_of_le_of_lt hFatou ?_
    refine lt_of_le_of_lt (Filter.liminf_le_of_frequently_le' (x := ENNReal.ofReal (g_inf + w + 1)) ?_)
      ENNReal.ofReal_lt_top
    exact hPhi_le.frequently.mono fun k hk => by
      rw [hPhiENN_eq (φ_sub k)]; exact ENNReal.ofReal_le_ofReal hk
  have hu_star_mem : u_star ∈ Adm :=
    hAdm_closed (fun k => u_seq (φ_sub k)) u_star (fun k => hu_mem (φ_sub k)) hL2 h_ae hsumm_star hFstar_fin
  have hPhi_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k => Phi (u_seq (φ_sub k))) :=
    ⟨-w, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => Phi1_ge_neg_w _ _ _ _ _ _)⟩
  have hPhi_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k => Phi (u_seq (φ_sub k))) :=
    ⟨g_inf + 1, Filter.eventually_map.mpr (hPhi_le.mono fun k hk => by linarith)⟩
  have hPhi_lsc : Phi u_star ≤ liminf (fun k => Phi (u_seq (φ_sub k))) atTop := by
    by_contra hlt; push Not at hlt
    set c := (liminf (fun k => Phi (u_seq (φ_sub k))) atTop + Phi u_star) / 2
    have hlim_ge : -w ≤ liminf (fun k => Phi (u_seq (φ_sub k))) atTop :=
      Filter.le_liminf_of_le hPhi_bdd_above.isCoboundedUnder_ge
        (Filter.Eventually.of_forall fun k => Phi1_ge_neg_w _ _ _ _ _ _)
    have hc1 : liminf (fun k => Phi (u_seq (φ_sub k))) atTop < c := by unfold c; linarith
    have hc2 : c < Phi u_star := by unfold c; linarith
    have hc_pos : 0 < c + w := by linarith
    have hfreq : ∃ᶠ k in atTop, Phi (u_seq (φ_sub k)) < c :=
      Filter.frequently_lt_of_liminf_lt hPhi_bdd_above.isCoboundedUnder_ge hc1
    have hlim_le : liminf (fun k => Phi1ENN g_wall w φ h_tilde d (u_seq (φ_sub k))) atTop ≤
        ENNReal.ofReal (c + w) :=
      Filter.liminf_le_of_frequently_le' (hfreq.mono fun k hk => by
        rw [hPhiENN_eq (φ_sub k)]; exact ENNReal.ofReal_le_ofReal (by linarith))
    have hstar_le : ENNReal.ofReal (Phi u_star + w) ≤ ENNReal.ofReal (c + w) := by
      have hstar_eq : Phi1ENN g_wall w φ h_tilde d u_star = ENNReal.ofReal (Phi u_star + w) := by
        unfold Phi Phi1; rw [sub_add_cancel, ENNReal.ofReal_toReal hFstar_fin.ne]
      rw [← hstar_eq]; exact hFatou.trans hlim_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff hc_pos.le).mp hstar_le
    linarith
  have hsum_lsc : s * U u_star + Phi u_star ≤ g_inf := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev1 : ∀ᶠ k in atTop, liminf (fun k => s * U (u_seq (φ_sub k))) atTop - ε / 2 <
        s * U (u_seq (φ_sub k)) :=
      Filter.eventually_lt_of_lt_liminf (by linarith)
        ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => mul_nonneg hs.le (hU_nonneg (φ_sub k)))⟩
    have hev2 : ∀ᶠ k in atTop, liminf (fun k => Phi (u_seq (φ_sub k))) atTop - ε / 2 <
        Phi (u_seq (φ_sub k)) :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hPhi_bdd_below
    have hle_lim :
        (liminf (fun k => s * U (u_seq (φ_sub k))) atTop - ε / 2) +
        (liminf (fun k => Phi (u_seq (φ_sub k))) atTop - ε / 2) ≤ g_inf := by
      refine ge_of_tendsto hsub_lim ?_
      filter_upwards [hev1, hev2] with k hk1 hk2; linarith
    linarith
  exact ⟨u_star, hu_star_mem, hbound_star, hsum_lsc⟩

/-- General real uniqueness-implies-differentiability for Theorem 1(d) (handles both
`AdmPrescribed` and `AdmFree` with extended-real walls, discharging M2, M3, M4). -/
theorem weighted_periodic_unique_minimizer_diff {E s0 w M : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ} {d : ℝ} {Adm : Set TorusL2}
    {C : ℝ} {W : TorusL2 → ℝ} (ctrl : TorusElasticControl E C W)
    (hE : 0 < E) (hs0 : 0 < s0) (hM : 0 ≤ M)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hh_meas : Measurable h_tilde)
    (hAdm_sub : ∀ u ∈ Adm, IsRealTorus u ∧ InHhalfTorus u ∧ Phi1ENN g_wall w φ h_tilde d u < ⊤)
    (hAdm_closed : ∀ (u : ℕ → TorusL2) (u_star : TorusL2),
      (∀ k, u k ∈ Adm) → Tendsto u atTop (𝓝 u_star) →
      (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u k : Torus2 → ℂ) x) atTop (𝓝 ((u_star : Torus2 → ℂ) x))) →
      InHhalfTorus u_star → Phi1ENN g_wall w φ h_tilde d u_star < ⊤ → u_star ∈ Adm)
    (g : ℝ → ℝ)
    (hg_glb : ∀ s : ℝ, 0 < s →
      IsGLB ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm) (g s))
    (u_star : TorusL2) (hu_star_mem : u_star ∈ Adm)
    (hu_star_min : g s0 = s0 * W u_star + Phi1 g_wall w φ h_tilde d u_star)
    (hu_star_uniq : ∀ v ∈ Adm,
      s0 * W v + Phi1 g_wall w φ h_tilde d v ≤ g s0 → v = u_star)
    (h_att_near : ∀ᶠ s in 𝓝 s0, ∃ v ∈ Adm,
      torusHhalfNormSq v ≤ M ∧
      g s = s * W v + Phi1 g_wall w φ h_tilde d v) :
    HasDerivAt g (W u_star) s0 ∧
    HasDerivAt (fun L : ℝ => L ^ 2 * g L⁻¹)
      (W u_star + 2 * s0⁻¹ * Phi1 g_wall w φ h_tilde d u_star) s0⁻¹ := by
  let U : TorusL2 → ℝ := fun v => W v
  let Phi : TorusL2 → ℝ := fun v => Phi1 g_wall w φ h_tilde d v
  have hg_concave : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g := by
    refine ⟨convex_Ioi (0 : ℝ), ?_⟩
    intro s1 hs1 s2 hs2 a b ha hb hab
    have hs_pos : 0 < a * s1 + b * s2 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [show (0 : ℝ) < s2 from hs2]
      · nlinarith [show (0 : ℝ) < s1 from hs1, show (0 : ℝ) < s2 from hs2]
    apply (hg_glb (a * s1 + b * s2) hs_pos).2
    rintro _ ⟨v, hv, rfl⟩
    have h1 : g s1 ≤ s1 * U v + Phi v := (hg_glb s1 hs1).1 ⟨v, hv, rfl⟩
    have h2 : g s2 ≤ s2 * U v + Phi v := (hg_glb s2 hs2).1 ⟨v, hv, rfl⟩
    have hlin : a * (s1 * U v + Phi v) + b * (s2 * U v + Phi v) =
        (a * s1 + b * s2) * U v + Phi v := by linear_combination Phi v * hab
    simp only [smul_eq_mul]
    nlinarith
  obtain ⟨⟨Dp_neg, hDp_neg⟩, ⟨Dm_neg, hDm_neg⟩⟩ :=
    (convexOn_Ioi_one_sided_derivs_and_countable hg_concave.neg).1 s0 hs0
  have hDp : HasDerivWithinAt g (-Dp_neg) (Set.Ici s0) s0 :=
    hDp_neg.neg.congr (fun _ _ => by simp) (by simp)
  have hDm : HasDerivWithinAt g (-Dm_neg) (Set.Iic s0) s0 :=
    hDm_neg.neg.congr (fun _ _ => by simp) (by simp)
  have hg_cont : ContinuousAt g s0 := by
    have hc_u : ContinuousWithinAt g (Set.Iic s0 ∪ Set.Ici s0) s0 :=
      hDm.continuousWithinAt.union hDp.continuousWithinAt
    rw [Set.Iic_union_Ici] at hc_u
    rwa [continuousWithinAt_univ] at hc_u
  have hslope_right : ∀ s : ℝ, s0 < s → ∀ v ∈ Adm, g s = s * U v + Phi v →
      U v ≤ (g s - g s0) / (s - s0) ∧ (g s - g s0) / (s - s0) ≤ U u_star := by
    intro s hss v hv hg_s
    have hgs_le : g s ≤ s * U u_star + Phi u_star := (hg_glb s (hs0.trans hss)).1 ⟨u_star, hu_star_mem, rfl⟩
    have hgs0_le : g s0 ≤ s0 * U v + Phi v := (hg_glb s0 hs0).1 ⟨v, hv, rfl⟩
    have hpos : 0 < s - s0 := sub_pos.mpr hss
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩
  have hslope_left : ∀ s : ℝ, 0 < s → s < s0 → ∀ v ∈ Adm, g s = s * U v + Phi v →
      U u_star ≤ (g s - g s0) / (s - s0) ∧ (g s - g s0) / (s - s0) ≤ U v := by
    intro s hs hss v hv hg_s
    have hgs_le : g s ≤ s * U u_star + Phi u_star := (hg_glb s hs).1 ⟨u_star, hu_star_mem, rfl⟩
    have hgs0_le : g s0 ≤ s0 * U v + Phi v := (hg_glb s0 hs0).1 ⟨v, hv, rfl⟩
    have hneg : s - s0 < 0 := sub_neg.mpr hss
    exact ⟨(le_div_iff_of_neg hneg).mpr (by linarith), (div_le_iff_of_neg hneg).mpr (by linarith)⟩
  have hsubseq_U_lim : ∀ (sn : ℕ → ℝ) (vn : ℕ → TorusL2),
      Tendsto sn atTop (𝓝 s0) → (∀ n, 0 < sn n) → (∀ n, vn n ∈ Adm) →
      (∀ n, torusHhalfNormSq (vn n) ≤ M) → (∀ n, g (sn n) = sn n * U (vn n) + Phi (vn n)) →
      ∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧
        Tendsto (fun k => U (vn (φ_sub k))) atTop (𝓝 (U u_star)) := by
    intro sn vn hsn_lim _ hvn_mem hvn_bdd hvn_min
    have hC0 := ctrl.upper_nonneg
    have hU_bdd : ∀ n, 0 ≤ U (vn n) ∧ U (vn n) ≤ C * M := fun n =>
      ⟨ctrl.nonneg _, ctrl.upper _ (hAdm_sub _ (hvn_mem n)).2.1 (hvn_bdd n)⟩
    have hseq_lim : Tendsto (fun n => s0 * U (vn n) + Phi (vn n)) atTop (𝓝 (g s0)) := by
      have h1 := hg_cont.tendsto.comp hsn_lim
      have h2 : Tendsto (fun n => (s0 - sn n) * U (vn n)) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hC : 0 < C * M + 1 := by positivity
        filter_upwards [(Metric.tendsto_nhds.mp hsn_lim) (ε / (C * M + 1)) (div_pos hε hC)] with n hn
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (hU_bdd n).1]
        have hsn_dist : |s0 - sn n| < ε / (C * M + 1) := by
          rw [abs_sub_comm]; simpa [Real.dist_eq] using hn
        calc |s0 - sn n| * U (vn n) ≤ |s0 - sn n| * (C * M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [(hU_bdd n).2]) (abs_nonneg _)
          _ < (ε / (C * M + 1)) * (C * M + 1) := mul_lt_mul_of_pos_right hsn_dist hC
          _ = ε := div_mul_cancel₀ ε hC.ne'
      have hadd := h1.add h2
      rw [add_zero] at hadd
      exact hadd.congr fun n => by dsimp only [Function.comp_def]; rw [hvn_min n]; ring
    obtain ⟨v_star, φ_sub, hφ_mono, hL2, h_ae, hsumm_star, _, hsU_lsc⟩ :=
      ctrl.compact hs0 hM vn (fun n => (hAdm_sub _ (hvn_mem n)).2.1) hvn_bdd
    have hFatou := Phi1ENN_lsc_of_ae_tendsto (w := w) (d := d) hcont hwall hh_meas h_ae
    have hsub_lim : Tendsto (fun k => s0 * U (vn (φ_sub k)) + Phi (vn (φ_sub k))) atTop (𝓝 (g s0)) :=
      hseq_lim.comp hφ_mono.tendsto_atTop
    have hPhi_le : ∀ᶠ k in atTop, Phi (vn (φ_sub k)) + w ≤ g s0 + w + 1 := by
      filter_upwards [hsub_lim.eventually (eventually_lt_nhds (show g s0 < g s0 + 1 by linarith))] with k hk
      nlinarith [(hU_bdd (φ_sub k)).1, hs0]
    have hPhiENN_eq : ∀ n, Phi1ENN g_wall w φ h_tilde d (vn n) = ENNReal.ofReal (Phi (vn n) + w) := fun n => by
      unfold Phi Phi1; rw [sub_add_cancel, ENNReal.ofReal_toReal (hAdm_sub _ (hvn_mem n)).2.2.ne]
    have hFstar_fin : Phi1ENN g_wall w φ h_tilde d v_star < ⊤ := by
      refine lt_of_le_of_lt hFatou ?_
      refine lt_of_le_of_lt (Filter.liminf_le_of_frequently_le' (x := ENNReal.ofReal (g s0 + w + 1)) ?_)
        ENNReal.ofReal_lt_top
      exact hPhi_le.frequently.mono fun k hk => by rw [hPhiENN_eq (φ_sub k)]; exact ENNReal.ofReal_le_ofReal hk
    have hv_star_mem : v_star ∈ Adm :=
      hAdm_closed (fun k => vn (φ_sub k)) v_star (fun k => hvn_mem (φ_sub k)) hL2 h_ae hsumm_star hFstar_fin
    have hPhi_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k => Phi (vn (φ_sub k))) :=
      ⟨-w, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => Phi1_ge_neg_w _ _ _ _ _ _)⟩
    have hPhi_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k => Phi (vn (φ_sub k))) :=
      ⟨g s0 + 1, Filter.eventually_map.mpr (hPhi_le.mono fun k hk => by linarith)⟩
    have hPhi_lsc : Phi v_star ≤ liminf (fun k => Phi (vn (φ_sub k))) atTop := by
      by_contra hlt; push Not at hlt
      set c := (liminf (fun k => Phi (vn (φ_sub k))) atTop + Phi v_star) / 2
      have hlim_ge : -w ≤ liminf (fun k => Phi (vn (φ_sub k))) atTop :=
        Filter.le_liminf_of_le hPhi_bdd_above.isCoboundedUnder_ge
          (Filter.Eventually.of_forall fun k => Phi1_ge_neg_w _ _ _ _ _ _)
      have hc1 : liminf (fun k => Phi (vn (φ_sub k))) atTop < c := by unfold c; linarith
      have hc2 : c < Phi v_star := by unfold c; linarith
      have hc_pos : 0 < c + w := by linarith
      have hfreq : ∃ᶠ k in atTop, Phi (vn (φ_sub k)) < c :=
        Filter.frequently_lt_of_liminf_lt hPhi_bdd_above.isCoboundedUnder_ge hc1
      have hlim_le : liminf (fun k => Phi1ENN g_wall w φ h_tilde d (vn (φ_sub k))) atTop ≤
          ENNReal.ofReal (c + w) :=
        Filter.liminf_le_of_frequently_le' (hfreq.mono fun k hk => by
          rw [hPhiENN_eq (φ_sub k)]; exact ENNReal.ofReal_le_ofReal (by linarith))
      have hstar_le : ENNReal.ofReal (Phi v_star + w) ≤ ENNReal.ofReal (c + w) := by
        have hstar_eq : Phi1ENN g_wall w φ h_tilde d v_star = ENNReal.ofReal (Phi v_star + w) := by
          unfold Phi Phi1; rw [sub_add_cancel, ENNReal.ofReal_toReal hFstar_fin.ne]
        rw [← hstar_eq]; exact hFatou.trans hlim_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff hc_pos.le).mp hstar_le
      linarith
    have hU_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k => U (vn (φ_sub k))) :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => (hU_bdd (φ_sub k)).1)⟩
    have hU_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k => U (vn (φ_sub k))) :=
      ⟨C * M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => (hU_bdd (φ_sub k)).2)⟩
    have hsum_lsc : s0 * U v_star + Phi v_star ≤ g s0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev1 : ∀ᶠ k in atTop, liminf (fun k => s0 * U (vn (φ_sub k))) atTop - ε / 2 < s0 * U (vn (φ_sub k)) :=
        Filter.eventually_lt_of_lt_liminf (by linarith)
          ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => mul_nonneg hs0.le (hU_bdd (φ_sub k)).1)⟩
      have hev2 : ∀ᶠ k in atTop, liminf (fun k => Phi (vn (φ_sub k))) atTop - ε / 2 < Phi (vn (φ_sub k)) :=
        Filter.eventually_lt_of_lt_liminf (by linarith) hPhi_bdd_below
      have hle_lim :
          (liminf (fun k => s0 * U (vn (φ_sub k))) atTop - ε / 2) +
          (liminf (fun k => Phi (vn (φ_sub k))) atTop - ε / 2) ≤ g s0 := by
        refine ge_of_tendsto hsub_lim ?_
        filter_upwards [hev1, hev2] with k hk1 hk2; linarith
      linarith
    have hv_eq : v_star = u_star := hu_star_uniq v_star hv_star_mem hsum_lsc
    rw [hv_eq] at hsU_lsc hPhi_lsc
    have hU_lsc : U u_star ≤ liminf (fun k => U (vn (φ_sub k))) atTop := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev : ∀ᶠ k in atTop, s0 * U u_star - s0 * ε < s0 * U (vn (φ_sub k)) :=
        Filter.eventually_lt_of_lt_liminf (by nlinarith)
          ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => mul_nonneg hs0.le (hU_bdd (φ_sub k)).1)⟩
      have hle_ev : ∀ᶠ k in atTop, U u_star - ε ≤ U (vn (φ_sub k)) :=
        hev.mono fun k hk => le_of_mul_le_mul_left (by linarith) hs0
      linarith [Filter.le_liminf_of_le hU_bdd_above.isCoboundedUnder_ge hle_ev]
    have hU_limsup : limsup (fun k => U (vn (φ_sub k))) atTop ≤ U u_star := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hs0ε : 0 < s0 * ε / 2 := by positivity
      have hev1 : ∀ᶠ k in atTop, s0 * U (vn (φ_sub k)) + Phi (vn (φ_sub k)) < g s0 + s0 * ε / 2 :=
        hsub_lim.eventually (eventually_lt_nhds (by linarith))
      have hev2 : ∀ᶠ k in atTop, Phi u_star - s0 * ε / 2 < Phi (vn (φ_sub k)) :=
        Filter.eventually_lt_of_lt_liminf (by linarith [hPhi_lsc]) hPhi_bdd_below
      refine Filter.limsup_le_of_le hU_bdd_below.isCoboundedUnder_le ?_
      filter_upwards [hev1, hev2] with k hk1 hk2
      exact le_of_mul_le_mul_left (by linarith [hu_star_min]) hs0
    exact ⟨φ_sub, hφ_mono, tendsto_of_le_liminf_of_limsup_le hU_lsc hU_limsup hU_bdd_above hU_bdd_below⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h_att_near
  let sR : ℕ → ℝ := fun n => s0 + δ / (2 * ((n : ℝ) + 1))
  have hsR_gt : ∀ n, s0 < sR n := fun n => by dsimp only [sR]; linarith [show 0 < δ / (2 * ((n : ℝ) + 1)) by positivity]
  have hsR_near : ∀ n, dist (sR n) s0 < δ := fun n => by
    dsimp only [sR]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsR_lim : Tendsto sR atTop (𝓝 s0) := by
    have h0 : Tendsto (fun n : ℕ => δ / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul := hinv.const_mul (δ / 2)
      rw [mul_zero] at hmul
      exact hmul.congr fun n => by field_simp
    simpa using tendsto_const_nhds.add h0
  choose vR hvR_mem hvR_bdd hvR_min using fun n => hδ (hsR_near n)
  obtain ⟨φR, hφR_mono, hUR_lim⟩ :=
    hsubseq_U_lim sR vR hsR_lim (fun n => hs0.trans (hsR_gt n)) hvR_mem hvR_bdd hvR_min
  have hDp_eq : -Dp_neg = U u_star := by
    have hslope_lim : Tendsto (fun k => (g (sR (φR k)) - g s0) / (sR (φR k) - s0)) atTop (𝓝 (-Dp_neg)) := by
      have hcomp : Tendsto (fun k => sR (φR k)) atTop (𝓝[Set.Ici s0 \ {s0}] s0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hsR_lim.comp hφR_mono.tendsto_atTop,
          Eventually.of_forall fun k => ⟨(hsR_gt (φR k)).le, (hsR_gt (φR k)).ne'⟩⟩
      refine ((hasDerivWithinAt_iff_tendsto_slope.mp hDp).comp hcomp).congr fun k => by
        simp [Function.comp, slope_def_field]
    have h1 := le_of_tendsto_of_tendsto hUR_lim hslope_lim (Eventually.of_forall fun k =>
      (hslope_right _ (hsR_gt (φR k)) _ (hvR_mem (φR k)) (hvR_min (φR k))).1)
    have h2 := le_of_tendsto hslope_lim (Eventually.of_forall fun k =>
      (hslope_right _ (hsR_gt (φR k)) _ (hvR_mem (φR k)) (hvR_min (φR k))).2)
    linarith
  set η := min δ s0
  have hη_pos : 0 < η := lt_min hδ_pos hs0
  let sL : ℕ → ℝ := fun n => s0 - η / (2 * ((n : ℝ) + 1))
  have hsL_lt : ∀ n, sL n < s0 := fun n => by dsimp only [sL]; linarith [show 0 < η / (2 * ((n : ℝ) + 1)) by positivity]
  have hsL_pos : ∀ n, 0 < sL n := fun n => by
    dsimp only [sL]
    linarith [div_lt_self hη_pos (show (1 : ℝ) < 2 * ((n : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) n]),
      min_le_right δ s0]
  have hsL_near : ∀ n, dist (sL n) s0 < δ := fun n => by
    dsimp only [sL]; rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    exact lt_of_lt_of_le (div_lt_self hη_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])) (min_le_left δ s0)
  have hsL_lim : Tendsto sL atTop (𝓝 s0) := by
    have h0 : Tendsto (fun n : ℕ => η / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul := hinv.const_mul (η / 2)
      rw [mul_zero] at hmul
      exact hmul.congr fun n => by field_simp
    simpa using tendsto_const_nhds.sub h0
  choose vL hvL_mem hvL_bdd hvL_min using fun n => hδ (hsL_near n)
  obtain ⟨φL, hφL_mono, hUL_lim⟩ :=
    hsubseq_U_lim sL vL hsL_lim hsL_pos hvL_mem hvL_bdd hvL_min
  have hDm_eq : -Dm_neg = U u_star := by
    have hslope_lim : Tendsto (fun k => (g (sL (φL k)) - g s0) / (sL (φL k) - s0)) atTop (𝓝 (-Dm_neg)) := by
      have hcomp : Tendsto (fun k => sL (φL k)) atTop (𝓝[Set.Iic s0 \ {s0}] s0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hsL_lim.comp hφL_mono.tendsto_atTop,
          Eventually.of_forall fun k => ⟨(hsL_lt (φL k)).le, (hsL_lt (φL k)).ne⟩⟩
      refine ((hasDerivWithinAt_iff_tendsto_slope.mp hDm).comp hcomp).congr fun k => by
        simp [Function.comp, slope_def_field]
    have h1 := ge_of_tendsto hslope_lim (Eventually.of_forall fun k =>
      (hslope_left _ (hsL_pos (φL k)) (hsL_lt (φL k)) _ (hvL_mem (φL k)) (hvL_min (φL k))).1)
    have h2 := le_of_tendsto_of_tendsto hslope_lim hUL_lim (Eventually.of_forall fun k =>
      (hslope_left _ (hsL_pos (φL k)) (hsL_lt (φL k)) _ (hvL_mem (φL k)) (hvL_min (φL k))).2)
    linarith
  have hg_deriv : HasDerivAt g (U u_star) s0 := by
    rw [hDp_eq] at hDp; rw [hDm_eq] at hDm
    have huniv : HasDerivWithinAt g (U u_star) Set.univ s0 := by
      rw [← Set.Iic_union_Ici (a := s0)]; exact hDm.union hDp
    exact hasDerivWithinAt_univ.mp huniv
  refine ⟨hg_deriv, ?_⟩
  have hinv_d : HasDerivAt (fun L : ℝ => L⁻¹) (-(s0⁻¹ ^ 2)⁻¹) s0⁻¹ := by
    simpa [inv_pow] using hasDerivAt_inv (inv_ne_zero hs0.ne')
  have hg_inv : HasDerivAt (fun L : ℝ => g L⁻¹) (U u_star * -(s0 ^ 2)) s0⁻¹ := by
    have hc := HasDerivAt.comp (h := fun L : ℝ => L⁻¹) (h₂ := g) s0⁻¹ (by simpa [inv_inv] using hg_deriv) hinv_d
    have hrew : U u_star * -(s0⁻¹ ^ 2)⁻¹ = U u_star * -(s0 ^ 2) := by rw [inv_pow, inv_inv]
    rwa [← hrew]
  have hsq : HasDerivAt (fun L : ℝ => L ^ 2) (2 * s0⁻¹) s0⁻¹ := by
    simpa [pow_one] using hasDerivAt_pow 2 s0⁻¹
  convert hsq.mul hg_inv using 1
  rw [inv_inv, hu_star_min]
  field_simp [hs0.ne']
  ring

/-- General real periodic attainment from any uniformly $H^{1/2}$-bounded minimizing sequence. -/
theorem periodic_attainment_of_bounded {E s w M : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ} {d : ℝ} {Adm : Set TorusL2}
    (hE : 0 < E) (hs : 0 < s) (hM : 0 ≤ M)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hh_meas : Measurable h_tilde)
    (hAdm_sub : ∀ u ∈ Adm, IsRealTorus u ∧ InHhalfTorus u ∧ Phi1ENN g_wall w φ h_tilde d u < ⊤)
    (hAdm_closed : ∀ (u : ℕ → TorusL2) (u_star : TorusL2),
      (∀ k, u k ∈ Adm) → Tendsto u atTop (𝓝 u_star) →
      (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u k : Torus2 → ℂ) x) atTop (𝓝 ((u_star : Torus2 → ℂ) x))) →
      InHhalfTorus u_star → Phi1ENN g_wall w φ h_tilde d u_star < ⊤ → u_star ∈ Adm)
    (u_seq : ℕ → TorusL2) (hu_mem : ∀ n, u_seq n ∈ Adm)
    (hu_bdd : ∀ n, torusHhalfNormSq (u_seq n) ≤ M)
    (g_inf : ℝ)
    (hmin : Tendsto (fun n => s * U_el_torusL2 E (u_seq n) + Phi1 g_wall w φ h_tilde d (u_seq n))
      atTop (𝓝 g_inf)) :
    ∃ u_star ∈ Adm,
      torusHhalfNormSq u_star ≤ M ∧
      s * U_el_torusL2 E u_star + Phi1 g_wall w φ h_tilde d u_star ≤ g_inf := by
  exact weighted_periodic_attainment_of_bounded (torusElasticControl_iso hE) hE hs hM hcont hwall
    hh_meas hAdm_sub hAdm_closed u_seq hu_mem hu_bdd g_inf hmin

/-- General real uniqueness-implies-differentiability for Theorem 1(d) (handles both
`AdmPrescribed` and `AdmFree` with extended-real walls, discharging M2, M3, M4). -/
theorem periodic_unique_minimizer_diff {E s0 w M : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ} {d : ℝ} {Adm : Set TorusL2}
    (hE : 0 < E) (hs0 : 0 < s0) (hM : 0 ≤ M)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hh_meas : Measurable h_tilde)
    (hAdm_sub : ∀ u ∈ Adm, IsRealTorus u ∧ InHhalfTorus u ∧ Phi1ENN g_wall w φ h_tilde d u < ⊤)
    (hAdm_closed : ∀ (u : ℕ → TorusL2) (u_star : TorusL2),
      (∀ k, u k ∈ Adm) → Tendsto u atTop (𝓝 u_star) →
      (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u k : Torus2 → ℂ) x) atTop (𝓝 ((u_star : Torus2 → ℂ) x))) →
      InHhalfTorus u_star → Phi1ENN g_wall w φ h_tilde d u_star < ⊤ → u_star ∈ Adm)
    (g : ℝ → ℝ)
    (hg_glb : ∀ s : ℝ, 0 < s →
      IsGLB ((fun v : TorusL2 => s * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v) '' Adm) (g s))
    (u_star : TorusL2) (hu_star_mem : u_star ∈ Adm)
    (hu_star_min : g s0 = s0 * U_el_torusL2 E u_star + Phi1 g_wall w φ h_tilde d u_star)
    (hu_star_uniq : ∀ v ∈ Adm,
      s0 * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v ≤ g s0 → v = u_star)
    (h_att_near : ∀ᶠ s in 𝓝 s0, ∃ v ∈ Adm,
      torusHhalfNormSq v ≤ M ∧
      g s = s * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v) :
    HasDerivAt g (U_el_torusL2 E u_star) s0 ∧
    HasDerivAt (fun L : ℝ => L ^ 2 * g L⁻¹)
      (U_el_torusL2 E u_star + 2 * s0⁻¹ * Phi1 g_wall w φ h_tilde d u_star) s0⁻¹ := by
  exact weighted_periodic_unique_minimizer_diff (torusElasticControl_iso hE) hE hs0 hM hcont
    hwall hh_meas hAdm_sub hAdm_closed g hg_glb u_star hu_star_mem hu_star_min hu_star_uniq h_att_near

namespace Paper

/-- Prescribed-mean attainment and differentiability for a controlled spectral energy. -/
theorem weighted_1d_prescribed_mean {E w d ubar : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ}
    {C : ℝ} {W : TorusL2 → ℝ} (ctrl : TorusElasticControl E C W)
    (hE : 0 < E)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hh_meas : Measurable h_tilde)
    (hh_L2 : MemLp h_tilde 2 (volume : Measure Torus2))
    (hh_Hhalf : InHhalfTorus (realToTorusL2 hh_L2))
    (hclear : g_wall < ((ubar + (∫ x : Torus2, h_tilde x) - d) : EReal)) :
    let Adm := AdmPrescribed g_wall w φ h_tilde d ubar
    let g := fun s : ℝ => sInf ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm)
    let PiStar := fun L : ℝ => L ^ 2 * g L⁻¹
    Adm.Nonempty ∧
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g ∧
    (∀ s : ℝ, 0 < s →
      (∃ Dp : ℝ, HasDerivWithinAt g Dp (Set.Ici s) s) ∧
      (∃ Dm : ℝ, HasDerivWithinAt g Dm (Set.Iic s) s)) ∧
    {s ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ g s}.Countable ∧
    (∀ L : ℝ, 0 < L → ∃ u_L ∈ Adm,
      g L⁻¹ = L⁻¹ * W u_L + Phi1 g_wall w φ h_tilde d u_L ∧
      ((∀ v ∈ Adm, L⁻¹ * W v + Phi1 g_wall w φ h_tilde d v ≤ g L⁻¹ → v = u_L) →
        HasDerivAt PiStar (W u_L + 2 * L * Phi1 g_wall w φ h_tilde d u_L) L)) := by
  intro Adm g PiStar
  let u₀ := torusConst (ubar + ∫ x : Torus2, h_tilde x) - realToTorusL2 hh_L2
  have hu₀ : u₀ ∈ Adm := admPrescribed_nonempty hh_L2 hh_Hhalf hclear
  have hAdm_sub : ∀ u ∈ Adm, IsRealTorus u ∧ InHhalfTorus u ∧ Phi1ENN g_wall w φ h_tilde d u < ⊤ :=
    fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.2⟩
  have hAdm_closed : ∀ (u : ℕ → TorusL2) (u_star : TorusL2),
      (∀ k, u k ∈ Adm) → Tendsto u atTop (𝓝 u_star) →
      (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u k : Torus2 → ℂ) x) atTop (𝓝 ((u_star : Torus2 → ℂ) x))) →
      InHhalfTorus u_star → Phi1ENN g_wall w φ h_tilde d u_star < ⊤ → u_star ∈ Adm := by
    intro u u_star hu hL2 h_ae hhh hfin
    refine ⟨isRealTorus_of_ae_tendsto (fun k => (hu k).1) h_ae, hhh, ?_, hfin⟩
    have hmean := torusMean_tendsto_of_L2 hL2
    have hconst : Tendsto (fun _ : ℕ => ubar) atTop (𝓝 (torusMean u_star)) :=
      hmean.congr fun k => (hu k).2.2.1
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  have hglb : ∀ s : ℝ, 0 < s →
      IsGLB ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm) (g s) := by
    intro s hs
    have hne : ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm).Nonempty :=
      ⟨_, ⟨u₀, hu₀, rfl⟩⟩
    have hbdd : BddBelow ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm) := by
      refine ⟨-w, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      have hU0 : 0 ≤ W v :=
        ctrl.nonneg _
      linarith [Phi1_ge_neg_w g_wall w φ h_tilde d v, mul_nonneg hs.le hU0]
    exact isGLB_csInf hne hbdd
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g := by
    refine ⟨convex_Ioi (0 : ℝ), ?_⟩
    intro s1 hs1 s2 hs2 a b ha hb hab
    have hs_pos : 0 < a * s1 + b * s2 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [show (0 : ℝ) < s2 from hs2]
      · nlinarith [show (0 : ℝ) < s1 from hs1, show (0 : ℝ) < s2 from hs2]
    apply (hglb (a * s1 + b * s2) hs_pos).2
    rintro _ ⟨v, hv, rfl⟩
    have h1 := (hglb s1 hs1).1 ⟨v, hv, rfl⟩
    have h2 := (hglb s2 hs2).1 ⟨v, hv, rfl⟩
    have hlin : a * (s1 * W v + Phi1 g_wall w φ h_tilde d v) +
        b * (s2 * W v + Phi1 g_wall w φ h_tilde d v) =
        (a * s1 + b * s2) * W v + Phi1 g_wall w φ h_tilde d v := by
      linear_combination Phi1 g_wall w φ h_tilde d v * hab
    simp only [smul_eq_mul]
    nlinarith
  -- Attainment at any s > 0 with explicit H^{1/2} bound M(s)
  have hatt : ∀ s : ℝ, 0 < s →
      ∃ u_s ∈ Adm,
        torusHhalfNormSq u_s ≤
          ubar ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) *
            ((s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1) / s) ∧
        g s = s * W u_s + Phi1 g_wall w φ h_tilde d u_s := by
    intro s hs
    have hU0_nonneg : 0 ≤ W u₀ :=
      ctrl.nonneg _
    have hC0 : 0 ≤ s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1 := by
      linarith [Phi1_ge_neg_w g_wall w φ h_tilde d u₀, mul_nonneg hs.le hU0_nonneg]
    set M := ubar ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) *
        ((s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1) / s)
    have hM_nonneg : 0 ≤ M := by positivity
    have hex : ∀ n : ℕ, ∃ v ∈ Adm,
        s * W v + Phi1 g_wall w φ h_tilde d v < g s + 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt := exists_lt_of_csInf_lt
        (s := (fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm)
        ⟨_, ⟨u₀, hu₀, rfl⟩⟩
        (show g s < g s + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      obtain ⟨_, ⟨v, hv, rfl⟩, hle⟩ := hlt
      exact ⟨v, hv, hle⟩
    choose un hun_mem hun_lt using hex
    have hun_bdd : ∀ n, torusHhalfNormSq (un n) ≤ M := fun n => by
      have hg_le : g s ≤ s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ :=
        (hglb s hs).1 ⟨u₀, hu₀, rfl⟩
      have hinv1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hsU_le : s * W (un n) ≤
          s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1 := by
        linarith [hun_lt n, Phi1_ge_neg_w g_wall w φ h_tilde d (un n)]
      have hU_le : W (un n) ≤
          (s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1) / s :=
        (le_div_iff₀ hs).mpr (by linarith)
      have hH := ctrl.norm_bound hE (hun_mem n).1 (hun_mem n).2.1
      rw [(hun_mem n).2.2.1] at hH
      calc torusHhalfNormSq (un n)
          ≤ ubar ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) * W (un n) := hH
        _ ≤ M := by
            unfold M
            gcongr
    have hun_lim : Tendsto (fun n => s * W (un n) + Phi1 g_wall w φ h_tilde d (un n))
        atTop (𝓝 (g s)) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
          fun n => (one_div _).symm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [add_zero] using tendsto_const_nhds.add hinv)
        (fun n => (hglb s hs).1 ⟨un n, hun_mem n, rfl⟩)
        (fun n => (hun_lt n).le)
    obtain ⟨u_s, hu_s_mem, hu_s_bdd, hu_s_le⟩ :=
      weighted_periodic_attainment_of_bounded ctrl hE hs hM_nonneg hcont hwall hh_meas hAdm_sub hAdm_closed
        un hun_mem hun_bdd (g s) hun_lim
    exact ⟨u_s, hu_s_mem, hu_s_bdd, le_antisymm ((hglb s hs).1 ⟨u_s, hu_s_mem, rfl⟩) hu_s_le⟩
  have hconv_deriv := convexOn_Ioi_one_sided_derivs_and_countable hconc.neg
  have h1side : ∀ s : ℝ, 0 < s →
      (∃ Dp : ℝ, HasDerivWithinAt g Dp (Set.Ici s) s) ∧
      (∃ Dm : ℝ, HasDerivWithinAt g Dm (Set.Iic s) s) := fun s hs => by
    obtain ⟨⟨Dp, hDp⟩, ⟨Dm, hDm⟩⟩ := hconv_deriv.1 s hs
    exact ⟨⟨-Dp, hDp.neg.congr (fun _ _ => by simp) (by simp)⟩,
           ⟨-Dm, hDm.neg.congr (fun _ _ => by simp) (by simp)⟩⟩
  have hcount : {s ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ g s}.Countable := by
    have hsub : {s ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ g s} ⊆
        {s ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ (-g) s} := fun s ⟨hs, hnd⟩ =>
      ⟨hs, fun hd => hnd (by simpa using hd.neg)⟩
    exact hconv_deriv.2.mono hsub
  refine ⟨⟨u₀, hu₀⟩, hconc, h1side, hcount, fun L hL => ?_⟩
  set s0 := L⁻¹
  have hs0 : 0 < s0 := inv_pos.mpr hL
  obtain ⟨u_L, hu_L_mem, _, hu_L_min⟩ := hatt s0 hs0
  refine ⟨u_L, hu_L_mem, hu_L_min, fun huniq => ?_⟩
  -- Uniform H^{1/2} bound on [s0/2, 2*s0] for periodic_unique_minimizer_diff
  have hU0_nonneg : 0 ≤ W u₀ :=
    ctrl.nonneg _
  set M_near := ubar ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) *
      ((2 * s0 * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1) / (s0 / 2))
  have hM_near_nonneg : 0 ≤ M_near := by
    have : 0 ≤ 2 * s0 * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1 := by
      linarith [Phi1_ge_neg_w g_wall w φ h_tilde d u₀, mul_nonneg (by positivity : 0 ≤ 2 * s0) hU0_nonneg]
    positivity
  have hatt_near : ∀ᶠ s in 𝓝 s0, ∃ v ∈ Adm,
      torusHhalfNormSq v ≤ M_near ∧
      g s = s * W v + Phi1 g_wall w φ h_tilde d v := by
    filter_upwards [Ioo_mem_nhds (half_lt_self hs0) (lt_mul_of_one_lt_left hs0 one_lt_two)] with s hs
    have hs_pos : 0 < s := lt_trans (half_pos hs0) hs.1
    obtain ⟨v, hv_mem, hv_bdd, hv_min⟩ := hatt s hs_pos
    refine ⟨v, hv_mem, hv_bdd.trans ?_, hv_min⟩
    unfold M_near
    have hnum_le : s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1 ≤
        2 * s0 * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1 := by
      nlinarith [hs.2]
    have hnum_nn : 0 ≤ s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1 := by
      linarith [Phi1_ge_neg_w g_wall w φ h_tilde d u₀, mul_nonneg hs_pos.le hU0_nonneg]
    have hdiv_le : (s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1) / s ≤
        (2 * s0 * W u₀ + Phi1 g_wall w φ h_tilde d u₀ + w + 1) / (s0 / 2) :=
      div_le_div₀ (by linarith) hnum_le (half_pos hs0) hs.1.le
    gcongr
  have hdiff := (weighted_periodic_unique_minimizer_diff ctrl hE hs0 hM_near_nonneg hcont hwall hh_meas
    hAdm_sub hAdm_closed g hglb u_L hu_L_mem hu_L_min huniq hatt_near).2
  simpa [s0, inv_inv, PiStar] using hdiff

/-- Free-mean attainment and differentiability at strictly negative energy. -/
theorem weighted_1d_unconstrained_mean {E w d L0 H_max : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ}
    {C : ℝ} {W : TorusL2 → ℝ} (ctrl : TorusElasticControl E C W)
    (hE : 0 < E) (hL0 : 0 < L0) (hH : 0 ≤ H_max)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hlim_top : Tendsto φ atTop (𝓝 0))
    (hh_meas : Measurable h_tilde)
    (hh_bdd : ∀ x : Torus2, |h_tilde x| ≤ H_max)
    (hneg : ∃ u₀ ∈ AdmFree g_wall w φ h_tilde d,
      L0⁻¹ * W u₀ + Phi1 g_wall w φ h_tilde d u₀ < 0) :
    let Adm := AdmFree g_wall w φ h_tilde d
    let g := fun s : ℝ => sInf ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm)
    let PiStar := fun L : ℝ => L ^ 2 * g L⁻¹
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g ∧
    ∃ u_L ∈ Adm,
      g L0⁻¹ = L0⁻¹ * W u_L + Phi1 g_wall w φ h_tilde d u_L ∧
      ((∀ v ∈ Adm, L0⁻¹ * W v + Phi1 g_wall w φ h_tilde d v ≤ g L0⁻¹ → v = u_L) →
        HasDerivAt PiStar (W u_L + 2 * L0 * Phi1 g_wall w φ h_tilde d u_L) L0) := by
  intro Adm g PiStar
  obtain ⟨u₀, hu₀, hu₀_neg⟩ := hneg
  set s0 := L0⁻¹
  have hs0 : 0 < s0 := inv_pos.mpr hL0
  have hAdm_sub : ∀ u ∈ Adm, IsRealTorus u ∧ InHhalfTorus u ∧ Phi1ENN g_wall w φ h_tilde d u < ⊤ :=
    fun _ hu => hu
  have hAdm_closed : ∀ (u : ℕ → TorusL2) (u_star : TorusL2),
      (∀ k, u k ∈ Adm) → Tendsto u atTop (𝓝 u_star) →
      (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u k : Torus2 → ℂ) x) atTop (𝓝 ((u_star : Torus2 → ℂ) x))) →
      InHhalfTorus u_star → Phi1ENN g_wall w φ h_tilde d u_star < ⊤ → u_star ∈ Adm :=
    fun _ _ hu _ h_ae hhh hfin => ⟨isRealTorus_of_ae_tendsto (fun k => (hu k).1) h_ae, hhh, hfin⟩
  have hglb : ∀ s : ℝ, 0 < s →
      IsGLB ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm) (g s) := by
    intro s hs
    have hne : ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm).Nonempty :=
      ⟨_, ⟨u₀, hu₀, rfl⟩⟩
    have hbdd : BddBelow ((fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm) := by
      refine ⟨-w, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      have hU0 : 0 ≤ W v :=
        ctrl.nonneg _
      linarith [Phi1_ge_neg_w g_wall w φ h_tilde d v, mul_nonneg hs.le hU0]
    exact isGLB_csInf hne hbdd
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g := by
    refine ⟨convex_Ioi (0 : ℝ), ?_⟩
    intro s1 hs1 s2 hs2 a b ha hb hab
    have hs_pos : 0 < a * s1 + b * s2 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [show (0 : ℝ) < s2 from hs2]
      · nlinarith [show (0 : ℝ) < s1 from hs1, show (0 : ℝ) < s2 from hs2]
    apply (hglb (a * s1 + b * s2) hs_pos).2
    rintro _ ⟨v, hv, rfl⟩
    have h1 := (hglb s1 hs1).1 ⟨v, hv, rfl⟩
    have h2 := (hglb s2 hs2).1 ⟨v, hv, rfl⟩
    have hlin : a * (s1 * W v + Phi1 g_wall w φ h_tilde d v) +
        b * (s2 * W v + Phi1 g_wall w φ h_tilde d v) =
        (a * s1 + b * s2) * W v + Phi1 g_wall w φ h_tilde d v := by
      linear_combination Phi1 g_wall w φ h_tilde d v * hab
    simp only [smul_eq_mul]
    nlinarith
  -- Choose η > 0 and neighborhood [s0/2, s_hi] on which g(s) ≤ -2η < 0
  set E0 := s0 * W u₀ + Phi1 g_wall w φ h_tilde d u₀
  have hE0_neg : E0 < 0 := hu₀_neg
  have hnegE0 : 0 < -E0 := neg_pos.mpr hE0_neg
  set η := (-E0) / 4
  have hη : 0 < η := by unfold η; linarith
  have hU0_nonneg : 0 ≤ W u₀ :=
    ctrl.nonneg _
  set δ_s := min (s0 / 2) ((-E0) / (2 * (W u₀ + 1)))
  have hδ_pos : 0 < δ_s := lt_min (half_pos hs0) (by positivity)
  have hg_neg_near : ∀ s : ℝ, s0 - δ_s ≤ s → s ≤ s0 + δ_s → g s ≤ -2 * η := by
    intro s hs_lo hs_hi
    have hs_pos : 0 < s := by linarith [min_le_left (s0 / 2) ((-E0) / (2 * (W u₀ + 1)))]
    have h1 : g s ≤ s * W u₀ + Phi1 g_wall w φ h_tilde d u₀ :=
      (hglb s hs_pos).1 ⟨u₀, hu₀, rfl⟩
    have h2 : (s - s0) * W u₀ ≤ (-E0) / 2 := by
      have hd : s - s0 ≤ (-E0) / (2 * (W u₀ + 1)) :=
        le_trans (by linarith) (min_le_right _ _)
      have hmul : (s - s0) * W u₀ ≤
          ((-E0) / (2 * (W u₀ + 1))) * (W u₀ + 1) := by
        by_cases hpos : 0 ≤ s - s0
        · exact mul_le_mul hd (by linarith) hU0_nonneg (by positivity)
        · have hle0 : (s - s0) * W u₀ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hU0_nonneg
          exact hle0.trans (by positivity)
      have hsimp : ((-E0) / (2 * (W u₀ + 1))) * (W u₀ + 1) = (-E0) / 2 := by
        field_simp [show W u₀ + 1 ≠ 0 by positivity]
      linarith
    have hE0_def : E0 = s0 * W u₀ + Phi1 g_wall w φ h_tilde d u₀ := rfl
    have hη_def : η = (-E0) / 4 := rfl
    linarith
  -- Apply mean-escape exclusion on s ≥ s0 / 2 with threshold -η
  obtain ⟨B, hB_nonneg, hB_bound⟩ :=
    torusMean_abs_le_of_energy_neg (w := w) (d := d) hE (half_pos hs0) hη hH hwall hlim_top hh_bdd
  set M_unif := B ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) * ((max w 0) / (s0 / 2))
  have hM_nonneg : 0 ≤ M_unif := by positivity
  -- Attainment at EVERY s ∈ [s0 - δ_s, s0 + δ_s] with uniform H^{1/2} bound M_unif!
  have hatt_on : ∀ s : ℝ, s0 - δ_s ≤ s → s ≤ s0 + δ_s →
      ∃ v ∈ Adm, torusHhalfNormSq v ≤ M_unif ∧
        g s = s * W v + Phi1 g_wall w φ h_tilde d v := by
    intro s hs_lo hs_hi
    have hs_ge : s0 / 2 ≤ s := by
      linarith [min_le_left (s0 / 2) ((-E0) / (2 * (W u₀ + 1)))]
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hs0) hs_ge
    have hg_le_neg : g s ≤ -2 * η := hg_neg_near s hs_lo hs_hi
    have hex : ∀ n : ℕ, ∃ v ∈ Adm,
        s * W v + Phi1 g_wall w φ h_tilde d v < g s + min η (1 / ((n : ℝ) + 1)) := by
      intro n
      have hpos_eps : 0 < min η (1 / ((n : ℝ) + 1)) := lt_min hη (by positivity)
      obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
        (s := (fun v : TorusL2 => s * W v + Phi1 g_wall w φ h_tilde d v) '' Adm)
        ⟨_, ⟨u₀, hu₀, rfl⟩⟩
        (show g s < g s + min η (1 / ((n : ℝ) + 1)) by linarith)
      exact ⟨v, hv, hlt⟩
    choose un hun_mem hun_lt using hex
    have hun_bdd : ∀ n, torusHhalfNormSq (un n) ≤ M_unif := fun n => by
      have hen_neg : s * W (un n) + Phi1 g_wall w φ h_tilde d (un n) ≤ -η := by
        linarith [hun_lt n, min_le_left η (1 / ((n : ℝ) + 1))]
      have hmean_le : |torusMean (un n)| ≤ B := hB_bound s hs_ge (un n) (hun_mem n)
        (le_trans (add_le_add (mul_le_mul_of_nonneg_left (ctrl.lower _ (hun_mem n).2.1)
          hs_pos.le) le_rfl) hen_neg)
      have hmean_sq : (torusMean (un n)) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (torusMean (un n))]) hmean_le
      have hU_le : W (un n) ≤ (max w 0) / (s0 / 2) := by
        have hsU : s * W (un n) ≤ max w 0 := by
          linarith [Phi1_ge_neg_w g_wall w φ h_tilde d (un n), le_max_left w 0]
        calc W (un n) ≤ (max w 0) / s := (le_div_iff₀ hs_pos).mpr (by linarith)
          _ ≤ (max w 0) / (s0 / 2) := div_le_div_of_nonneg_left (le_max_right w 0) (half_pos hs0) hs_ge
      have hH := ctrl.norm_bound hE (hun_mem n).1 (hun_mem n).2.1
      calc torusHhalfNormSq (un n)
          ≤ (torusMean (un n)) ^ 2 + (1 + (2 * Real.pi)⁻¹) * (4 / E) * W (un n) := hH
        _ ≤ M_unif := by unfold M_unif; gcongr
    have hun_lim : Tendsto (fun n => s * W (un n) + Phi1 g_wall w φ h_tilde d (un n))
        atTop (𝓝 (g s)) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
          fun n => (one_div _).symm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [add_zero] using tendsto_const_nhds.add hinv)
        (fun n => (hglb s hs_pos).1 ⟨un n, hun_mem n, rfl⟩)
        (fun n => le_trans (hun_lt n).le (add_le_add le_rfl (min_le_right η (1 / ((n : ℝ) + 1)))))
    obtain ⟨v, hv_mem, hv_bdd, hv_le⟩ :=
      weighted_periodic_attainment_of_bounded ctrl hE hs_pos hM_nonneg hcont hwall hh_meas hAdm_sub hAdm_closed
        un hun_mem hun_bdd (g s) hun_lim
    exact ⟨v, hv_mem, hv_bdd, le_antisymm ((hglb s hs_pos).1 ⟨v, hv_mem, rfl⟩) hv_le⟩
  obtain ⟨u_L, hu_L_mem, _, hu_L_min⟩ := hatt_on s0 (by linarith [hδ_pos]) (by linarith [hδ_pos])
  refine ⟨hconc, u_L, hu_L_mem, hu_L_min, fun huniq => ?_⟩
  have hatt_near : ∀ᶠ s in 𝓝 s0, ∃ v ∈ Adm,
      torusHhalfNormSq v ≤ M_unif ∧
      g s = s * W v + Phi1 g_wall w φ h_tilde d v := by
    filter_upwards [Icc_mem_nhds (by linarith [hδ_pos] : s0 - δ_s < s0)
      (by linarith [hδ_pos] : s0 < s0 + δ_s)] with s hs
    exact hatt_on s hs.1 hs.2
  have hdiff := (weighted_periodic_unique_minimizer_diff ctrl hE hs0 hM_nonneg hcont hwall hh_meas
    hAdm_sub hAdm_closed g hglb u_L hu_L_mem hu_L_min huniq hatt_near).2
  simpa [s0, inv_inv, PiStar] using hdiff

/-- **Theorem 1(d), Case (i) (Prescribed Mean $\bar{u}$):**
100% pure Mathlib on real $H^{1/2}(\mathbb{T}_1^2; \mathbb{R})$ with extended-real coercive wall
$g_{\mathrm{wall}} \in [-\infty, \infty)$. Proves:
1. Nonemptiness via the explicit constant-gap trial field $\tilde{u}_0 = \bar{u} + \int \tilde{h} - \tilde{h}$,
2. Concavity of $g(s) = \Pi^*(1/s)/(1/s)^2$, finite one-sided derivatives everywhere on $(0, \infty)$,
   and countable non-differentiability set,
3. Attainment of a real global minimizer $u_L \in \mathrm{AdmPrescribed}$ at every $L > 0$,
4. Whenever the real global minimizer $u_L$ is unique, $\Pi^*$ is differentiable at $L$ with the exact
   periodic virial law $L U_{\mathrm{el},1}[u_L] - 2 (-L^2 \Phi_1[u_L]) = L (\Pi^*)'(L)$.
See `inHhalfTorus_of_C1` and `thm_1d_prescribed_mean_of_C1` below for the automatic $C^1 \implies H^{1/2}$
embedding on $\mathbb{T}_1^2$. -/
theorem thm_1d_prescribed_mean {E w d ubar : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ}
    (hE : 0 < E)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (_hφ_lb : ∀ g : ℝ, g_wall < (g : EReal) → -w ≤ φ g)
    (hh_meas : Measurable h_tilde)
    (hh_L2 : MemLp h_tilde 2 (volume : Measure Torus2))
    (hh_Hhalf : InHhalfTorus (realToTorusL2 hh_L2))
    (hclear : g_wall < ((ubar + (∫ x : Torus2, h_tilde x) - d) : EReal)) :
    let Adm := AdmPrescribed g_wall w φ h_tilde d ubar
    let g := fun s : ℝ => sInf ((fun v : TorusL2 => s * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v) '' Adm)
    let PiStar := fun L : ℝ => L ^ 2 * g L⁻¹
    Adm.Nonempty ∧
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g ∧
    (∀ s : ℝ, 0 < s →
      (∃ Dp : ℝ, HasDerivWithinAt g Dp (Set.Ici s) s) ∧
      (∃ Dm : ℝ, HasDerivWithinAt g Dm (Set.Iic s) s)) ∧
    {s ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ g s}.Countable ∧
    (∀ L : ℝ, 0 < L → ∃ u_L ∈ Adm,
      g L⁻¹ = L⁻¹ * U_el_torusL2 E u_L + Phi1 g_wall w φ h_tilde d u_L ∧
      ((∀ v ∈ Adm, L⁻¹ * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v ≤ g L⁻¹ → v = u_L) →
        HasDerivAt PiStar (U_el_torusL2 E u_L + 2 * L * Phi1 g_wall w φ h_tilde d u_L) L)) := by
  exact weighted_1d_prescribed_mean (torusElasticControl_iso hE) hE hcont hwall
    hh_meas hh_L2 hh_Hhalf hclear

/-- **Theorem 1(d), Case (ii) (Unconstrained Mean, $\Pi^*(L_0) < 0$):**
100% pure Mathlib on real $H^{1/2}(\mathbb{T}_1^2; \mathbb{R})$ with extended-real coercive wall
and $\lim_{g \to +\infty} \phi(g) = 0$. Proves:
1. Attainment of a real global minimizer $u_{L_0} \in \mathrm{AdmFree}$ at $L_0$ (with mean escape
   $\bar{u}_n \to \pm\infty$ excluded internally),
2. Whenever the real global minimizer $u_{L_0}$ is unique, $\Pi^*$ is differentiable at $L_0$ with
   the exact periodic virial law $L_0 U_{\mathrm{el},1}[u_{L_0}] - 2 (-L_0^2 \Phi_1[u_{L_0}]) = L_0 (\Pi^*)'(L_0)$. -/
theorem thm_1d_unconstrained_mean {E w d L0 H_max : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ}
    (hE : 0 < E) (hL0 : 0 < L0) (hH : 0 ≤ H_max)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hlim_top : Tendsto φ atTop (𝓝 0))
    (hh_meas : Measurable h_tilde)
    (hh_bdd : ∀ x : Torus2, |h_tilde x| ≤ H_max)
    (hneg : ∃ u₀ ∈ AdmFree g_wall w φ h_tilde d,
      L0⁻¹ * U_el_torusL2 E u₀ + Phi1 g_wall w φ h_tilde d u₀ < 0) :
    let Adm := AdmFree g_wall w φ h_tilde d
    let g := fun s : ℝ => sInf ((fun v : TorusL2 => s * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v) '' Adm)
    let PiStar := fun L : ℝ => L ^ 2 * g L⁻¹
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g ∧
    ∃ u_L ∈ Adm,
      g L0⁻¹ = L0⁻¹ * U_el_torusL2 E u_L + Phi1 g_wall w φ h_tilde d u_L ∧
      ((∀ v ∈ Adm, L0⁻¹ * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v ≤ g L0⁻¹ → v = u_L) →
        HasDerivAt PiStar (U_el_torusL2 E u_L + 2 * L0 * Phi1 g_wall w φ h_tilde d u_L) L0) := by
  exact weighted_1d_unconstrained_mean (torusElasticControl_iso hE) hE hL0 hH hcont hwall
    hlim_top hh_meas hh_bdd hneg

/-- Stationarity under constant shifts for any shift-invariant elastic energy. -/
theorem periodic_zero_load_of_shift_invariant {w d s ε : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde B : Torus2 → ℝ} {u_star : TorusL2}
    (W : TorusL2 → ℝ) (hshift : ∀ u t, W (u + torusConst t) = W u)
    (hε : 0 < ε)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hφ_diff : ∀ g : ℝ, g_wall < (g : EReal) → DifferentiableAt ℝ φ g)
    (hφ_lb : ∀ g : ℝ, g_wall < (g : EReal) → -w ≤ φ g)
    (hh_meas : Measurable h_tilde)
    (hu_mem : u_star ∈ AdmFree g_wall w φ h_tilde d)
    (hu_min : ∀ v ∈ AdmFree g_wall w φ h_tilde d,
      s * W u_star + Phi1 g_wall w φ h_tilde d u_star ≤
        s * W v + Phi1 g_wall w φ h_tilde d v)
    (hclear : ∀ᵐ x : Torus2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      g_wall < ((((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d) : EReal))
    (hB_int : Integrable B volume)
    (hdom : ∀ᵐ x : Torus2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖deriv φ (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d)‖ ≤ B x) :
    ∫ x : Torus2, deriv φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) = 0 := by
  haveI := torus_prob
  let F : ℝ → Torus2 → ℝ := fun t x => φ (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d)
  let F' : ℝ → Torus2 → ℝ := fun t x => deriv φ (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d)
  have hlsc := lowerSemicontinuous_phiShift (w := w) hcont hwall
  have hF_meas : ∀ t ∈ Metric.ball (0 : ℝ) ε, AEStronglyMeasurable (F t) volume := fun t ht => by
    have hgap : AEMeasurable (fun x : Torus2 => ((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d) volume :=
      ((((Complex.continuous_re.measurable.comp_aemeasurable (Lp.aestronglyMeasurable u_star).aemeasurable).add
        aemeasurable_const).add hh_meas.aemeasurable).sub aemeasurable_const)
    have h1 : AEStronglyMeasurable (fun x : Torus2 =>
        (phiShift g_wall w φ (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d)).toReal - w) volume :=
      ((ENNReal.measurable_toReal.comp hlsc.measurable).comp_aemeasurable hgap).aestronglyMeasurable.sub
        aestronglyMeasurable_const
    refine h1.congr ?_
    filter_upwards [hclear] with x hx
    have hxt : g_wall < ((((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d : ℝ) : EReal) := by
      exact_mod_cast hx t ht
    have hnn : 0 ≤ φ (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d) + w := by
      linarith [hφ_lb (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d) hxt]
    unfold phiShift F
    rw [if_pos hxt, ENNReal.toReal_ofReal hnn, add_sub_cancel_right]
  have hF0_int : Integrable (F 0) volume := by
    have h := (Phi1_eq_integral hcont hwall hφ_lb hh_meas hu_mem.2.2).1
    simpa [F] using h
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hgap : AEMeasurable (fun x : Torus2 => ((u_star : Torus2 → ℂ) x).re + 0 + h_tilde x - d) volume :=
      ((((Complex.continuous_re.measurable.comp_aemeasurable (Lp.aestronglyMeasurable u_star).aemeasurable).add
        aemeasurable_const).add hh_meas.aemeasurable).sub aemeasurable_const)
    exact ((measurable_deriv φ).comp_aemeasurable hgap).aestronglyMeasurable
  have hderiv : HasDerivAt (fun t => ∫ x : Torus2, F t x) (∫ x : Torus2, F' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := B)
      (Metric.ball_mem_nhds 0 hε)
      (Eventually.mono (Metric.ball_mem_nhds 0 hε) hF_meas)
      hF0_int hF'_meas hdom hB_int ?_).2
    filter_upwards [hclear] with x hx t ht
    have h1 : HasDerivAt (fun r : ℝ => ((u_star : Torus2 → ℂ) x).re + r + h_tilde x - d) 1 t := by
      have ha := (((hasDerivAt_id' t).const_add (((u_star : Torus2 → ℂ) x).re)).add_const (h_tilde x)).sub_const d
      simpa using ha
    have hxt : g_wall < ((((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d : ℝ) : EReal) := by
      exact_mod_cast hx t ht
    have hc := (hφ_diff _ hxt).hasDerivAt.comp t h1
    simpa [F, F', Function.comp_def, mul_one] using hc
  -- Show t ↦ ∫ F t has a local minimum at 0 using u_t = u_star + torusConst t ∈ AdmFree
  have hmin : IsLocalMin (fun t => ∫ x : Torus2, F t x) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    let u_t : TorusL2 := u_star + torusConst t
    have hut_ae : ∀ᵐ x : Torus2 ∂volume,
        ((u_t : Torus2 → ℂ) x).re + h_tilde x - d =
          ((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d := by
      filter_upwards [Lp.coeFn_add u_star (torusConst t),
        MemLp.coeFn_toLp (memLp_const (p := 2) (μ := (volume : Measure Torus2)) (t : ℂ))] with x hadd hc
      dsimp only [u_t]
      rw [hadd, Pi.add_apply, Complex.add_re]
      change ((u_star : Torus2 → ℂ) x).re +
        (((memLp_const (p := 2) (μ := (volume : Measure Torus2)) (t : ℂ)).toLp (fun _ => (t : ℂ)) : Torus2 → ℂ) x).re +
        h_tilde x - d = _
      rw [hc]; simp
    -- Integrability of F t by MVT from F 0 + B * ε
    have hFt_int : Integrable (F t) volume := by
      refine (hF0_int.norm.add (hB_int.const_mul ε)).mono' (hF_meas t ht) ?_
      filter_upwards [hclear, hdom] with x hx hdx
      have hdiff_seg : ∀ r ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun z => F z x) (F' r x) r := by
        intro r hr
        have hr_ball : r ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢
          rcases le_total 0 t with h0t | ht0
          · rw [Set.uIcc_of_le h0t] at hr
            rw [abs_of_nonneg hr.1]
            exact lt_of_le_of_lt hr.2 (lt_of_le_of_lt (le_abs_self t) ht)
          · rw [Set.uIcc_of_ge ht0] at hr
            rw [abs_of_nonpos hr.2]
            exact lt_of_le_of_lt (neg_le_neg hr.1) (lt_of_le_of_lt (neg_le_abs t) ht)
        have h1 : HasDerivAt (fun z : ℝ => ((u_star : Torus2 → ℂ) x).re + z + h_tilde x - d) 1 r := by
          have ha := (((hasDerivAt_id' r).const_add (((u_star : Torus2 → ℂ) x).re)).add_const (h_tilde x)).sub_const d
          simpa using ha
        have hxr : g_wall < ((((u_star : Torus2 → ℂ) x).re + r + h_tilde x - d : ℝ) : EReal) := by
          exact_mod_cast hx r hr_ball
        have hc := (hφ_diff _ hxr).hasDerivAt.comp r h1
        simpa [F, F', Function.comp_def, mul_one] using hc
      have hbound_seg : ∀ r ∈ Set.uIcc (0 : ℝ) t, ‖F' r x‖ ≤ B x := by
        intro r hr
        have hr_ball : r ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢
          rcases le_total 0 t with h0t | ht0
          · rw [Set.uIcc_of_le h0t] at hr
            rw [abs_of_nonneg hr.1]
            exact lt_of_le_of_lt hr.2 (lt_of_le_of_lt (le_abs_self t) ht)
          · rw [Set.uIcc_of_ge ht0] at hr
            rw [abs_of_nonpos hr.2]
            exact lt_of_le_of_lt (neg_le_neg hr.1) (lt_of_le_of_lt (neg_le_abs t) ht)
        exact hdx r hr_ball
      have hmvt : ‖F t x - F 0 x‖ ≤ B x * |t - 0| := by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun z => F z x) (f' := fun z => F' z x) (s := Set.uIcc 0 t) (C := B x)
          (fun r hr => (hdiff_seg r hr).hasDerivWithinAt) hbound_seg (convex_uIcc 0 t)
          Set.left_mem_uIcc Set.right_mem_uIcc
        simpa [Real.norm_eq_abs] using h
      have ht_lt : |t| ≤ ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le
      have hB_nn : 0 ≤ B x := le_trans (norm_nonneg _) (hdx 0 (Metric.mem_ball_self hε))
      have htri : ‖F t x‖ ≤ ‖F 0 x‖ + ‖F t x - F 0 x‖ := by
        calc ‖F t x‖ = ‖F 0 x + (F t x - F 0 x)‖ := by ring_nf
          _ ≤ ‖F 0 x‖ + ‖F t x - F 0 x‖ := norm_add_le _ _
      simp only [sub_zero] at hmvt
      have hmul : B x * |t| ≤ ε * B x := by
        rw [mul_comm ε (B x)]
        exact mul_le_mul_of_nonneg_left ht_lt hB_nn
      change ‖F t x‖ ≤ ‖F 0 x‖ + ε * B x
      linarith
    have hut_fin : Phi1ENN g_wall w φ h_tilde d u_t < ⊤ := by
      unfold Phi1ENN
      have heq : (fun x : Torus2 => phiShift g_wall w φ (((u_t : Torus2 → ℂ) x).re + h_tilde x - d)) =ᵐ[volume]
          fun x => ENNReal.ofReal (F t x + w) := by
        filter_upwards [hut_ae, hclear] with x hx hcl
        rw [hx]
        have hxt : g_wall < ((((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d : ℝ) : EReal) := by
          exact_mod_cast hcl t ht
        unfold phiShift F; exact if_pos hxt
      rw [lintegral_congr_ae heq]
      have hnn : 0 ≤ᵐ[volume] fun x => F t x + w := by
        filter_upwards [hclear] with x hcl
        have hxt : g_wall < ((((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d : ℝ) : EReal) := by
          exact_mod_cast hcl t ht
        change 0 ≤ φ (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d) + w
        linarith [hφ_lb (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d) hxt]
      have hsum_int : Integrable (fun x : Torus2 => F t x + w) volume :=
        hFt_int.add (integrable_const w)
      rw [← ofReal_integral_eq_lintegral_ofReal hsum_int hnn]
      exact ENNReal.ofReal_lt_top
    have hut_mem : u_t ∈ AdmFree g_wall w φ h_tilde d :=
      ⟨isRealTorus_add hu_mem.1 (torusConst_isReal t), inHhalfTorus_add_const hu_mem.2.1 t, hut_fin⟩
    have hle := hu_min u_t hut_mem
    rw [hshift] at hle
    have hPhi_star := (Phi1_eq_integral hcont hwall hφ_lb hh_meas hu_mem.2.2).2
    have hPhi_t := (Phi1_eq_integral hcont hwall hφ_lb hh_meas hut_fin).2
    have hPhi_t_eq : Phi1 g_wall w φ h_tilde d u_t = ∫ x : Torus2, F t x := by
      rw [hPhi_t]
      apply integral_congr_ae
      filter_upwards [hut_ae] with x hx
      simp [F, hx]
    have hPhi_0_eq : Phi1 g_wall w φ h_tilde d u_star = ∫ x : Torus2, F 0 x := by
      rw [hPhi_star]
      simp [F]
    linarith
  have hz := hmin.hasDerivAt_eq_zero hderiv
  simpa [F'] using hz

/-- **Zero net load consequence for unconstrained periodic minimizers (Theorem 1(d), Case (ii)):**
At any unconstrained global minimizer $u^* \in \mathrm{AdmFree}$ with local gap clearance and $L^1$
domination of $\phi'$, stationarity under constant mean shifts $t \mapsto u^* + t$ forces
$\int_{\mathbb{T}_1^2} \phi'(u^*(\mathbf{x}) + \tilde{h}(\mathbf{x}) - d)\,d^2\mathbf{x} = 0$. -/
theorem thm_1d_unconstrained_zero_load {E w d s ε : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde B : Torus2 → ℝ} {u_star : TorusL2}
    (hε : 0 < ε)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hφ_diff : ∀ g : ℝ, g_wall < (g : EReal) → DifferentiableAt ℝ φ g)
    (hφ_lb : ∀ g : ℝ, g_wall < (g : EReal) → -w ≤ φ g)
    (hh_meas : Measurable h_tilde)
    (hu_mem : u_star ∈ AdmFree g_wall w φ h_tilde d)
    (hu_min : ∀ v ∈ AdmFree g_wall w φ h_tilde d,
      s * U_el_torusL2 E u_star + Phi1 g_wall w φ h_tilde d u_star ≤
        s * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v)
    (hclear : ∀ᵐ x : Torus2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      g_wall < ((((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d) : EReal))
    (hB_int : Integrable B volume)
    (hdom : ∀ᵐ x : Torus2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖deriv φ (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d)‖ ≤ B x) :
    ∫ x : Torus2, deriv φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) = 0 := by
  exact periodic_zero_load_of_shift_invariant (U_el_torusL2 E) (U_el_torusL2_add_const E)
    hε hcont hwall hφ_diff hφ_lb hh_meas hu_mem hu_min hclear hB_int hdom

end Paper

/-- 1D Fourier integration by parts on `[0, 1]` for periodic $C^1$ real functions. -/
private lemma fourier_ibp_1d (k : ℤ) {f f' : ℝ → ℝ}
    (hper : f 1 = f 0)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) :
    (2 * Real.pi * Complex.I * (k : ℂ)) *
      (∫ t in (0 : ℝ)..1, AddCircle.fourier (-k) (t : UnitAddCircle) * (f t : ℂ)) =
    ∫ t in (0 : ℝ)..1, AddCircle.fourier (-k) (t : UnitAddCircle) * (f' t : ℂ) := by
  let e : ℝ → ℂ := fun t => AddCircle.fourier (-k) (t : UnitAddCircle)
  let c : ℂ := 2 * Real.pi * Complex.I * (-k : ℂ)
  have he_eq : ∀ t : ℝ, e t = Complex.exp (c * (t : ℂ)) := fun t => by
    unfold e c
    rw [AddCircle.fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one, Int.cast_neg]
  have he_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt e (c * e t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul c
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t := hlin.cexp
    have hcongr : (fun s : ℝ => Complex.exp (c * (s : ℂ))) = e := funext fun s => (he_eq s).symm
    rw [hcongr, ← he_eq t, mul_comm] at hexp
    exact hexp
  have hf_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (f s : ℂ)) (f' t : ℂ) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact (hderiv t ht).ofReal_comp
  have he'_int : IntervalIntegrable (fun t => c * e t) volume 0 1 := by
    have hc : Continuous (fun t => c * e t) :=
      continuous_const.mul ((AddCircle.fourier (-k)).continuous.comp continuous_quotient_mk')
    exact hc.intervalIntegrable 0 1
  have hf'_int : IntervalIntegrable (fun t => (f' t : ℂ)) volume 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hf'_cont).intervalIntegrable_of_Icc (by norm_num)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul he_deriv hf_deriv he'_int hf'_int
  have he01 : e 1 = e 0 := by
    unfold e
    have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      exact ⟨-1, by simp⟩
    rw [h10]
  have hbdry : e 1 * (f 1 : ℂ) - e 0 * (f 0 : ℂ) = 0 := by rw [he01, hper, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hpull : ∫ t in (0 : ℝ)..1, (c * e t) * (f t : ℂ) =
      c * ∫ t in (0 : ℝ)..1, e t * (f t : ℂ) := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul c _
  rw [hpull] at hibp
  have hc_neg : -c = 2 * Real.pi * Complex.I * (k : ℂ) := by unfold c; ring
  calc (2 * Real.pi * Complex.I * (k : ℂ)) *
        ∫ t in (0 : ℝ)..1, e t * (f t : ℂ)
      = -(c * ∫ t in (0 : ℝ)..1, e t * (f t : ℂ)) := by rw [← neg_mul, hc_neg]
    _ = ∫ t in (0 : ℝ)..1, e t * (f' t : ℂ) := hibp.symm

/-- Iterated interval-integral representation of 2D torus Fourier coefficients for continuous functions. -/
private lemma mFourierCoeff_eq_iterated {g : Torus2 → ℝ} (hg : Continuous g) (n : TorusIdx) :
    mFourierCoeff (fun x : Torus2 => (g x : ℂ)) n =
      ∫ t₀ in (0 : ℝ)..1, AddCircle.fourier (-(n 0)) (t₀ : UnitAddCircle) *
        (∫ t₁ in (0 : ℝ)..1, AddCircle.fourier (-(n 1)) (t₁ : UnitAddCircle) *
          (g ![((t₀ : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)] : ℂ)) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
  have hF_cont : Continuous (fun p : UnitAddCircle × UnitAddCircle =>
      mFourier (-n) ![p.1, p.2] • (g ![p.1, p.2] : ℂ)) := by
    have hpair : Continuous (fun p : UnitAddCircle × UnitAddCircle => (![p.1, p.2] : Torus2)) :=
      continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact ((mFourier (-n)).continuous.comp hpair).smul
      (Complex.continuous_ofReal.comp (hg.comp hpair))
  have hF_int : Integrable (fun p : UnitAddCircle × UnitAddCircle =>
      mFourier (-n) ![p.1, p.2] • (g ![p.1, p.2] : ℂ)) volume :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmp := MeasureTheory.volume_preserving_finTwoArrow (α := UnitAddCircle)
  have hstep1 : mFourierCoeff (fun x : Torus2 => (g x : ℂ)) n =
      ∫ p : UnitAddCircle × UnitAddCircle, mFourier (-n) ![p.1, p.2] • (g ![p.1, p.2] : ℂ) := by
    unfold mFourierCoeff
    have h := hmp.integral_comp' (g := fun p : UnitAddCircle × UnitAddCircle =>
      mFourier (-n) ![p.1, p.2] • (g ![p.1, p.2] : ℂ))
    rw [← h]
    congr 1; ext x
    have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    simp [MeasurableEquiv.finTwoArrow, hx]
  rw [hstep1, show (volume : Measure (UnitAddCircle × UnitAddCircle)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod _ hF_int]
  have hsplit : ∀ (z₀ z₁ : UnitAddCircle),
      mFourier (-n) ![z₀, z₁] • (g ![z₀, z₁] : ℂ) =
      AddCircle.fourier (-(n 0)) z₀ * (AddCircle.fourier (-(n 1)) z₁ * (g ![z₀, z₁] : ℂ)) := by
    intro z₀ z₁
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_assoc]
  simp_rw [hsplit, integral_const_mul]
  have houter := AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ)
    (fun z₀ : UnitAddCircle => AddCircle.fourier (-(n 0)) z₀ *
      ∫ z₁ : UnitAddCircle, AddCircle.fourier (-(n 1)) z₁ * (g ![z₀, z₁] : ℂ))
  have hinner : ∀ z₀ : UnitAddCircle,
      ∫ z₁ : UnitAddCircle, AddCircle.fourier (-(n 1)) z₁ * (g ![z₀, z₁] : ℂ) =
      ∫ t₁ in (0 : ℝ)..1, AddCircle.fourier (-(n 1)) (t₁ : UnitAddCircle) *
        (g ![z₀, ((t₁ : ℝ) : UnitAddCircle)] : ℂ) := fun z₀ => by
    have h := AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ)
      (fun z₁ : UnitAddCircle => AddCircle.fourier (-(n 1)) z₁ * (g ![z₀, z₁] : ℂ))
    simpa [zero_add, volume, AddCircle.haarAddCircle] using h.symm
  have houter' : ∫ z₀ : UnitAddCircle, AddCircle.fourier (-(n 0)) z₀ *
      ∫ z₁ : UnitAddCircle, AddCircle.fourier (-(n 1)) z₁ * (g ![z₀, z₁] : ℂ) =
      ∫ t₀ in (0 : ℝ)..1, AddCircle.fourier (-(n 0)) (t₀ : UnitAddCircle) *
        ∫ z₁ : UnitAddCircle, AddCircle.fourier (-(n 1)) z₁ *
          (g ![((t₀ : ℝ) : UnitAddCircle), z₁] : ℂ) := by
    simpa [zero_add, volume, AddCircle.haarAddCircle] using houter.symm
  rw [houter']
  congr 1; ext t₀; rw [hinner]

private lemma continuous_memLp_torus {g : Torus2 → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume : Measure Torus2) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => hC x (Set.mem_univ x))

/-- **Automatic $C^1(\mathbb{T}_1^2) \hookrightarrow H^{1/2}(\mathbb{T}_1^2)$ embedding
(pure Mathlib, discharges the $C^1$ profile caveat in Theorem 1(d)):**
Every periodic $C^1$ topography `h_tilde : Torus2 → ℝ` with continuous partial derivatives
`h₁, h₂ : Torus2 → ℝ` belongs to $L^2(\mathbb{T}_1^2)$ and satisfies
`InHhalfTorus (realToTorusL2 hh_L2)`. -/
theorem inHhalfTorus_of_C1 {h_tilde h₁ h₂ : Torus2 → ℝ}
    (hc : Continuous h_tilde) (hc₁ : Continuous h₁) (hc₂ : Continuous h₂)
    (hd₁ : ∀ x y : ℝ, HasDerivAt
      (fun t : ℝ => h_tilde ![((t : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)])
      (h₁ ![((x : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)]) x)
    (hd₂ : ∀ x y : ℝ, HasDerivAt
      (fun t : ℝ => h_tilde ![((x : ℝ) : UnitAddCircle), ((t : ℝ) : UnitAddCircle)])
      (h₂ ![((x : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)]) y) :
    ∃ hh_L2 : MemLp h_tilde 2 (volume : Measure Torus2),
      InHhalfTorus (realToTorusL2 hh_L2) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
  have hh_L2 : MemLp h_tilde 2 (volume : Measure Torus2) := continuous_memLp_torus hc
  have hh₁_L2 : MemLp h₁ 2 (volume : Measure Torus2) := continuous_memLp_torus hc₁
  have hh₂_L2 : MemLp h₂ 2 (volume : Measure Torus2) := continuous_memLp_torus hc₂
  refine ⟨hh_L2, ?_⟩
  -- Compare Fourier coefficients via 1D integration by parts in each coordinate
  have hcoeff_eq : ∀ {g : Torus2 → ℝ} (hg : MemLp g 2 (volume : Measure Torus2)) (n : TorusIdx),
      mFourierCoeff (realToTorusL2 hg : Torus2 → ℂ) n =
      mFourierCoeff (fun x : Torus2 => (g x : ℂ)) n := fun hg n => by
    unfold mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [realToTorusL2_coeFn hg] with x hx
    rw [hx]
  have hcoeff_d₂ : ∀ n : TorusIdx,
      (2 * Real.pi * Complex.I * (n 1 : ℂ)) * mFourierCoeff (fun x : Torus2 => (h_tilde x : ℂ)) n =
      mFourierCoeff (fun x : Torus2 => (h₂ x : ℂ)) n := by
    intro n
    rw [mFourierCoeff_eq_iterated hc n, mFourierCoeff_eq_iterated hc₂ n,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext t₀
    rw [mul_left_comm]
    congr 1
    have hper : h_tilde ![((t₀ : ℝ) : UnitAddCircle), ((1 : ℝ) : UnitAddCircle)] =
        h_tilde ![((t₀ : ℝ) : UnitAddCircle), ((0 : ℝ) : UnitAddCircle)] := by
      have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        rw [QuotientAddGroup.eq]; exact ⟨-1, by simp⟩
      rw [h10]
    have hc₂_t : Continuous (fun t₁ : ℝ =>
        h₂ ![((t₀ : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)]) := by
      have harg : Continuous (fun t₁ : ℝ =>
          (![((t₀ : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)] : Torus2)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_quotient_mk'
      exact hc₂.comp harg
    exact fourier_ibp_1d (n 1) hper (fun t _ => hd₂ t₀ t) hc₂_t.continuousOn
  have hcoeff_d₁ : ∀ n : TorusIdx,
      (2 * Real.pi * Complex.I * (n 0 : ℂ)) * mFourierCoeff (fun x : Torus2 => (h_tilde x : ℂ)) n =
      mFourierCoeff (fun x : Torus2 => (h₁ x : ℂ)) n := by
    intro n
    have hswap : ∀ {g : Torus2 → ℝ} (hg : Continuous g),
        mFourierCoeff (fun x : Torus2 => (g x : ℂ)) n =
          ∫ t₁ in (0 : ℝ)..1, AddCircle.fourier (-(n 1)) (t₁ : UnitAddCircle) *
            (∫ t₀ in (0 : ℝ)..1, AddCircle.fourier (-(n 0)) (t₀ : UnitAddCircle) *
              (g ![((t₀ : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)] : ℂ)) := by
      intro g hg
      have hF_cont : Continuous (fun p : UnitAddCircle × UnitAddCircle =>
          mFourier (-n) ![p.1, p.2] • (g ![p.1, p.2] : ℂ)) := by
        have hpair : Continuous (fun p : UnitAddCircle × UnitAddCircle => (![p.1, p.2] : Torus2)) :=
          continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
        exact ((mFourier (-n)).continuous.comp hpair).smul
          (Complex.continuous_ofReal.comp (hg.comp hpair))
      have hF_int : Integrable (fun p : UnitAddCircle × UnitAddCircle =>
          mFourier (-n) ![p.1, p.2] • (g ![p.1, p.2] : ℂ)) volume :=
        hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmp := MeasureTheory.volume_preserving_finTwoArrow (α := UnitAddCircle)
      have hstep1 : mFourierCoeff (fun x : Torus2 => (g x : ℂ)) n =
          ∫ p : UnitAddCircle × UnitAddCircle, mFourier (-n) ![p.1, p.2] • (g ![p.1, p.2] : ℂ) := by
        unfold mFourierCoeff
        have h := hmp.integral_comp' (g := fun p : UnitAddCircle × UnitAddCircle =>
          mFourier (-n) ![p.1, p.2] • (g ![p.1, p.2] : ℂ))
        rw [← h]; congr 1; ext x
        have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
        simp [MeasurableEquiv.finTwoArrow, hx]
      rw [hstep1, show (volume : Measure (UnitAddCircle × UnitAddCircle)) = volume.prod volume from rfl,
        MeasureTheory.integral_prod_symm _ hF_int]
      have hsplit : ∀ (z₀ z₁ : UnitAddCircle),
          mFourier (-n) ![z₀, z₁] • (g ![z₀, z₁] : ℂ) =
          AddCircle.fourier (-(n 1)) z₁ * (AddCircle.fourier (-(n 0)) z₀ * (g ![z₀, z₁] : ℂ)) := by
        intro z₀ z₁
        simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        ring
      simp_rw [hsplit, integral_const_mul]
      have houter := AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ)
        (fun z₁ : UnitAddCircle => AddCircle.fourier (-(n 1)) z₁ *
          ∫ z₀ : UnitAddCircle, AddCircle.fourier (-(n 0)) z₀ * (g ![z₀, z₁] : ℂ))
      have hinner : ∀ z₁ : UnitAddCircle,
          ∫ z₀ : UnitAddCircle, AddCircle.fourier (-(n 0)) z₀ * (g ![z₀, z₁] : ℂ) =
          ∫ t₀ in (0 : ℝ)..1, AddCircle.fourier (-(n 0)) (t₀ : UnitAddCircle) *
            (g ![((t₀ : ℝ) : UnitAddCircle), z₁] : ℂ) := fun z₁ => by
        have h := AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ)
          (fun z₀ : UnitAddCircle => AddCircle.fourier (-(n 0)) z₀ * (g ![z₀, z₁] : ℂ))
        simpa [zero_add, volume, AddCircle.haarAddCircle] using h.symm
      have houter' : ∫ z₁ : UnitAddCircle, AddCircle.fourier (-(n 1)) z₁ *
          ∫ z₀ : UnitAddCircle, AddCircle.fourier (-(n 0)) z₀ * (g ![z₀, z₁] : ℂ) =
          ∫ t₁ in (0 : ℝ)..1, AddCircle.fourier (-(n 1)) (t₁ : UnitAddCircle) *
            ∫ z₀ : UnitAddCircle, AddCircle.fourier (-(n 0)) z₀ *
              (g ![z₀, ((t₁ : ℝ) : UnitAddCircle)] : ℂ) := by
        simpa [zero_add, volume, AddCircle.haarAddCircle] using houter.symm
      rw [houter']
      congr 1; ext t₁; rw [hinner]
    rw [hswap hc, hswap hc₁, ← intervalIntegral.integral_const_mul]
    congr 1; ext t₁
    rw [mul_left_comm]
    congr 1
    have hper : h_tilde ![((1 : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)] =
        h_tilde ![((0 : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)] := by
      have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        rw [QuotientAddGroup.eq]; exact ⟨-1, by simp⟩
      rw [h10]
    have hc₁_t : Continuous (fun t₀ : ℝ =>
        h₁ ![((t₀ : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)]) := by
      have harg : Continuous (fun t₀ : ℝ =>
          (![((t₀ : ℝ) : UnitAddCircle), ((t₁ : ℝ) : UnitAddCircle)] : Torus2)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_quotient_mk'
          · exact continuous_const
      exact hc₁.comp harg
    exact fourier_ibp_1d (n 0) hper (fun t _ => hd₁ t t₁) hc₁_t.continuousOn
  -- Pointwise Parseval domination: (1 + |q_n|) |c_n|² ≤ 2 |c_n|² + |c1_n|² + |c2_n|²
  have hsumm_L2 : ∀ u : TorusL2, Summable (fun m : TorusIdx => ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by
    intro u
    have hs := (lp.memℓp (mFourierBasis.repr u)).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    refine hs.congr fun m => ?_
    rw [mFourierBasis_repr]
    simp
  have hdom_summ : Summable (fun m : TorusIdx =>
      2 * ‖mFourierCoeff (realToTorusL2 hh_L2 : Torus2 → ℂ) m‖ ^ 2 +
      ‖mFourierCoeff (realToTorusL2 hh₁_L2 : Torus2 → ℂ) m‖ ^ 2 +
      ‖mFourierCoeff (realToTorusL2 hh₂_L2 : Torus2 → ℂ) m‖ ^ 2) :=
    (((hsumm_L2 (realToTorusL2 hh_L2)).mul_left 2).add (hsumm_L2 (realToTorusL2 hh₁_L2))).add
      (hsumm_L2 (realToTorusL2 hh₂_L2))
  refine Summable.of_nonneg_of_le (fun m => by positivity [torusFreq_nonneg m]) (fun m => ?_) hdom_summ
  rw [hcoeff_eq hh_L2 m, hcoeff_eq hh₁_L2 m, hcoeff_eq hh₂_L2 m, ← hcoeff_d₁ m, ← hcoeff_d₂ m]
  set cm := ‖mFourierCoeff (fun x : Torus2 => (h_tilde x : ℂ)) m‖ ^ 2
  have hcm_nn : 0 ≤ cm := sq_nonneg _
  have hnorm1 : ‖(2 * ↑Real.pi * Complex.I * ↑(m 0)) * mFourierCoeff (fun x : Torus2 => (h_tilde x : ℂ)) m‖ ^ 2 =
      (2 * Real.pi * (m 0 : ℝ)) ^ 2 * cm := by
    unfold cm
    rw [norm_mul, mul_pow]
    congr 1
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_intCast,
      mul_one, Real.norm_of_nonneg Real.pi_pos.le, mul_pow, sq_abs]
  have hnorm2 : ‖(2 * ↑Real.pi * Complex.I * ↑(m 1)) * mFourierCoeff (fun x : Torus2 => (h_tilde x : ℂ)) m‖ ^ 2 =
      (2 * Real.pi * (m 1 : ℝ)) ^ 2 * cm := by
    unfold cm
    rw [norm_mul, mul_pow]
    congr 1
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_intCast,
      mul_one, Real.norm_of_nonneg Real.pi_pos.le, mul_pow, sq_abs]
  rw [hnorm1, hnorm2]
  have hfreq_sq : torusFreq m ^ 2 = (2 * Real.pi * (m 0 : ℝ)) ^ 2 + (2 * Real.pi * (m 1 : ℝ)) ^ 2 := by
    unfold torusFreq; exact Real.sq_sqrt (by positivity)
  have hamgm : 1 + torusFreq m ≤ 2 + torusFreq m ^ 2 := by nlinarith [sq_nonneg (torusFreq m - 1)]
  calc (1 + torusFreq m) * cm ≤ (2 + torusFreq m ^ 2) * cm := mul_le_mul_of_nonneg_right hamgm hcm_nn
    _ = 2 * cm + (2 * Real.pi * (m 0 : ℝ)) ^ 2 * cm + (2 * Real.pi * (m 1 : ℝ)) ^ 2 * cm := by
        rw [hfreq_sq]; ring

namespace Paper

/-- **Theorem 1(d), Case (i) directly for $C^1(\mathbb{T}_1^2)$ periodic topography (ZERO `hh_Hhalf` premise!):**
Derives `h_tilde ∈ H^{1/2}(\mathbb{T}_1^2)` automatically from $C^1$ regularity via `inHhalfTorus_of_C1`. -/
theorem thm_1d_prescribed_mean_of_C1 {E w d ubar : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde h₁ h₂ : Torus2 → ℝ}
    (hE : 0 < E)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hφ_lb : ∀ g : ℝ, g_wall < (g : EReal) → -w ≤ φ g)
    (hc : Continuous h_tilde) (hc₁ : Continuous h₁) (hc₂ : Continuous h₂)
    (hd₁ : ∀ x y : ℝ, HasDerivAt
      (fun t : ℝ => h_tilde ![((t : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)])
      (h₁ ![((x : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)]) x)
    (hd₂ : ∀ x y : ℝ, HasDerivAt
      (fun t : ℝ => h_tilde ![((x : ℝ) : UnitAddCircle), ((t : ℝ) : UnitAddCircle)])
      (h₂ ![((x : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)]) y)
    (hclear : g_wall < ((ubar + (∫ x : Torus2, h_tilde x) - d) : EReal)) :
    let Adm := AdmPrescribed g_wall w φ h_tilde d ubar
    let g := fun s : ℝ => sInf ((fun v : TorusL2 => s * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v) '' Adm)
    let PiStar := fun L : ℝ => L ^ 2 * g L⁻¹
    Adm.Nonempty ∧
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g ∧
    (∀ s : ℝ, 0 < s →
      (∃ Dp : ℝ, HasDerivWithinAt g Dp (Set.Ici s) s) ∧
      (∃ Dm : ℝ, HasDerivWithinAt g Dm (Set.Iic s) s)) ∧
    {s ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ g s}.Countable ∧
    (∀ L : ℝ, 0 < L → ∃ u_L ∈ Adm,
      g L⁻¹ = L⁻¹ * U_el_torusL2 E u_L + Phi1 g_wall w φ h_tilde d u_L ∧
      ((∀ v ∈ Adm, L⁻¹ * U_el_torusL2 E v + Phi1 g_wall w φ h_tilde d v ≤ g L⁻¹ → v = u_L) →
        HasDerivAt PiStar (U_el_torusL2 E u_L + 2 * L * Phi1 g_wall w φ h_tilde d u_L) L)) := by
  obtain ⟨hh_L2, hh_Hhalf⟩ := inHhalfTorus_of_C1 hc hc₁ hc₂ hd₁ hd₂
  exact thm_1d_prescribed_mean hE hcont hwall hφ_lb hc.measurable hh_L2 hh_Hhalf hclear

end Paper
end AdhesionContactLaw
