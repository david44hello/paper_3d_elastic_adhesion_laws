-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.ContactPressure

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.ContactPressure

variable {E d : ℝ} {h u : R2 → ℝ} {p : Measure R2} [IsFiniteMeasure p]

/-- Compact support supplies a common bound on the moving derivative. -/
theorem variation (P : ContactPressure E d h u p)
    (F G : ℝ → R2 → ℝ) (a : ℝ) {J : Set ℝ}
    (hJ : J ∈ 𝓝 a) (hj : IsCompact J)
    (hF : ∀ t, Continuous (F t)) (hG : ContinuousOn G.uncurry (J ×ˢ univ))
    (hg : Continuous (G a))
    (hd : ∀ t ∈ J, ∀ x : R2, HasDerivAt (fun s => F s x) (G t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂p) (∫ x, G a x ∂p) a := by
  obtain ⟨S,hS,hp⟩ := P.support
  obtain ⟨C,hC⟩ := (hj.prod hS).exists_bound_of_continuousOn
    (hG.mono (Set.prod_mono Subset.rfl (subset_univ S)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C) hJ (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (P.compact_integral (hF a)) hg.aestronglyMeasurable
    (hp.mono fun x hx t ht => hC (t,x) ⟨ht,hx⟩) (integrable_const C)
    (Eventually.of_forall fun x t ht => hd t ht x)).2

theorem radial_deriv {t : ℝ} (ht : 0 < t) (x : R2)
    (hd : ∀ y : R2, y ≠ 0 → DifferentiableAt ℝ h y) :
    HasDerivAt (fun s : ℝ => h (s • x)) (fderiv ℝ h (t • x) (t • x) / t) t := by
  by_cases hx : x = 0
  · simpa [hx] using hasDerivAt_const t (h 0)
  have h₁ : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  rw [map_smul,smul_eq_mul,mul_div_cancel_left₀ _ ht.ne']
  exact (hd _ (smul_ne_zero ht.ne' hx)).hasFDerivAt.comp_hasDerivAt t h₁

/-- **Radial Mean Value Theorem (Theorem 1(b), Step 3 — discharges P5):**
If $h \in C^0(\mathbb{R}^2) \cap C^1(\mathbb{R}^2 \setminus \{0\})$ and $g \in C^0(\mathbb{R}^2)$
is ANY continuous function agreeing with $\mathbf{x} \cdot \nabla h(\mathbf{x})$ on
$\mathbb{R}^2 \setminus \{0\}$ (without assuming $g(0) = 0$), then $g(0) = 0$ and therefore
$g(\mathbf{x}) = \mathrm{fderiv}\,\mathbb{R}\,h\,\mathbf{x}\,\mathbf{x}$ everywhere on $\mathbb{R}^2$. -/
theorem radial_ext_zero_eq_zero {h g : R2 → ℝ} (hh : Continuous h)
    (hd : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hg : Continuous g) (hge : ∀ x : R2, x ≠ 0 → g x = fderiv ℝ h x x) :
    g 0 = 0 ∧ ∀ x : R2, g x = fderiv ℝ h x x := by
  let e : R2 := WithLp.toLp 2 ![1, 0]
  have he_ne : e ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : R2 => v 0) h0
    change (1 : ℝ) = 0 at h1
    norm_num at h1
  have hex_xi : ∀ n : ℕ, ∃ ξ ∈ Set.Ioo (1 / (2 * ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)),
      g (ξ • e) / ξ = (h ((1 / ((n : ℝ) + 1)) • e) - h ((1 / (2 * ((n : ℝ) + 1))) • e)) /
        (1 / ((n : ℝ) + 1) - 1 / (2 * ((n : ℝ) + 1))) := by
    intro n
    set r : ℝ := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hlt : r / 2 < r := half_lt_self hr
    have h1 : 1 / (2 * ((n : ℝ) + 1)) = r / 2 := by unfold r; field_simp
    rw [h1]
    have hf_cont : ContinuousOn (fun s : ℝ => h (s • e)) (Set.Icc (r / 2) r) :=
      (hh.comp (continuous_id.smul continuous_const)).continuousOn
    have hf_deriv : ∀ s ∈ Set.Ioo (r / 2) r,
        HasDerivAt (fun t : ℝ => h (t • e)) (g (s • e) / s) s := by
      intro s hs
      have hs_pos : 0 < s := lt_trans (half_pos hr) hs.1
      have hne : s • e ≠ 0 := smul_ne_zero hs_pos.ne' he_ne
      have hd' := radial_deriv hs_pos e hd
      rwa [← hge (s • e) hne] at hd'
    exact exists_hasDerivAt_eq_slope (fun s : ℝ => h (s • e)) (fun s : ℝ => g (s • e) / s)
      hlt hf_cont hf_deriv
  choose ξ hξ_mem hξ_eq using hex_xi
  have hr_lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h1.congr fun n => (one_div _).symm
  have hξ_lim : Tendsto ξ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_lim
      (fun n => le_trans (by positivity : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1))) (hξ_mem n).1.le)
      (fun n => (hξ_mem n).2.le)
  have hg_lim : Tendsto (fun n => |g (ξ n • e)|) atTop (𝓝 |g 0|) := by
    have h1 : Tendsto (fun n => ξ n • e) atTop (𝓝 ((0 : ℝ) • e)) :=
      hξ_lim.smul_const e
    rw [zero_smul] at h1
    exact ((continuous_abs.comp hg).tendsto 0).comp h1
  have hr2_lim : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h := hr_lim.div_const 2
    rw [zero_div] at h
    exact h.congr fun n => by field_simp
  have hdiff_lim : Tendsto (fun n : ℕ =>
      2 * |h ((1 / ((n : ℝ) + 1)) • e) - h ((1 / (2 * ((n : ℝ) + 1))) • e)|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => h ((1 / ((n : ℝ) + 1)) • e)) atTop (𝓝 (h 0)) := by
      have := hr_lim.smul_const e; rw [zero_smul] at this; exact (hh.tendsto 0).comp this
    have h2 : Tendsto (fun n : ℕ => h ((1 / (2 * ((n : ℝ) + 1))) • e)) atTop (𝓝 (h 0)) := by
      have := hr2_lim.smul_const e; rw [zero_smul] at this; exact (hh.tendsto 0).comp this
    have h3 := (h1.sub h2).abs.const_mul 2
    simpa [sub_self, abs_zero, mul_zero] using h3
  have hbound : ∀ n : ℕ, |g (ξ n • e)| ≤
      2 * |h ((1 / ((n : ℝ) + 1)) • e) - h ((1 / (2 * ((n : ℝ) + 1))) • e)| := by
    intro n
    set r : ℝ := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hξ_pos : 0 < ξ n := lt_trans (by positivity : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1))) (hξ_mem n).1
    have hξ_lt : ξ n < r := (hξ_mem n).2
    have hden : r - 1 / (2 * ((n : ℝ) + 1)) = r / 2 := by unfold r; field_simp; ring
    have heq := hξ_eq n
    rw [show 1 / ((n : ℝ) + 1) = r from rfl, hden] at heq
    have hg_eq : g (ξ n • e) = (2 * ξ n / r) * (h (r • e) - h ((1 / (2 * ((n : ℝ) + 1))) • e)) := by
      have hmul := congrArg (fun z => ξ n * z) heq
      field_simp [hξ_pos.ne', hr.ne'] at hmul ⊢
      linarith
    rw [hg_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * ξ n / r)]
    have hfac : 2 * ξ n / r ≤ 2 := by
      rw [div_le_iff₀ hr]; linarith
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hg0_le : |g 0| ≤ 0 := le_of_tendsto_of_tendsto hg_lim hdiff_lim (Eventually.of_forall hbound)
  have hg0 : g 0 = 0 := abs_eq_zero.mp (le_antisymm hg0_le (abs_nonneg _))
  refine ⟨hg0, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [hg0]
  · exact hge x hx

theorem radial_work (P : ContactPressure E d h u p) {hE : 0 < E}
    (D : FractionalSobolevData E hE) (hh : Continuous h)
    (hd : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hg : Continuous (fun x => fderiv ℝ h x x)) :
    U_el E u = ∫ x, fderiv ℝ h x x ∂p := by
  let g := fun x => fderiv ℝ h x x
  let F := fun t : ℝ => fun x : R2 => d-h (t • x)
  let G := fun t : ℝ => fun x : R2 => -(g (t • x)/t)
  let J := Icc (1/2:ℝ) 2
  have hJ : J ∈ 𝓝 (1:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hg' : Continuous g := hg
  have hG : ContinuousOn G.uncurry (J ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × R2 => -(g (z.1 • z.2)/z.1)) _
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).neg
    exact fun z hz => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz.1.1).ne'
  have hvar := P.variation F G 1 hJ isCompact_Icc (by intro t; unfold F; fun_prop)
    hG (by unfold G; fun_prop) (fun t ht x =>
      (radial_deriv (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ht.1) x hd).const_sub d)
  have hm : IsLocalMin (fun t : ℝ => t⁻¹ * U_el E u - ∫ x, F t x ∂p) 1 := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
    have htest := P.test_motion D hh (dilation_motion ht)
    change (∫ x, F t x ∂p) ≤ U_el E u + U_el E (dilate t u) at htest
    rw [U_el_dilate _ _ ht] at htest
    have h1 : (∫ x, F 1 x ∂p) = 2*U_el E u := by simpa [F] using P.work hE
    change (1:ℝ)⁻¹ * U_el E u - (∫ x, F 1 x ∂p) ≤ _
    rw [h1,inv_one,one_mul]
    linarith
  have hz := hm.hasDerivAt_eq_zero (((hasDerivAt_inv one_ne_zero).mul_const (U_el E u)).sub hvar)
  simp only [G,one_smul,div_one,integral_neg,inv_one,one_pow,neg_mul,one_mul] at hz
  unfold g at hz
  linarith

theorem horizontal (P : ContactPressure E d h u p) {hE : 0 < E}
    (D : FractionalSobolevData E hE) (hh : ContDiff ℝ 1 h) (v : R2) :
    (∫ x, fderiv ℝ h x v ∂p) = 0 := by
  let F := fun t : ℝ => fun x : R2 => d-h (x+t • v)
  let G := fun t : ℝ => fun x : R2 => -(fderiv ℝ h (x+t • v) v)
  have hc := hh.continuous
  have hg := hh.continuous_fderiv one_ne_zero
  have hF (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have hG : Continuous G.uncurry := by
    change Continuous (fun z : ℝ × R2 => -(fderiv ℝ h (z.2+z.1 • v) v))
    fun_prop
  have hdiff (t : ℝ) (x : R2) : HasDerivAt (fun s => F s x) (G t x) t := by
    have h1 : HasDerivAt (fun s : ℝ => x+s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (((hh.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1).const_sub d
  have hvar := P.variation F G 0 (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    isCompact_Icc hF hG.continuousOn (by unfold G; fun_prop) (fun t _ => hdiff t)
  have hm : IsLocalMax (fun t : ℝ => ∫ x, F t x ∂p) 0 := by
    refine Eventually.of_forall fun t => ?_
    have htest := P.test_motion D hc (translation_motion (t • v))
    change (∫ x, F t x ∂p) ≤ U_el E u + U_el E (translate (t • v) u) at htest
    rw [U_el_translate] at htest
    have h0 : (∫ x, F 0 x ∂p) = 2*U_el E u := by simpa [F] using P.work hE
    change (∫ x, F t x ∂p) ≤ ∫ x, F 0 x ∂p
    linarith
  simpa [G,integral_neg] using hm.hasDerivAt_eq_zero hvar

end AdhesionContactLaw.ContactPressure
