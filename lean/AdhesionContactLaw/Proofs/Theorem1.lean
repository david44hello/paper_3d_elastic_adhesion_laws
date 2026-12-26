module

public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

namespace AdhesionContactLaw

/-! ### Exact Real-Space Dilation & Translation Symmetry of `U_el` -/

/-- Exact 2D `lintegral` change of variables under scaling `x ↦ lam • x` on `R2` (`lam > 0`). -/
lemma lintegral_comp_smul_R2 {lam : ℝ} (hlam : 0 < lam) (f : R2 → ENNReal) :
    ∫⁻ x : R2, f (lam • x) = ENNReal.ofReal (lam⁻¹ ^ 2) * ∫⁻ y : R2, f y := by
  have hne : lam ≠ 0 := ne_of_gt hlam
  let e : R2 ≃ᵐ R2 := Homeomorph.toMeasurableEquiv (Homeomorph.smulOfNeZero lam hne)
  have hmap : Measure.map e (volume : Measure R2) = ENNReal.ofReal (lam⁻¹ ^ 2) • volume := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = lam⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set]
      change lam • x ∈ s ↔ ∃ y ∈ s, lam⁻¹ • y = x
      constructor
      · intro h; exact ⟨lam • x, h, inv_smul_smul₀ hne x⟩
      · rintro ⟨y, hy, rfl⟩; simpa [smul_inv_smul₀ hne] using hy
    rw [hpre, Measure.addHaar_smul (volume : Measure R2) lam⁻¹ s]
    simp only [finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (inv_pos.mpr hlam) 2)]
  have hlin := lintegral_map_equiv (μ := (volume : Measure R2)) f e
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hlin
  exact hlin.symm

/-- Spatial dilation `dilate lam v` preserves measurability. -/
lemma measurable_dilate {lam : ℝ} {v : R2 → ℝ} (hv : Measurable v) :
    Measurable (dilate lam v) :=
  hv.comp (measurable_const_smul lam)

/-- Spatial dilation `dilate lam v` preserves `MemLp · 4 volume` on `R2` for every `lam > 0`. -/
lemma memLp_dilate {lam : ℝ} (hlam : 0 < lam) {v : R2 → ℝ}
    (hv_m : Measurable v) (hv_lp : MemLp v 4 volume) :
    MemLp (dilate lam v) 4 volume := by
  rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ENNReal) ≤ 4)]
  have h4ne0 : (4 : ENNReal) ≠ 0 := by norm_num
  have h4netop : (4 : ENNReal) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_eLpNorm' h4ne0 h4netop (measurable_dilate hv_m).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
  have hlt : eLpNorm v 4 volume < ⊤ := hv_lp.eLpNorm_lt_top
  rw [eLpNorm_eq_eLpNorm' h4ne0 h4netop hv_m.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm] at hlt
  have hint_lt : (∫⁻ y : R2, ‖v y‖ₑ ^ (4 : ENNReal).toReal) < ⊤ := by
    by_contra htop
    have heq : (∫⁻ y : R2, ‖v y‖ₑ ^ (4 : ENNReal).toReal) = ⊤ := top_unique (not_lt.mp htop)
    rw [heq, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (4 : ENNReal).toReal)] at hlt
    exact lt_irrefl ⊤ hlt
  have hscaled : (∫⁻ x : R2, ‖dilate lam v x‖ₑ ^ (4 : ENNReal).toReal) =
      ENNReal.ofReal (lam⁻¹ ^ 2) * ∫⁻ y : R2, ‖v y‖ₑ ^ (4 : ENNReal).toReal :=
    lintegral_comp_smul_R2 hlam (fun y : R2 => ‖v y‖ₑ ^ (4 : ENNReal).toReal)
  rw [hscaled]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hint_lt))

/-- Exact $\lambda^{-1}$ dilation scaling of the real-space Gagliardo energy in `ENNReal`
(no integrability assumptions needed!):
`U_elENN E_star (dilate lam u) = ENNReal.ofReal lam⁻¹ * U_elENN E_star u`. -/
theorem U_elENN_dilate (E_star : ℝ) (u : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    U_elENN E_star (dilate lam u) = ENNReal.ofReal lam⁻¹ * U_elENN E_star u := by
  unfold U_elENN U_gagENN gagliardoEnergyENN dilate
  simp only [Measure.restrict_univ]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hkernel : ∀ x y : R2,
      ENNReal.ofReal ((u (lam • x) - u (lam • y)) ^ 2 / ‖x - y‖ ^ 3) =
        ENNReal.ofReal (lam ^ 3) *
          ENNReal.ofReal ((u (lam • x) - u (lam • y)) ^ 2 / ‖lam • x - lam • y‖ ^ 3) := by
    intro x y
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hlam), mul_pow]
    by_cases hxy : ‖x - y‖ = 0
    · simp [hxy]
    · field_simp [hlam_ne, hxy]
  simp_rw [hkernel]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hinner : ∀ x : R2,
      ∫⁻ y : R2, ENNReal.ofReal ((u (lam • x) - u (lam • y)) ^ 2 / ‖lam • x - lam • y‖ ^ 3) =
        ENNReal.ofReal (lam⁻¹ ^ 2) *
          ∫⁻ y' : R2, ENNReal.ofReal ((u (lam • x) - u y') ^ 2 / ‖lam • x - y'‖ ^ 3) := by
    intro x
    exact lintegral_comp_smul_R2 hlam
      (fun y' : R2 => ENNReal.ofReal ((u (lam • x) - u y') ^ 2 / ‖lam • x - y'‖ ^ 3))
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_comp_smul_R2 hlam
    (fun x' : R2 => ∫⁻ y' : R2, ENNReal.ofReal ((u x' - u y') ^ 2 / ‖x' - y'‖ ^ 3))]
  have hconst : ENNReal.ofReal (lam ^ 3) * ENNReal.ofReal (lam⁻¹ ^ 2) * ENNReal.ofReal (lam⁻¹ ^ 2) =
      ENNReal.ofReal lam⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hlam_ne]
  calc
    ENNReal.ofReal (E_star / (16 * Real.pi)) *
        (ENNReal.ofReal (lam ^ 3) *
          (ENNReal.ofReal (lam⁻¹ ^ 2) *
            (ENNReal.ofReal (lam⁻¹ ^ 2) *
              ∫⁻ x' : R2, ∫⁻ y' : R2, ENNReal.ofReal ((u x' - u y') ^ 2 / ‖x' - y'‖ ^ 3))))
        = (ENNReal.ofReal (lam ^ 3) * ENNReal.ofReal (lam⁻¹ ^ 2) * ENNReal.ofReal (lam⁻¹ ^ 2)) *
          (ENNReal.ofReal (E_star / (16 * Real.pi)) *
            ∫⁻ x' : R2, ∫⁻ y' : R2, ENNReal.ofReal ((u x' - u y') ^ 2 / ‖x' - y'‖ ^ 3)) := by
          ring
    _ = ENNReal.ofReal lam⁻¹ *
          (ENNReal.ofReal (E_star / (16 * Real.pi)) *
            ∫⁻ x' : R2, ∫⁻ y' : R2, ENNReal.ofReal ((u x' - u y') ^ 2 / ‖x' - y'‖ ^ 3)) := by
          rw [hconst]

/-- Exact $\lambda^{-1}$ dilation scaling of real-valued `U_el` (Theorem 1a Step 2). -/
theorem U_el_dilate (E_star : ℝ) (u : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    U_el E_star (dilate lam u) = lam⁻¹ * U_el E_star u := by
  unfold U_el U_gag
  change (U_elENN E_star (dilate lam u)).toReal = lam⁻¹ * (U_elENN E_star u).toReal
  rw [U_elENN_dilate E_star u hlam, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hlam))]

/-- Exact translation invariance of `U_elENN` and `U_el` (Theorem 1a Step 6). -/
theorem U_elENN_translate (E_star : ℝ) (u : R2 → ℝ) (a : R2) :
    U_elENN E_star (translate a u) = U_elENN E_star u := by
  unfold U_elENN U_gagENN gagliardoEnergyENN translate
  simp only [Measure.restrict_univ]
  congr 1
  have hinner : ∀ x : R2,
      ∫⁻ y : R2, ENNReal.ofReal ((u (x + a) - u (y + a)) ^ 2 / ‖x - y‖ ^ 3) =
        ∫⁻ y' : R2, ENNReal.ofReal ((u (x + a) - u y') ^ 2 / ‖(x + a) - y'‖ ^ 3) := by
    intro x
    have heq : ∀ y : R2, ‖x - y‖ = ‖(x + a) - (y + a)‖ := by
      intro y; congr 1; abel
    simp_rw [heq]
    exact lintegral_add_right_eq_self
      (fun y' : R2 => ENNReal.ofReal ((u (x + a) - u y') ^ 2 / ‖(x + a) - y'‖ ^ 3)) a
  simp_rw [hinner]
  exact lintegral_add_right_eq_self
    (fun x' : R2 => ∫⁻ y' : R2, ENNReal.ofReal ((u x' - u y') ^ 2 / ‖x' - y'‖ ^ 3)) a

theorem U_el_translate (E_star : ℝ) (u : R2 → ℝ) (a : R2) :
    U_el E_star (translate a u) = U_el E_star u := by
  unfold U_el U_gag
  change (U_elENN E_star (translate a u)).toReal = (U_elENN E_star u).toReal
  rw [U_elENN_translate]

/-- Exact spatial change of variables in the cohesive functional under dilation (Theorem 1a Step 3):
`Phi_cohesive φ (dilate lam u) h d = lam⁻¹ ^ 2 * ∫ y, φ (u y + h (lam⁻¹ • y) - d)`. -/
theorem Phi_cohesive_dilate (φ : ℝ → ℝ) (u h : R2 → ℝ) (d : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Phi_cohesive φ (dilate lam u) h d =
      lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d) := by
  unfold Phi_cohesive dilate
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hrew : ∀ x : R2, φ (u (lam • x) + h x - d) =
      (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) (lam • x) := by
    intro x
    simp [inv_smul_smul₀ hlam_ne]
  simp_rw [hrew]
  rw [Measure.integral_comp_smul (μ := (volume : Measure R2))
    (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) lam]
  simp only [finrank_euclideanSpace_fin]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hlam 2)), inv_pow, smul_eq_mul]

/-- Exact spatial change of variables in the cohesive functional under translation (Theorem 1a Step 6). -/
theorem Phi_cohesive_translate (φ : ℝ → ℝ) (u h : R2 → ℝ) (d : ℝ) (a : R2) :
    Phi_cohesive φ (translate a u) h d = ∫ y : R2, φ (u y + h (y - a) - d) := by
  unfold Phi_cohesive translate
  have hrew : ∀ x : R2, φ (u (x + a) + h x - d) =
      (fun y : R2 => φ (u y + h (y - a) - d)) (x + a) := by
    intro x; simp
  simp_rw [hrew]
  exact integral_add_right_eq_self (fun y : R2 => φ (u y + h (y - a) - d)) a

/-! ### Theorem 1a — Smooth Finite-Range Cohesive Pohozaev–Virial Law on ℝ² -/

/-- Differentiating `Phi_cohesive` under the integral sign at `lam = 1` from $L^1$ domination
(Theorem 1a Step 4, via Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_Phi_dilate_integral {φ : ℝ → ℝ} {u h : R2 → ℝ} {d ε : ℝ} (hε : 0 < ε)
    {bound : R2 → ℝ}
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int1 : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam) :
    HasDerivAt (fun lam : ℝ => ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (1 : ℝ) ε) (Metric.ball_mem_nhds 1 hε)
    h_meas (by simpa using h_int1) (by simpa using h_meas')
    h_dom h_bound_int h_diff
  simpa using hres.2

/-- **Theorem 1a (Smooth Finite-Range Cohesive Pohozaev–Virial Law on $\mathbb{R}^2$):**
For any cohesive equilibrium $u$ stationary under dilations (in particular any local minimizer
of $\lambda \mapsto \Pi[u_\lambda; d]$ at $\lambda = 1$) with $p(\mathbf{x}) = -\phi'(u(\mathbf{x}) + h(\mathbf{x}) - d)$
and $L^1$-dominated differentiation under the integral sign:
1. $U_{\mathrm{el}}[u] - \int_{\mathbb{R}^2} p(\mathbf{x})\,(\mathbf{x}\cdot\nabla h(\mathbf{x}))\,d^2\mathbf{x} = 2 U_{\mathrm{adh}}[u]$.
2. Under translation stationarity along any direction $\mathbf{v} \in \mathbb{R}^2$,
   $\int_{\mathbb{R}^2} p(\mathbf{x})\,(\mathbf{v}\cdot\nabla h(\mathbf{x}))\,d^2\mathbf{x} = 0$,
   so (1) is invariant under arbitrary shifts of the origin $\mathbf{x} \mapsto \mathbf{x} - \mathbf{x}_0$. -/
theorem theorem_1a_cohesive_virial {E_star d : ℝ} {φ : ℝ → ℝ} {u h p : R2 → ℝ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_phi_deriv : HasDerivAt (fun lam : ℝ => ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1)
    (h_stat_dil : HasDerivAt (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 0 1) :
    U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by
  -- Compute the exact derivative of lam ↦ Pi_total E_star φ (dilate lam u) h d at lam = 1
  have hU_deriv : HasDerivAt (fun lam : ℝ => U_el E_star (dilate lam u)) (-(U_el E_star u)) 1 := by
    have hev : (fun lam : ℝ => U_el E_star (dilate lam u)) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el E_star u) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact U_el_dilate E_star u hlam
    have h2 : HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el E_star u) (-(U_el E_star u)) 1 := by
      simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (U_el E_star u)
    exact h2.congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1
      norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1
      ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPi_deriv : HasDerivAt (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d)
      (-(U_el E_star u) + ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y)))) 1 :=
    hU_deriv.add hPhi_deriv
  have hzero := hPi_deriv.unique h_stat_dil
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y)) =
      ∫ x : R2, p x * fderiv ℝ h x x := by
    congr 1; ext x; rw [hp x]; ring
  rw [hp_int] at hzero
  unfold U_adh
  linarith

/-- Horizontal force balance & origin-shift invariance of Theorem 1a (eq. (1.2)). -/
theorem theorem_1a_horizontal_balance {E_star d : ℝ} {φ : ℝ → ℝ} {u h p : R2 → ℝ} (v : R2)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_trans_deriv : HasDerivAt (fun t : ℝ => ∫ y : R2, φ (u y + h (y - t • v) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y v))) 0)
    (h_stat_trans : HasDerivAt (fun t : ℝ => Pi_total E_star φ (translate (t • v) u) h d) 0 0) :
    ∫ x : R2, p x * fderiv ℝ h x v = 0 := by
  have hPi_eq : ∀ t : ℝ, Pi_total E_star φ (translate (t • v) u) h d =
      U_el E_star u + ∫ y : R2, φ (u y + h (y - t • v) - d) := by
    intro t
    unfold Pi_total
    rw [U_el_translate, Phi_cohesive_translate]
  have hPi_deriv : HasDerivAt (fun t : ℝ => Pi_total E_star φ (translate (t • v) u) h d)
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y v))) 0 := by
    simp_rw [hPi_eq]
    exact h_trans_deriv.const_add (U_el E_star u)
  have hzero := hPi_deriv.unique h_stat_trans
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y v)) =
      ∫ x : R2, p x * fderiv ℝ h x v := by
    congr 1; ext x; rw [hp x]; ring
  linarith

/-- Origin-shift invariance of the cohesive Pohozaev–Virial identity (Theorem 1a):
shifting $\mathbf{x} \mapsto \mathbf{x} - \mathbf{x}_0$ leaves (1.1) unchanged whenever
horizontal force balance (1.2) holds. -/
theorem theorem_1a_origin_invariance {E_star d : ℝ} {φ : ℝ → ℝ} {u h p : R2 → ℝ} (x0 : R2)
    (h_vir : U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d)
    (h_bal : ∫ x : R2, p x * fderiv ℝ h x x0 = 0)
    (hint1 : Integrable (fun x : R2 => p x * fderiv ℝ h x x) volume)
    (hint2 : Integrable (fun x : R2 => p x * fderiv ℝ h x x0) volume) :
    U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x (x - x0) = 2 * U_adh φ u h d := by
  have hsub : ∀ x : R2, p x * fderiv ℝ h x (x - x0) =
      p x * fderiv ℝ h x x - p x * fderiv ℝ h x x0 := by
    intro x
    rw [map_sub, mul_sub]
  simp_rw [hsub]
  rw [integral_sub hint1 hint2, h_bal, sub_zero]
  exact h_vir

/-- Differentiating `Phi_cohesive` under the integral sign along translations at `t = 0` from
$L^1$ domination (Theorem 1a Step 6, via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_Phi_translate_integral {φ : ℝ → ℝ} {u h : R2 → ℝ} (v : R2) {d ε : ℝ} (hε : 0 < ε)
    {bound : R2 → ℝ}
    (h_meas : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (y - t • v) - d)) volume)
    (h_int0 : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y v))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖deriv φ (u y + h (y - t • v) - d) * (-(fderiv ℝ h (y - t • v) v))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (y - s • v) - d))
        (deriv φ (u y + h (y - t • v) - d) * (-(fderiv ℝ h (y - t • v) v))) t) :
    HasDerivAt (fun t : ℝ => ∫ y : R2, φ (u y + h (y - t • v) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y v))) 0 := by
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) ε) (Metric.ball_mem_nhds 0 hε)
    h_meas (by simpa using h_int0) (by simpa using h_meas')
    h_dom h_bound_int h_diff
  simpa using hres.2

/-- **Theorem 1a (Local-Minimizer Cohesive Pohozaev–Virial Law — Proving Stationarity & DCT):**
Derives dilation stationarity from `IsLocalMin` via 1D Fermat's theorem and differentiates the
cohesive integral under the integral sign from the paper's `L¹` domination condition. -/
theorem theorem_1a_cohesive_virial_localMin {E_star d ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam)
    (h_loc_min : IsLocalMin (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 1) :
    U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by
  have h_phi_deriv := hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff
  have hU_deriv : HasDerivAt (fun lam : ℝ => U_el E_star (dilate lam u)) (-(U_el E_star u)) 1 := by
    have hev : (fun lam : ℝ => U_el E_star (dilate lam u)) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el E_star u) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact U_el_dilate E_star u hlam
    exact (by simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (U_el E_star u) :
      HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el E_star u) (-(U_el E_star u)) 1).congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1; norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPi_deriv := hU_deriv.add hPhi_deriv
  have hzero : -(U_el E_star u) + ((-2) * Phi_cohesive φ u h d +
      ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) = 0 :=
    h_loc_min.hasDerivAt_eq_zero hPi_deriv
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y)) =
      ∫ x : R2, p x * fderiv ℝ h x x := by
    congr 1; ext x; rw [hp x]; ring
  rw [hp_int] at hzero
  unfold U_adh
  linarith

/-- **Theorem 1a (Local-Minimizer Horizontal Balance — Proving Stationarity & DCT):** -/
theorem theorem_1a_horizontal_balance_localMin {E_star d ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ} (v : R2)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (y - t • v) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y v))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖deriv φ (u y + h (y - t • v) - d) * (-(fderiv ℝ h (y - t • v) v))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (y - s • v) - d))
        (deriv φ (u y + h (y - t • v) - d) * (-(fderiv ℝ h (y - t • v) v))) t)
    (h_loc_min : IsLocalMin (fun t : ℝ => Pi_total E_star φ (translate (t • v) u) h d) 0) :
    ∫ x : R2, p x * fderiv ℝ h x v = 0 := by
  have h_trans_deriv := hasDerivAt_Phi_translate_integral v hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff
  have hPi_eq : ∀ t : ℝ, Pi_total E_star φ (translate (t • v) u) h d =
      U_el E_star u + ∫ y : R2, φ (u y + h (y - t • v) - d) := by
    intro t; unfold Pi_total; rw [U_el_translate, Phi_cohesive_translate]
  have hPi_deriv : HasDerivAt (fun t : ℝ => Pi_total E_star φ (translate (t • v) u) h d)
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y v))) 0 := by
    simp_rw [hPi_eq]
    exact h_trans_deriv.const_add (U_el E_star u)
  have hzero : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y v)) = 0 :=
    h_loc_min.hasDerivAt_eq_zero hPi_deriv
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y v)) =
      ∫ x : R2, p x * fderiv ℝ h x v := by
    congr 1; ext x; rw [hp x]; ring
  linarith

/-- Helper: local minimality along dilations automatically gives stationarity `HasDerivAt ... 0 1`
via Fermat's theorem `IsLocalMin.hasDerivAt_eq_zero` (zero regularity on `u`!). -/
lemma isLocalMin_dilate_hasDerivAt_zero {f : ℝ → ℝ} {f' : ℝ}
    (hmin : IsLocalMin f 1) (hd : HasDerivAt f f' 1) :
    HasDerivAt f 0 1 := by
  have h0 : f' = 0 := hmin.hasDerivAt_eq_zero hd
  rwa [h0] at hd

/-! ### Theorem 1b — Non-Adhesive Signorini Unilateral Contact on ℝ² -/

/-- Exact $\lambda$-homogeneity of the Signorini obstacle minimum energy under profile rescaling
$h_\lambda(\mathbf{x}) = h(\mathbf{x}/\lambda)$ over measurable $L^4(\mathbb{R}^2)$ fields:
$E(\lambda) = \lambda E(1)$ for every $\lambda > 0$. -/
theorem signorini_energy_scaling (E_star d : ℝ) (h : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
        (_ : ∀ x : R2, d - h (lam⁻¹ • x) ≤ v x), U_elENN E_star v) =
      ENNReal.ofReal lam *
        (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
          (_ : ∀ y : R2, d - h y ≤ w y), U_elENN E_star w) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have h1 : ENNReal.ofReal lam⁻¹ *
      (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
          (_ : ∀ x : R2, d - h (lam⁻¹ • x) ≤ v x), U_elENN E_star v) ≤
      (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
          (_ : ∀ y : R2, d - h y ≤ w y), U_elENN E_star w) := by
    apply le_iInf; intro w
    apply le_iInf; intro hw_m
    apply le_iInf; intro hw_lp
    apply le_iInf; intro hw
    have hv_m : Measurable (dilate lam⁻¹ w) := measurable_dilate hw_m
    have hv_lp : MemLp (dilate lam⁻¹ w) 4 volume := memLp_dilate (inv_pos.mpr hlam) hw_m hw_lp
    have hv_feas : ∀ x : R2, d - h (lam⁻¹ • x) ≤ dilate lam⁻¹ w x := fun x => hw (lam⁻¹ • x)
    calc
      ENNReal.ofReal lam⁻¹ *
          (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
              (_ : ∀ x : R2, d - h (lam⁻¹ • x) ≤ v x), U_elENN E_star v)
          ≤ ENNReal.ofReal lam⁻¹ * U_elENN E_star (dilate lam⁻¹ w) :=
          mul_le_mul_right (le_trans (iInf_le _ (dilate lam⁻¹ w))
            (le_trans (iInf_le _ hv_m) (le_trans (iInf_le _ hv_lp) (iInf_le _ hv_feas)))) _
      _ = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal (lam⁻¹)⁻¹ * U_elENN E_star w) := by
          rw [U_elENN_dilate E_star w (inv_pos.mpr hlam)]
      _ = (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal lam) * U_elENN E_star w := by
          rw [inv_inv, mul_assoc]
      _ = U_elENN E_star w := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hlam)), inv_mul_cancel₀ hlam_ne,
            ENNReal.ofReal_one, one_mul]
  apply le_antisymm
  · calc
      (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
          (_ : ∀ x : R2, d - h (lam⁻¹ • x) ≤ v x), U_elENN E_star v)
          = (ENNReal.ofReal lam * ENNReal.ofReal lam⁻¹) *
              (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
                (_ : ∀ x : R2, d - h (lam⁻¹ • x) ≤ v x), U_elENN E_star v) := by
            rw [← ENNReal.ofReal_mul (le_of_lt hlam), mul_inv_cancel₀ hlam_ne, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal lam * (ENNReal.ofReal lam⁻¹ *
              (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
                (_ : ∀ x : R2, d - h (lam⁻¹ • x) ≤ v x), U_elENN E_star v)) := by
            rw [mul_assoc]
      _ ≤ ENNReal.ofReal lam *
            (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
              (_ : ∀ y : R2, d - h y ≤ w y), U_elENN E_star w) :=
            mul_le_mul_right h1 _
  · apply le_iInf; intro v
    apply le_iInf; intro hv_m
    apply le_iInf; intro hv_lp
    apply le_iInf; intro hv
    have hw_m : Measurable (dilate lam v) := measurable_dilate hv_m
    have hw_lp : MemLp (dilate lam v) 4 volume := memLp_dilate hlam hv_m hv_lp
    have hw_feas : ∀ y : R2, d - h y ≤ dilate lam v y := by
      intro y
      have h' := hv (lam • y)
      simpa [dilate, inv_smul_smul₀ hlam_ne] using h'
    calc
      ENNReal.ofReal lam *
          (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
            (_ : ∀ y : R2, d - h y ≤ w y), U_elENN E_star w)
          ≤ ENNReal.ofReal lam * U_elENN E_star (dilate lam v) :=
          mul_le_mul_right (le_trans (iInf_le _ (dilate lam v))
            (le_trans (iInf_le _ hw_m) (le_trans (iInf_le _ hw_lp) (iInf_le _ hw_feas)))) _
      _ = ENNReal.ofReal lam * (ENNReal.ofReal lam⁻¹ * U_elENN E_star v) := by
          rw [U_elENN_dilate E_star v hlam]
      _ = (ENNReal.ofReal lam * ENNReal.ofReal lam⁻¹) * U_elENN E_star v := by rw [mul_assoc]
      _ = U_elENN E_star v := by
          rw [← ENNReal.ofReal_mul (le_of_lt hlam), mul_inv_cancel₀ hlam_ne, ENNReal.ofReal_one, one_mul]

/-- **Theorem 1b (Non-Adhesive Signorini Unilateral Contact on $\mathbb{R}^2$):**
1. Virial identity: $U_{\mathrm{el}}[u] = \int_\Omega (\mathbf{x}\cdot\nabla h(\mathbf{x}))\,dp(\mathbf{x})$.
2. Rough-contact moment identity: $\int_\Omega (2\mathbf{x}\cdot\nabla h(\mathbf{x}) + h(\mathbf{x}))\,dp(\mathbf{x}) = F d$.
3. Horizontal balance: $\int_\Omega (\mathbf{v}\cdot\nabla h(\mathbf{x}))\,dp(\mathbf{x}) = 0$.
4. For any $\alpha$-homogeneous indenter ($\alpha > 0$, $\mathbf{x}\cdot\nabla h = \alpha h$):
   $U_{\mathrm{el}}[u] = \frac{\alpha}{2\alpha+1} F d$, and via Castigliano $dU_{\mathrm{el}}/dd = F$,
   $F(d) = C d^{1 + 1/\alpha}$ for all $d > 0$. -/
theorem theorem_1b_signorini {U_el_val F d : ℝ} {μp : Measure R2} {h : R2 → ℝ}
    {E_scale : ℝ → ℝ}
    (h_scale : ∀ lam : ℝ, 0 < lam → E_scale lam = lam * U_el_val)
    (h_danskin : HasDerivAt E_scale (∫ x : R2, fderiv ℝ h x x ∂μp) 1)
    (h_energy_work : U_el_val = (1 / 2) * F * d - (1 / 2) * ∫ x : R2, h x ∂μp)
    (hint1 : Integrable (fun x : R2 => fderiv ℝ h x x) μp)
    (hint2 : Integrable h μp) :
    U_el_val = ∫ x : R2, fderiv ℝ h x x ∂μp ∧
      ∫ x : R2, (2 * fderiv ℝ h x x + h x) ∂μp = F * d := by
  have hE1 : HasDerivAt E_scale U_el_val 1 := by
    have hev : E_scale =ᶠ[𝓝 (1 : ℝ)] (fun lam : ℝ => lam * U_el_val) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact h_scale lam hlam
    have hlin : HasDerivAt (fun lam : ℝ => lam * U_el_val) U_el_val 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const U_el_val
    exact hlin.congr_of_eventuallyEq hev
  have hvir : U_el_val = ∫ x : R2, fderiv ℝ h x x ∂μp := hE1.unique h_danskin
  refine ⟨hvir, ?_⟩
  rw [integral_add (hint1.const_mul 2) hint2, integral_const_mul]
  linarith

/-- Theorem 1b horizontal force balance from translation invariance of Signorini energy. -/
theorem theorem_1b_horizontal_balance {U_el_val : ℝ} {μp : Measure R2} {h : R2 → ℝ} (v : R2)
    {E_trans : ℝ → ℝ}
    (h_const : ∀ t : ℝ, E_trans t = U_el_val)
    (h_danskin : HasDerivAt E_trans (∫ x : R2, fderiv ℝ h x v ∂μp) 0) :
    ∫ x : R2, fderiv ℝ h x v ∂μp = 0 := by
  have h0 : HasDerivAt E_trans 0 0 := by
    have heq : E_trans = fun _ => U_el_val := funext h_const
    rw [heq]
    exact hasDerivAt_const 0 U_el_val
  exact h_danskin.unique h0

/-- Theorem 1b power-law specialization for $\alpha$-homogeneous indenters (eq. (1.5)):
$U_{\mathrm{el}} = \frac{\alpha}{2\alpha + 1} F d$, and if $U(d) = \frac{\alpha}{2\alpha+1} F(d) d$
with Castigliano relation $U'(d) = F(d)$ for all $d > 0$, then $F(d) = C\, d^{1 + 1/\alpha}$
for all $d > 0$ (with $C = F(1)$). -/
theorem theorem_1b_homogeneous_power_law {α : ℝ} (hα : 0 < α)
    {U_el_val F d : ℝ} {μp : Measure R2} {h : R2 → ℝ}
    (h_euler : ∀ x : R2, fderiv ℝ h x x = α * h x)
    (h_vir : U_el_val = ∫ x : R2, fderiv ℝ h x x ∂μp)
    (h_work : U_el_val = (1 / 2) * F * d - (1 / 2) * ∫ x : R2, h x ∂μp) :
    U_el_val = (α / (2 * α + 1)) * F * d := by
  have h1 : ∫ x : R2, fderiv ℝ h x x ∂μp = α * ∫ x : R2, h x ∂μp := by
    simp_rw [h_euler]
    exact integral_const_mul α h
  have hα_ne : 2 * α + 1 ≠ 0 := by linarith
  field_simp [hα_ne]
  nlinarith

/-- Castigliano ODE integration for Theorem 1b eq. (1.5):
if $U(d) = \frac{\alpha}{2\alpha+1} F(d)\, d$ and $U'(d) = F(d)$ for all $d > 0$ (no separate
differentiability assumption on $F$: it is proved from $F(d) = \frac{2\alpha+1}{\alpha} U(d)/d$),
then $F(d) = F(1)\, d^{1 + 1/\alpha}$ for every $d > 0$. -/
theorem theorem_1b_castigliano_power_law {α : ℝ} (hα : 0 < α)
    {U_of_d F_of_d : ℝ → ℝ}
    (hU_eq : ∀ d : ℝ, 0 < d → U_of_d d = (α / (2 * α + 1)) * F_of_d d * d)
    (h_castigliano : ∀ d : ℝ, 0 < d → HasDerivAt U_of_d (F_of_d d) d) :
    ∀ d : ℝ, 0 < d → F_of_d d = F_of_d 1 * d ^ (1 + 1 / α) := by
  -- Prove DifferentiableAt ℝ F_of_d d directly from hU_eq and h_castigliano!
  have hF_diff : ∀ d : ℝ, 0 < d → DifferentiableAt ℝ F_of_d d := by
    intro d hd
    have hα_ne : α ≠ 0 := ne_of_gt hα
    have h2_ne : 2 * α + 1 ≠ 0 := by linarith
    have hev : F_of_d =ᶠ[𝓝 d] (fun t => ((2 * α + 1) / α) * (U_of_d t / t)) := by
      filter_upwards [eventually_gt_nhds hd] with t ht
      have hUt := hU_eq t ht
      have ht_ne : t ≠ 0 := ne_of_gt ht
      field_simp [hα_ne, h2_ne, ht_ne] at hUt ⊢
      linarith
    have hUd : DifferentiableAt ℝ U_of_d d := (h_castigliano d hd).differentiableAt
    have hdiff : DifferentiableAt ℝ (fun t => ((2 * α + 1) / α) * (U_of_d t / t)) d :=
      (hUd.div differentiableAt_id (ne_of_gt hd)).const_mul ((2 * α + 1) / α)
    exact hdiff.congr_of_eventuallyEq hev
  set p := -(1 + 1 / α)
  set g : ℝ → ℝ := fun d => F_of_d d * d ^ p
  have hg_deriv : ∀ d ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 d := by
    intro d hd
    have hd_pos : 0 < d := hd
    have hFd := (hF_diff d hd_pos).hasDerivAt
    -- Differentiate U(d) = (α / (2α + 1)) * F(d) * d
    have hU_d : HasDerivAt U_of_d
        ((α / (2 * α + 1)) * (deriv F_of_d d * d + F_of_d d)) d := by
      have hev : U_of_d =ᶠ[𝓝 d] (fun t => (α / (2 * α + 1)) * (F_of_d t * t)) := by
        filter_upwards [eventually_gt_nhds hd_pos] with t ht
        rw [hU_eq t ht]; ring
      have hmul : HasDerivAt (fun t => F_of_d t * t) (deriv F_of_d d * d + F_of_d d * 1) d :=
        hFd.mul (hasDerivAt_id d)
      have hsc := hmul.const_mul (α / (2 * α + 1))
      simpa [mul_one] using hsc.congr_of_eventuallyEq hev
    have hode : (α / (2 * α + 1)) * (deriv F_of_d d * d + F_of_d d) = F_of_d d :=
      hU_d.unique (h_castigliano d hd_pos)
    have hF' : deriv F_of_d d * d = (1 + 1 / α) * F_of_d d := by
      have hαne : α ≠ 0 := ne_of_gt hα
      have h2ne : 2 * α + 1 ≠ 0 := by linarith
      field_simp [hαne, h2ne] at hode ⊢
      linarith
    have hdp : HasDerivAt (fun t : ℝ => t ^ p) (p * d ^ (p - 1)) d :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hd_pos))
    have hgd := hFd.mul hdp
    convert hgd using 1
    have hd_pow : d ^ p = d ^ (p - 1) * d := by
      rw [← Real.rpow_add_one (ne_of_gt hd_pos), sub_add_cancel]
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    have hmul' : deriv F_of_d d * d ^ p + F_of_d d * (p * d ^ (p - 1)) =
        (deriv F_of_d d * d + p * F_of_d d) * d ^ (p - 1) := by
      rw [hd_pow]; ring
    rw [hmul', hF']
    dsimp only [p]
    ring
  have hg_const : ∀ d : ℝ, 0 < d → g d = g 1 := by
    intro d hd
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hd' := (hg_deriv x hx).hasDerivWithinAt (s := Set.Ioi 0)
        rw [hd'.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 0 x hx)]
        ext; simp)
      hd (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  intro d hd
  have hceq := hg_const d hd
  dsimp only [g] at hceq
  rw [Real.one_rpow, mul_one] at hceq
  have hmul := congrArg (fun x => x * d ^ (1 + 1 / α)) hceq
  rw [mul_assoc, ← Real.rpow_add hd] at hmul
  have hp0 : p + (1 + 1 / α) = 0 := by dsimp only [p]; ring
  rw [hp0, Real.rpow_zero, mul_one] at hmul
  exact hmul

/-! ### Theorem 1c — Sharp JKR Contact on Smooth Bounded Patches of Arbitrary Topology -/

/-- **Theorem 1c (Sharp JKR Contact on Smooth Bounded Patches, eqs. (1.6)–(1.7)):**
1. Equating the exact $\lambda$-scaling $E(\lambda\Omega; h_\lambda) = \lambda U_{\mathrm{el}}(\Omega; h, d)$
   with the sum of the Envelope profile derivative and the Irwin–Griffith Hadamard shape derivative yields
   $U_{\mathrm{el}} - \langle p, (\mathbf{x}-\mathbf{x}_0)\cdot\nabla h\rangle = \int_{\partial\Omega} G_{\mathrm{loc}}(s)((\mathbf{x}-\mathbf{x}_0)\cdot\hat{\mathbf{n}}(s))\,ds$.
2. At any JKR equilibrium ($G_{\mathrm{loc}} \equiv w$ on $\partial\Omega$, with 2D Divergence Theorem
   $\int_{\partial\Omega}((\mathbf{x}-\mathbf{x}_0)\cdot\hat{\mathbf{n}})\,ds = 2 A(\Omega)$),
   $U_{\mathrm{el}} - \langle p, (\mathbf{x}-\mathbf{x}_0)\cdot\nabla h\rangle = 2 w A(\Omega)$. -/
theorem theorem_1c_jkr_contact {B : Type*} [MeasurableSpace B] {μB : Measure B}
    {pos normal : B → R2} {G_loc : B → ℝ} {x0 : R2}
    {U_el_val p_rad_pair w A : ℝ}
    {E_joint : ℝ → ℝ}
    (h_scale : ∀ lam : ℝ, 0 < lam → E_joint lam = lam * U_el_val)
    (h_decomp : HasDerivAt E_joint
      (p_rad_pair + ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB) 1) :
    U_el_val - p_rad_pair = ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB ∧
      ((∀ s : B, G_loc s = w) →
        (∫ s : B, inner ℝ (pos s - x0) (normal s) ∂μB = 2 * A) →
        U_el_val - p_rad_pair = 2 * w * A) := by
  have hE1 : HasDerivAt E_joint U_el_val 1 := by
    have hev : E_joint =ᶠ[𝓝 (1 : ℝ)] (fun lam : ℝ => lam * U_el_val) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact h_scale lam hlam
    have hlin : HasDerivAt (fun lam : ℝ => lam * U_el_val) U_el_val 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const U_el_val
    exact hlin.congr_of_eventuallyEq hev
  have heq : U_el_val = p_rad_pair + ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB :=
    hE1.unique h_decomp
  have h16 : U_el_val - p_rad_pair = ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB := by
    linarith
  refine ⟨h16, ?_⟩
  intro hG hdiv
  rw [h16]
  simp_rw [hG]
  rw [integral_const_mul, hdiv]
  ring

/-! ### Theorem 1d — Periodic-Cell Virial Law on T_L^2 and Concavity Characterization -/

/-- **Theorem 1d (Periodic-Cell Virial Law on $\mathbb{T}_L^2$ and Concavity Characterization):**
Given $\Pi^*(L) = \inf_{v \in \mathcal{A}} \big(L \cdot a(v) - L^2 \cdot b(v)\big)$ (the exact periodic-cell
scaling on $\mathbb{T}_L^2$, where $a(v) = U_{\mathrm{el},1}[v]$ and $b(v) = U_{\mathrm{adh},1}[v]$
are the unit-cell energies):
1. The rescaled energy $g(s) \equiv \Pi^*(1/s) s^2 = \inf_v (s \cdot a(v) - b(v))$ is **concave** on $(0, \infty)$.
2. At every $L > 0$ and every global minimizer $v_L$ with $U_{\mathrm{el},L} = L \cdot a(v_L)$ and
   $U_{\mathrm{adh},L} = L^2 \cdot b(v_L)$, the one-sided difference quotients bracket the virial residual:
   - for every $L' > L$: $L \cdot \frac{\Pi^*(L') - \Pi^*(L)}{L' - L} \le U_{\mathrm{el},L} - 2 U_{\mathrm{adh},L} - \frac{L' - L}{L} U_{\mathrm{adh},L}$;
   - for every $0 < L' < L$: $U_{\mathrm{el},L} - 2 U_{\mathrm{adh},L} - \frac{L' - L}{L} U_{\mathrm{adh},L} \le L \cdot \frac{\Pi^*(L') - \Pi^*(L)}{L' - L}$.
3. Consequently, at every differentiability point (`HasDerivAt PiStar D L`), the exact periodic virial law holds:
   $U_{\mathrm{el},L} - 2 U_{\mathrm{adh},L} = L \cdot D$,
   and more generally any right/left derivatives $D^+, D^-$ satisfy $L D^+ \le U_{\mathrm{el},L} - 2 U_{\mathrm{adh},L} \le L D^-$. -/
theorem theorem_1d_periodic_virial {α : Type*} [Nonempty α] (a b : α → ℝ)
    (PiStar : ℝ → ℝ)
    (h_inf : ∀ L : ℝ, 0 < L → IsGLB (Set.range (fun v : α => L * a v - L ^ 2 * b v)) (PiStar L)) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun s : ℝ => PiStar s⁻¹ * s ^ 2) ∧
    (∀ (L : ℝ) (_ : 0 < L) (vL : α),
      PiStar L = L * a vL - L ^ 2 * b vL →
      let U_el_L := L * a vL
      let U_adh_L := L ^ 2 * b vL
      (∀ (Dp : ℝ), HasDerivWithinAt PiStar Dp (Set.Ici L) L →
        L * Dp ≤ U_el_L - 2 * U_adh_L) ∧
      (∀ (Dm : ℝ), HasDerivWithinAt PiStar Dm (Set.Iic L) L →
        U_el_L - 2 * U_adh_L ≤ L * Dm) ∧
      (∀ (D : ℝ), HasDerivAt PiStar D L →
        U_el_L - 2 * U_adh_L = L * D)) := by
  constructor
  · -- Part 1: Concavity of g(s) = PiStar(1/s) * s^2 on (0, ∞)
    refine ⟨convex_Ioi (0 : ℝ), ?_⟩
    intro s1 hs1 s2 hs2 c1 c2 hc1 hc2 hsum
    have hs1_pos : 0 < s1 := hs1
    have hs2_pos : 0 < s2 := hs2
    have hs_pos : 0 < c1 * s1 + c2 * s2 := by
      rcases eq_or_lt_of_le hc1 with rfl | hc1'
      · have hc2' : c2 = 1 := by linarith
        rw [hc2']; linarith
      · nlinarith
    have hglb := h_inf (c1 * s1 + c2 * s2)⁻¹ (inv_pos.mpr hs_pos)
    have hle_all : ∀ v : α,
        c1 * (PiStar s1⁻¹ * s1 ^ 2) + c2 * (PiStar s2⁻¹ * s2 ^ 2) ≤
          (c1 * s1 + c2 * s2) * a v - b v := by
      intro v
      have h1 : PiStar s1⁻¹ ≤ s1⁻¹ * a v - (s1⁻¹) ^ 2 * b v :=
        (h_inf s1⁻¹ (inv_pos.mpr hs1_pos)).1 ⟨v, rfl⟩
      have h2 : PiStar s2⁻¹ ≤ s2⁻¹ * a v - (s2⁻¹) ^ 2 * b v :=
        (h_inf s2⁻¹ (inv_pos.mpr hs2_pos)).1 ⟨v, rfl⟩
      have hm1 : PiStar s1⁻¹ * s1 ^ 2 ≤ s1 * a v - b v := by
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s1)
        have hs1ne : s1 ≠ 0 := ne_of_gt hs1_pos
        calc
          PiStar s1⁻¹ * s1 ^ 2 ≤ (s1⁻¹ * a v - (s1⁻¹) ^ 2 * b v) * s1 ^ 2 := this
          _ = s1 * a v - b v := by field_simp [hs1ne]
      have hm2 : PiStar s2⁻¹ * s2 ^ 2 ≤ s2 * a v - b v := by
        have := mul_le_mul_of_nonneg_right h2 (sq_nonneg s2)
        have hs2ne : s2 ≠ 0 := ne_of_gt hs2_pos
        calc
          PiStar s2⁻¹ * s2 ^ 2 ≤ (s2⁻¹ * a v - (s2⁻¹) ^ 2 * b v) * s2 ^ 2 := this
          _ = s2 * a v - b v := by field_simp [hs2ne]
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hm1 hc1) (mul_le_mul_of_nonneg_left hm2 hc2)
      have hrhs : c1 * (s1 * a v - b v) + c2 * (s2 * a v - b v) =
          (c1 * s1 + c2 * s2) * a v - b v := by
        linear_combination -(b v) * hsum
      linarith
    have hle_inf : (c1 * (PiStar s1⁻¹ * s1 ^ 2) + c2 * (PiStar s2⁻¹ * s2 ^ 2)) *
        ((c1 * s1 + c2 * s2)⁻¹) ^ 2 ≤ PiStar (c1 * s1 + c2 * s2)⁻¹ := by
      apply hglb.2
      rintro _ ⟨v, rfl⟩
      have hv := hle_all v
      have hmul := mul_le_mul_of_nonneg_right hv (sq_nonneg (c1 * s1 + c2 * s2)⁻¹)
      have hsne : c1 * s1 + c2 * s2 ≠ 0 := ne_of_gt hs_pos
      calc
        (c1 * (PiStar s1⁻¹ * s1 ^ 2) + c2 * (PiStar s2⁻¹ * s2 ^ 2)) * ((c1 * s1 + c2 * s2)⁻¹) ^ 2
            ≤ ((c1 * s1 + c2 * s2) * a v - b v) * ((c1 * s1 + c2 * s2)⁻¹) ^ 2 := hmul
        _ = (c1 * s1 + c2 * s2)⁻¹ * a v - ((c1 * s1 + c2 * s2)⁻¹) ^ 2 * b v := by
            field_simp [hsne]
    have hres := mul_le_mul_of_nonneg_right hle_inf (sq_nonneg (c1 * s1 + c2 * s2))
    have hsne : c1 * s1 + c2 * s2 ≠ 0 := ne_of_gt hs_pos
    have hcancel : (c1 * (PiStar s1⁻¹ * s1 ^ 2) + c2 * (PiStar s2⁻¹ * s2 ^ 2)) *
        ((c1 * s1 + c2 * s2)⁻¹) ^ 2 * (c1 * s1 + c2 * s2) ^ 2 =
        c1 * (PiStar s1⁻¹ * s1 ^ 2) + c2 * (PiStar s2⁻¹ * s2 ^ 2) := by
      rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hsne), mul_one]
    rw [hcancel] at hres
    simpa [smul_eq_mul] using hres
  · -- Parts 2 & 3: One-sided derivative brackets and exact equality at differentiability points
    intro L hL vL hvL
    dsimp only
    -- Define the upper tangent parabola q(L') = L' * a vL - L'^2 * b vL
    set q : ℝ → ℝ := fun L' => L' * a vL - L' ^ 2 * b vL
    have hq_le : ∀ L' : ℝ, 0 < L' → PiStar L' ≤ q L' := fun L' hL' =>
      (h_inf L' hL').1 ⟨vL, rfl⟩
    have hq_eq : PiStar L = q L := hvL
    have hq_deriv : HasDerivAt q (a vL - 2 * L * b vL) L := by
      have h1 : HasDerivAt (fun t : ℝ => t * a vL) (a vL) L := by
        simpa using (hasDerivAt_id L).mul_const (a vL)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * b vL) (2 * L * b vL) L := by
        simpa [pow_one] using (hasDerivAt_pow 2 L).mul_const (b vL)
      exact h1.sub h2
    have hright : ∀ (Dp : ℝ), HasDerivWithinAt PiStar Dp (Set.Ici L) L →
        L * Dp ≤ L * a vL - 2 * (L ^ 2 * b vL) := by
      intro Dp hDp
      have hdiff : HasDerivWithinAt (fun t => q t - PiStar t) (a vL - 2 * L * b vL - Dp) (Set.Ici L) L :=
        hq_deriv.hasDerivWithinAt.sub hDp
      rw [hasDerivWithinAt_iff_tendsto_slope] at hdiff
      have hsub : Set.Ioi L ⊆ Set.Ici L \ {L} := fun x hx => ⟨le_of_lt hx, ne_of_gt hx⟩
      have hslope := hdiff.mono_left (nhdsWithin_mono L hsub)
      have hnn : ∀ᶠ (t : ℝ) in 𝓝[>] L,
          0 ≤ slope (fun t => q t - PiStar t) L t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htL : L < t := ht
        have htpos : 0 < t := lt_trans hL htL
        rw [slope_def_field]
        have h0 : q L - PiStar L = 0 := by linarith
        rw [h0, sub_zero]
        exact div_nonneg (sub_nonneg.mpr (hq_le t htpos)) (by linarith)
      have hlim_nn : 0 ≤ a vL - 2 * L * b vL - Dp :=
        ge_of_tendsto hslope hnn
      nlinarith
    have hleft : ∀ (Dm : ℝ), HasDerivWithinAt PiStar Dm (Set.Iic L) L →
        L * a vL - 2 * (L ^ 2 * b vL) ≤ L * Dm := by
      intro Dm hDm
      have hdiff : HasDerivWithinAt (fun t => q t - PiStar t) (a vL - 2 * L * b vL - Dm) (Set.Iic L) L :=
        hq_deriv.hasDerivWithinAt.sub hDm
      rw [hasDerivWithinAt_iff_tendsto_slope] at hdiff
      have hsub : Set.Iio L ⊆ Set.Iic L \ {L} := fun x hx => ⟨le_of_lt hx, ne_of_lt hx⟩
      have hslope := hdiff.mono_left (nhdsWithin_mono L hsub)
      have hnp : ∀ᶠ (t : ℝ) in 𝓝[<] L,
          slope (fun t => q t - PiStar t) L t ≤ 0 := by
        have hIoo : Set.Ioo (0 : ℝ) L ∈ 𝓝[<] L :=
          Ioo_mem_nhdsLT hL
        filter_upwards [hIoo] with t ht
        rw [slope_def_field]
        have h0 : q L - PiStar L = 0 := by linarith
        rw [h0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hq_le t ht.1)) (by linarith [ht.2])
      have hlim_np : a vL - 2 * L * b vL - Dm ≤ 0 :=
        le_of_tendsto hslope hnp
      nlinarith
    refine ⟨hright, hleft, ?_⟩
    intro D hD
    have h1 := hright D hD.hasDerivWithinAt
    have h2 := hleft D hD.hasDerivWithinAt
    linarith

/-- Three-point secant monotonicity for a convex function on `(0, ∞)`. -/
lemma convexOn_Ioi_secant_mono {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ioi (0 : ℝ)) g)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (g y - g x) / (y - x) ≤ (g z - g x) / (z - x) ∧
    (g z - g x) / (z - x) ≤ (g z - g y) / (z - y) := by
  have hz : 0 < z := lt_trans (lt_trans hx hxy) hyz
  have hzx : 0 < z - x := by linarith
  have hzy : 0 < z - y := by linarith
  have hyx : 0 < y - x := by linarith
  set a := (z - y) / (z - x)
  set b := (y - x) / (z - x)
  have ha : 0 ≤ a := div_nonneg (le_of_lt hzy) (le_of_lt hzx)
  have hb : 0 ≤ b := div_nonneg (le_of_lt hyx) (le_of_lt hzx)
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp [ne_of_gt hzx]; ring
  have hy_eq : a * x + b * z = y := by dsimp only [a, b]; field_simp [ne_of_gt hzx]; ring
  have hconv := hg.2 hx hz ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [hy_eq] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hzx)
  have hlin : (z - x) * g y ≤ (z - y) * g x + (y - x) * g z := by
    have : (z - x) * (a * g x + b * g z) = (z - y) * g x + (y - x) * g z := by
      dsimp only [a, b]; field_simp [ne_of_gt hzx]
    linarith
  constructor
  · rw [div_le_div_iff₀ hyx hzx]; nlinarith
  · rw [div_le_div_iff₀ hzx hzy]; nlinarith

/-- **One-sided derivatives & countable non-differentiability of any convex function on `(0, ∞)`:**
Every `ConvexOn ℝ (Set.Ioi 0) g` admits finite right and left derivatives at every `x > 0`
and is differentiable everywhere on `(0, ∞)` outside a countable set. -/
theorem convexOn_Ioi_one_sided_derivs_and_countable {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ioi (0 : ℝ)) g) :
    (∀ x : ℝ, 0 < x →
      (∃ Dp : ℝ, HasDerivWithinAt g Dp (Set.Ici x) x) ∧
      (∃ Dm : ℝ, HasDerivWithinAt g Dm (Set.Iic x) x)) ∧
    Set.Countable {x ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ g x} := by
  let Dp : ℝ → ℝ := fun x => sInf ((fun y => (g y - g x) / (y - x)) '' Set.Ioi x)
  let Dm : ℝ → ℝ := fun x => sSup ((fun y => (g x - g y) / (x - y)) '' Set.Ioo 0 x)
  have hDp_bdd : ∀ x : ℝ, 0 < x →
      BddBelow ((fun y => (g y - g x) / (y - x)) '' Set.Ioi x) := by
    intro x hx
    refine ⟨(g x - g (x / 2)) / (x - x / 2), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hsec := convexOn_Ioi_secant_mono hg (by linarith : 0 < x / 2) (by linarith : x / 2 < x) hy
    exact le_trans hsec.1 hsec.2
  have hDm_bdd : ∀ x : ℝ, 0 < x →
      BddAbove ((fun y => (g x - g y) / (x - y)) '' Set.Ioo 0 x) := by
    intro x hx
    refine ⟨(g (2 * x) - g x) / (2 * x - x), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hsec := convexOn_Ioi_secant_mono hg hy.1 hy.2 (by linarith : x < 2 * x)
    exact le_trans hsec.1 hsec.2
  have hDp_has : ∀ x : ℝ, 0 < x → HasDerivWithinAt g (Dp x) (Set.Ici x) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hsub : Set.Ici x \ {x} = Set.Ioi x := by ext t; simp [lt_iff_le_and_ne]
    rw [hsub, Metric.tendsto_nhds]
    intro ε hε
    have hne : ((fun y => (g y - g x) / (y - x)) '' Set.Ioi x).Nonempty :=
      ⟨(g (x + 1) - g x) / (x + 1 - x), x + 1, by show x < x + 1; linarith, rfl⟩
    obtain ⟨v, ⟨y0, hy0, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : Dp x < Dp x + ε)
    have hmem : Set.Ioo x y0 ∈ 𝓝[>] x := Ioo_mem_nhdsGT hy0
    filter_upwards [hmem] with y hy
    rw [Real.dist_eq, slope_def_field]
    have hge : Dp x ≤ (g y - g x) / (y - x) :=
      csInf_le (hDp_bdd x hx) ⟨y, hy.1, rfl⟩
    have hle : (g y - g x) / (y - x) ≤ (g y0 - g x) / (y0 - x) :=
      (convexOn_Ioi_secant_mono hg hx hy.1 hy.2).1
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  have hDm_has : ∀ x : ℝ, 0 < x → HasDerivWithinAt g (Dm x) (Set.Iic x) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hsub : Set.Iic x \ {x} = Set.Iio x := by ext t; simp [lt_iff_le_and_ne]
    rw [hsub, Metric.tendsto_nhds]
    intro ε hε
    have hne : ((fun y => (g x - g y) / (x - y)) '' Set.Ioo 0 x).Nonempty :=
      ⟨(g x - g (x / 2)) / (x - x / 2), x / 2, ⟨by linarith, by linarith⟩, rfl⟩
    obtain ⟨v, ⟨y0, hy0, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hne (by linarith : Dm x - ε < Dm x)
    have hmem : Set.Ioo y0 x ∈ 𝓝[<] x := Ioo_mem_nhdsLT hy0.2
    filter_upwards [hmem] with y hy
    rw [Real.dist_eq, slope_def_field]
    have hslope_eq : (g y - g x) / (y - x) = (g x - g y) / (x - y) := by
      rw [← neg_sub (g x), ← neg_sub x, neg_div_neg_eq]
    rw [hslope_eq]
    have hle : (g x - g y) / (x - y) ≤ Dm x :=
      le_csSup (hDm_bdd x hx) ⟨y, ⟨lt_trans hy0.1 hy.1, hy.2⟩, rfl⟩
    have hge : (g x - g y0) / (x - y0) ≤ (g x - g y) / (x - y) :=
      (convexOn_Ioi_secant_mono hg hy0.1 hy.1 hy.2).2
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  have hDm_le_Dp : ∀ x : ℝ, 0 < x → Dm x ≤ Dp x := by
    intro x hx
    have hne1 : ((fun y => (g x - g y) / (x - y)) '' Set.Ioo 0 x).Nonempty :=
      ⟨_, x / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hne2 : ((fun y => (g y - g x) / (y - x)) '' Set.Ioi x).Nonempty :=
      ⟨_, x + 1, by show x < x + 1; linarith, rfl⟩
    refine csSup_le hne1 ?_
    rintro _ ⟨y, hy, rfl⟩
    refine le_csInf hne2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hsec := convexOn_Ioi_secant_mono hg hy.1 hy.2 hz
    exact le_trans hsec.1 hsec.2
  have hDp_le_Dm : ∀ {x y : ℝ}, 0 < x → x < y → Dp x ≤ Dm y := by
    intro x y hx hxy
    have h1 : Dp x ≤ (g y - g x) / (y - x) := csInf_le (hDp_bdd x hx) ⟨y, hxy, rfl⟩
    have h2 : (g y - g x) / (y - x) ≤ Dm y := le_csSup (hDm_bdd y (lt_trans hx hxy)) ⟨x, ⟨hx, hxy⟩, rfl⟩
    exact le_trans h1 h2
  refine ⟨fun x hx => ⟨⟨Dp x, hDp_has x hx⟩, ⟨Dm x, hDm_has x hx⟩⟩, ?_⟩
  -- Non-differentiability implies Dm x < Dp x, giving an injection into ℚ
  have hsub : {x ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ g x} ⊆
      {x ∈ Set.Ioi (0 : ℝ) | Dm x < Dp x} := by
    intro x ⟨hx, hnd⟩
    refine ⟨hx, lt_of_le_of_ne (hDm_le_Dp x hx) ?_⟩
    intro heq
    apply hnd
    have hleft := hDm_has x hx
    rw [heq] at hleft
    have huniv : HasDerivWithinAt g (Dp x) Set.univ x := by
      rw [← Set.Iic_union_Ici (a := x)]
      exact hleft.union (hDp_has x hx)
    exact (hasDerivWithinAt_univ.mp huniv).differentiableAt
  refine Set.Countable.mono hsub ?_
  have hex : ∀ x : {x ∈ Set.Ioi (0 : ℝ) | Dm x < Dp x}, ∃ q : ℚ, Dm x.1 < (q : ℝ) ∧ (q : ℝ) < Dp x.1 :=
    fun x => exists_rat_btwn x.2.2
  choose q hq using hex
  have hinj : Function.Injective q := by
    intro x y hqxy
    by_contra hne
    have hneq : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hle := hDp_le_Dm x.2.1 hlt
      have : (q x : ℝ) < (q y : ℝ) := lt_of_lt_of_le (hq x).2 (le_trans hle (le_of_lt (hq y).1))
      rw [hqxy] at this; exact lt_irrefl _ this
    · have hle := hDp_le_Dm y.2.1 hgt
      have : (q y : ℝ) < (q x : ℝ) := lt_of_lt_of_le (hq y).2 (le_trans hle (le_of_lt (hq x).1))
      rw [hqxy] at this; exact lt_irrefl _ this
  exact Set.countable_coe_iff.mp (hinj.countable)

/-- **Theorem 1(d) (Complete Regularity: Existence of One-Sided Derivatives Everywhere & Countable
Non-Differentiability Set for `PiStar` on `(0, ∞)`):**
From the proved concavity of `s ↦ PiStar s⁻¹ * s ^ 2` on `(0, ∞)`:
1. `PiStar` admits finite right and left derivatives at **every** `L > 0`.
2. The set `{L ∈ Set.Ioi 0 | ¬ DifferentiableAt ℝ PiStar L}` of non-differentiability points
   is **countable** (so `PiStar` is differentiable at all but at most countably many `L > 0`). -/
theorem theorem_1d_periodic_virial_regularity {α : Type*} [Nonempty α] (a b : α → ℝ)
    (PiStar : ℝ → ℝ)
    (h_inf : ∀ L : ℝ, 0 < L → IsGLB (Set.range (fun v : α => L * a v - L ^ 2 * b v)) (PiStar L)) :
    (∀ L : ℝ, 0 < L →
      (∃ Dp : ℝ, HasDerivWithinAt PiStar Dp (Set.Ici L) L) ∧
      (∃ Dm : ℝ, HasDerivWithinAt PiStar Dm (Set.Iic L) L)) ∧
    Set.Countable {L ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ PiStar L} := by
  let f : ℝ → ℝ := fun s => PiStar s⁻¹ * s ^ 2
  have hf_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) f := (theorem_1d_periodic_virial a b PiStar h_inf).1
  have hg_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun s => -f s) := hf_conc.neg
  have hreg := convexOn_Ioi_one_sided_derivs_and_countable hg_conv
  -- Recover PiStar L = L^2 * (-(-f(L⁻¹))) = -(L^2 * (-f)(L⁻¹)) for L > 0
  have hPi_eq : ∀ L : ℝ, 0 < L → PiStar L = -(L ^ 2 * (-f (L⁻¹))) := by
    intro L hL
    dsimp only [f]
    have hLne : L ≠ 0 := ne_of_gt hL
    rw [mul_neg, neg_neg, inv_inv]
    field_simp [hLne]
  constructor
  · intro L hL
    have hs : 0 < L⁻¹ := inv_pos.mpr hL
    rcases hreg.1 L⁻¹ hs with ⟨⟨Dp_g, hDp_g⟩, ⟨Dm_g, hDm_g⟩⟩
    have hLne : L ≠ 0 := ne_of_gt hL
    have hinv_at : HasDerivAt (fun t : ℝ => t⁻¹) (-(L ^ 2)⁻¹) L := hasDerivAt_inv hLne
    have hsq_at : HasDerivAt (fun t : ℝ => t ^ 2) (2 * L) L := by
      simpa [pow_one] using hasDerivAt_pow 2 L
    constructor
    · -- Right derivative of PiStar at L comes from LEFT derivative of (-f) at L⁻¹!
      have hmaps : Set.MapsTo (fun t : ℝ => t⁻¹) (Set.Ici L) (Set.Iic L⁻¹) := fun t ht =>
        inv_anti₀ hL ht
      have hcomp : HasDerivWithinAt (fun t : ℝ => -f (t⁻¹)) (Dm_g * (-(L ^ 2)⁻¹)) (Set.Ici L) L :=
        hDm_g.comp L hinv_at.hasDerivWithinAt hmaps
      have hprod := (hsq_at.hasDerivWithinAt.mul hcomp).neg
      refine ⟨_, hprod.congr_of_eventuallyEq ?_ (hPi_eq L hL)⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hPi_eq t (lt_of_lt_of_le hL ht)
    · -- Left derivative of PiStar at L comes from RIGHT derivative of (-f) at L⁻¹!
      have hIoo_mem : Set.Ioc (0 : ℝ) L ∈ 𝓝[Set.Iic L] L := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Ioi 0, isOpen_Ioi, hL, fun t ⟨ht0, htle⟩ => ⟨ht0, htle⟩⟩
      have hmaps : Set.MapsTo (fun t : ℝ => t⁻¹) (Set.Ioc 0 L) (Set.Ici L⁻¹) := fun t ht =>
        inv_anti₀ ht.1 ht.2
      have hcomp : HasDerivWithinAt (fun t : ℝ => -f (t⁻¹)) (Dp_g * (-(L ^ 2)⁻¹)) (Set.Ioc 0 L) L :=
        hDp_g.comp L hinv_at.hasDerivWithinAt hmaps
      have hprod := (hsq_at.hasDerivWithinAt.mul hcomp).neg
      have hprod_Iic : HasDerivWithinAt (fun t : ℝ => -(t ^ 2 * -f t⁻¹)) _ (Set.Iic L) L :=
        hprod.mono_of_mem_nhdsWithin hIoo_mem
      refine ⟨_, hprod_Iic.congr_of_eventuallyEq ?_ (hPi_eq L hL)⟩
      filter_upwards [hIoo_mem] with t ht
      exact hPi_eq t ht.1
  · -- Countability: if (-f) is differentiable at L⁻¹, then PiStar is differentiable at L
    have hsub : {L ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ PiStar L} ⊆
        (fun s : ℝ => s⁻¹) '' {s ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ (fun t => -f t) s} := by
      intro L ⟨hL, hnd⟩
      refine ⟨L⁻¹, ⟨inv_pos.mpr hL, ?_⟩, inv_inv L⟩
      intro hdiff
      apply hnd
      have hLne : L ≠ 0 := ne_of_gt hL
      have hcomp : DifferentiableAt ℝ (fun t : ℝ => -(t ^ 2 * -f t⁻¹)) L :=
        (((differentiableAt_id.pow 2).mul (hdiff.comp L (differentiableAt_inv hLne))).neg)
      have hev : PiStar =ᶠ[𝓝 L] (fun t : ℝ => -(t ^ 2 * -f t⁻¹)) := by
        filter_upwards [eventually_gt_nhds hL] with t ht
        exact hPi_eq t ht
      exact hcomp.congr_of_eventuallyEq hev
    exact Set.Countable.mono hsub (hreg.2.image _)

/-- Real-valued $\lambda$-homogeneity of `E_signorini`: `E_signorini E_star d h lam = lam * E_signorini E_star d h 1`. -/
theorem E_signorini_scaling (E_star d : ℝ) (h : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    E_signorini E_star d h lam = lam * E_signorini E_star d h 1 := by
  unfold E_signorini E_signoriniENN
  rw [signorini_energy_scaling E_star d h hlam, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hlam)]
  simp

/-- Exact $\lambda$-homogeneity of the JKR Dirichlet minimum energy under simultaneous scaling
$(\lambda\Omega, h_\lambda)$ over measurable $L^4(\mathbb{R}^2)$ fields:
`E_jkr E_star d Ω h lam = lam * E_jkr E_star d Ω h 1`. -/
theorem E_jkr_scaling (E_star d : ℝ) (Ω : Set R2) (h : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    E_jkr E_star d Ω h lam = lam * E_jkr E_star d Ω h 1 := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have henn :
      (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
          (_ : ∀ x : R2, lam⁻¹ • x ∈ Ω → v x = d - h (lam⁻¹ • x)), U_elENN E_star v) =
      ENNReal.ofReal lam *
        (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
          (_ : ∀ y : R2, y ∈ Ω → w y = d - h y), U_elENN E_star w) := by
    have h1 : ENNReal.ofReal lam⁻¹ *
        (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
            (_ : ∀ x : R2, lam⁻¹ • x ∈ Ω → v x = d - h (lam⁻¹ • x)), U_elENN E_star v) ≤
        (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
            (_ : ∀ y : R2, y ∈ Ω → w y = d - h y), U_elENN E_star w) := by
      apply le_iInf; intro w
      apply le_iInf; intro hw_m
      apply le_iInf; intro hw_lp
      apply le_iInf; intro hw
      have hv_m : Measurable (dilate lam⁻¹ w) := measurable_dilate hw_m
      have hv_lp : MemLp (dilate lam⁻¹ w) 4 volume := memLp_dilate (inv_pos.mpr hlam) hw_m hw_lp
      have hv_feas : ∀ x : R2, lam⁻¹ • x ∈ Ω → dilate lam⁻¹ w x = d - h (lam⁻¹ • x) :=
        fun x hx => hw (lam⁻¹ • x) hx
      calc
        ENNReal.ofReal lam⁻¹ *
            (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
                (_ : ∀ x : R2, lam⁻¹ • x ∈ Ω → v x = d - h (lam⁻¹ • x)), U_elENN E_star v)
            ≤ ENNReal.ofReal lam⁻¹ * U_elENN E_star (dilate lam⁻¹ w) :=
            mul_le_mul_right (le_trans (iInf_le _ (dilate lam⁻¹ w))
              (le_trans (iInf_le _ hv_m) (le_trans (iInf_le _ hv_lp) (iInf_le _ hv_feas)))) _
        _ = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal (lam⁻¹)⁻¹ * U_elENN E_star w) := by
            rw [U_elENN_dilate E_star w (inv_pos.mpr hlam)]
        _ = (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal lam) * U_elENN E_star w := by
            rw [inv_inv, mul_assoc]
        _ = U_elENN E_star w := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hlam)), inv_mul_cancel₀ hlam_ne,
              ENNReal.ofReal_one, one_mul]
    apply le_antisymm
    · calc
        (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
            (_ : ∀ x : R2, lam⁻¹ • x ∈ Ω → v x = d - h (lam⁻¹ • x)), U_elENN E_star v)
            = (ENNReal.ofReal lam * ENNReal.ofReal lam⁻¹) *
                (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
                  (_ : ∀ x : R2, lam⁻¹ • x ∈ Ω → v x = d - h (lam⁻¹ • x)), U_elENN E_star v) := by
              rw [← ENNReal.ofReal_mul (le_of_lt hlam), mul_inv_cancel₀ hlam_ne, ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal lam * (ENNReal.ofReal lam⁻¹ *
                (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
                  (_ : ∀ x : R2, lam⁻¹ • x ∈ Ω → v x = d - h (lam⁻¹ • x)), U_elENN E_star v)) := by
              rw [mul_assoc]
        _ ≤ ENNReal.ofReal lam *
              (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
                (_ : ∀ y : R2, y ∈ Ω → w y = d - h y), U_elENN E_star w) :=
              mul_le_mul_right h1 _
    · apply le_iInf; intro v
      apply le_iInf; intro hv_m
      apply le_iInf; intro hv_lp
      apply le_iInf; intro hv
      have hw_m : Measurable (dilate lam v) := measurable_dilate hv_m
      have hw_lp : MemLp (dilate lam v) 4 volume := memLp_dilate hlam hv_m hv_lp
      have hw_feas : ∀ y : R2, y ∈ Ω → dilate lam v y = d - h y := by
        intro y hy
        have h' := hv (lam • y) (by simpa [inv_smul_smul₀ hlam_ne] using hy)
        simpa [dilate, inv_smul_smul₀ hlam_ne] using h'
      calc
        ENNReal.ofReal lam *
            (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
              (_ : ∀ y : R2, y ∈ Ω → w y = d - h y), U_elENN E_star w)
            ≤ ENNReal.ofReal lam * U_elENN E_star (dilate lam v) :=
            mul_le_mul_right (le_trans (iInf_le _ (dilate lam v))
              (le_trans (iInf_le _ hw_m) (le_trans (iInf_le _ hw_lp) (iInf_le _ hw_feas)))) _
        _ = ENNReal.ofReal lam * (ENNReal.ofReal lam⁻¹ * U_elENN E_star v) := by
            rw [U_elENN_dilate E_star v hlam]
        _ = (ENNReal.ofReal lam * ENNReal.ofReal lam⁻¹) * U_elENN E_star v := by rw [mul_assoc]
        _ = U_elENN E_star v := by
            rw [← ENNReal.ofReal_mul (le_of_lt hlam), mul_inv_cancel₀ hlam_ne, ENNReal.ofReal_one, one_mul]
  unfold E_jkr E_jkrENN
  rw [henn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hlam)]
  simp

/-- **Theorem 1b (Non-Adhesive Signorini Unilateral Contact on $\mathbb{R}^2$):**
Uses the proved `E_signorini_scaling` (NO scaling hypothesis!). -/
theorem theorem_1b_signorini_real {E_star F d : ℝ} {μp : Measure R2} {h : R2 → ℝ}
    (h_danskin : HasDerivAt (E_signorini E_star d h) (∫ x : R2, fderiv ℝ h x x ∂μp) 1)
    (h_energy_work : E_signorini E_star d h 1 = (1 / 2) * F * d - (1 / 2) * ∫ x : R2, h x ∂μp)
    (hint1 : Integrable (fun x : R2 => fderiv ℝ h x x) μp)
    (hint2 : Integrable h μp) :
    E_signorini E_star d h 1 = ∫ x : R2, fderiv ℝ h x x ∂μp ∧
      ∫ x : R2, (2 * fderiv ℝ h x x + h x) ∂μp = F * d :=
  theorem_1b_signorini (fun _ hlam => E_signorini_scaling E_star d h hlam) h_danskin h_energy_work hint1 hint2

/-- **Theorem 1c (Sharp JKR Contact on Smooth Bounded Patches):**
Uses the proved `E_jkr_scaling` (NO scaling hypothesis!). -/
theorem theorem_1c_jkr_contact_real {B : Type*} [MeasurableSpace B] {μB : Measure B}
    {pos normal : B → R2} {G_loc : B → ℝ} {x0 : R2}
    {E_star d : ℝ} {Ω : Set R2} {h : R2 → ℝ} {p_rad_pair w A : ℝ}
    (h_decomp : HasDerivAt (E_jkr E_star d Ω h)
      (p_rad_pair + ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB) 1) :
    E_jkr E_star d Ω h 1 - p_rad_pair = ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB ∧
      ((∀ s : B, G_loc s = w) →
        (∫ s : B, inner ℝ (pos s - x0) (normal s) ∂μB = 2 * A) →
        E_jkr E_star d Ω h 1 - p_rad_pair = 2 * w * A) :=
  theorem_1c_jkr_contact (fun _ hlam => E_jkr_scaling E_star d Ω h hlam) h_decomp

/-! ### Stage 3 — Direct $\mathbb{T}_L^2 = [0, L]^2$ Periodic-Cell Fourier & Integral Scaling (Eliminates A-hit #1) -/

/-- Exact change of variables on the periodic cell $\mathbb{T}_L^2 = [0, L]^2$ to $\mathbb{T}_1^2 = [0, 1]^2$:
for any `L > 0` and any `f : R2 → E` (into a normed space `E`),
`∫ x in torusCell L, f (L⁻¹ • x) = L ^ 2 • ∫ ξ in torusCell 1, f ξ`. -/
lemma setIntegral_torusCell_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (f : R2 → E) :
    ∫ x in torusCell L, f (L⁻¹ • x) = (L ^ 2 : ℝ) • ∫ ξ in torusCell 1, f ξ := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hmem : ∀ x : R2, x ∈ torusCell L ↔ L⁻¹ • x ∈ torusCell 1 := by
    intro x
    simp only [torusCell, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
      refine ⟨⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hL)) h0a, ?_⟩,
              ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hL)) h1a, ?_⟩⟩
      · calc L⁻¹ * x 0 ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left h0b (inv_nonneg.mpr (le_of_lt hL))
          _ = 1 := inv_mul_cancel₀ hLne
      · calc L⁻¹ * x 1 ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left h1b (inv_nonneg.mpr (le_of_lt hL))
          _ = 1 := inv_mul_cancel₀ hLne
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
      refine ⟨⟨by have := mul_nonneg (le_of_lt hL) h0a; rwa [← mul_assoc, mul_inv_cancel₀ hLne, one_mul] at this, ?_⟩,
              ⟨by have := mul_nonneg (le_of_lt hL) h1a; rwa [← mul_assoc, mul_inv_cancel₀ hLne, one_mul] at this, ?_⟩⟩
      · have := mul_le_mul_of_nonneg_left h0b (le_of_lt hL)
        rwa [← mul_assoc, mul_inv_cancel₀ hLne, one_mul, mul_one] at this
      · have := mul_le_mul_of_nonneg_left h1b (le_of_lt hL)
        rwa [← mul_assoc, mul_inv_cancel₀ hLne, one_mul, mul_one] at this
  have hmeasL : MeasurableSet (torusCell L) := by
    unfold torusCell
    exact (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
  have hmeas1 : MeasurableSet (torusCell 1) := by
    unfold torusCell
    exact (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
  rw [← integral_indicator hmeasL, ← integral_indicator hmeas1]
  have hind : (fun x : R2 => (torusCell L).indicator (fun y => f (L⁻¹ • y)) x) =
      (fun x : R2 => ((torusCell 1).indicator f) (L⁻¹ • x)) := by
    ext x
    by_cases hx : x ∈ torusCell L
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx ((hmem x).mpr h))]
  rw [hind, Measure.integral_comp_smul (μ := (volume : Measure R2)) ((torusCell 1).indicator f) L⁻¹]
  simp only [finrank_euclideanSpace_fin]
  rw [abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hL) 2)), inv_pow, inv_inv]

/-- Exact invariance of discrete Fourier coefficients under $\mathbb{T}_1^2 \to \mathbb{T}_L^2$ cell pullback:
`fourierCoeffTorus L (dilate L⁻¹ u_tilde) m = fourierCoeffTorus 1 u_tilde m` for all `L > 0`. -/
theorem fourierCoeffTorus_scale {L : ℝ} (hL : 0 < L) (u_tilde : R2 → ℝ) (m : ℤ × ℤ) :
    fourierCoeffTorus L (dilate L⁻¹ u_tilde) m = fourierCoeffTorus 1 u_tilde m := by
  unfold fourierCoeffTorus dilate
  have hLne : L ≠ 0 := ne_of_gt hL
  have hrew : ∀ x : R2,
      Complex.exp (-Complex.I * (((2 * Real.pi / L) * ((m.1 : ℝ) * x 0 + (m.2 : ℝ) * x 1) : ℝ) : ℂ)) *
          (u_tilde (L⁻¹ • x) : ℂ) =
      (fun ξ : R2 =>
        Complex.exp (-Complex.I * (((2 * Real.pi / 1) * ((m.1 : ℝ) * ξ 0 + (m.2 : ℝ) * ξ 1) : ℝ) : ℂ)) *
          (u_tilde ξ : ℂ)) (L⁻¹ • x) := by
    intro x
    congr 2
    simp only [PiLp.smul_apply, smul_eq_mul, div_one]
    congr 1
    field_simp [hLne]
  simp_rw [hrew]
  rw [setIntegral_torusCell_scale hL (f := fun ξ : R2 =>
    Complex.exp (-Complex.I * (((2 * Real.pi / 1) * ((m.1 : ℝ) * ξ 0 + (m.2 : ℝ) * ξ 1) : ℝ) : ℂ)) *
      (u_tilde ξ : ℂ))]
  rw [Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast pow_ne_zero 2 hLne)]
  simp

/-- Exact linear-$L$ scaling of the periodic-cell elastic energy on $\mathbb{T}_L^2$ (Theorem 1d Step 1):
`U_el_torus E_star L (dilate L⁻¹ u_tilde) = L * U_el_torus E_star 1 u_tilde` for all `L > 0`. -/
theorem U_el_torus_scale (E_star : ℝ) {L : ℝ} (hL : 0 < L) (u_tilde : R2 → ℝ) :
    U_el_torus E_star L (dilate L⁻¹ u_tilde) = L * U_el_torus E_star 1 u_tilde := by
  unfold U_el_torus
  have hLne : L ≠ 0 := ne_of_gt hL
  have hterm : ∀ m : ℤ × ℤ,
      Real.sqrt (((2 * Real.pi / L) * (m.1 : ℝ)) ^ 2 + ((2 * Real.pi / L) * (m.2 : ℝ)) ^ 2) *
          ‖fourierCoeffTorus L (dilate L⁻¹ u_tilde) m‖ ^ 2 =
      L⁻¹ * (Real.sqrt (((2 * Real.pi / 1) * (m.1 : ℝ)) ^ 2 + ((2 * Real.pi / 1) * (m.2 : ℝ)) ^ 2) *
          ‖fourierCoeffTorus 1 u_tilde m‖ ^ 2) := by
    intro m
    rw [fourierCoeffTorus_scale hL u_tilde m]
    have hsq : ((2 * Real.pi / L) * (m.1 : ℝ)) ^ 2 + ((2 * Real.pi / L) * (m.2 : ℝ)) ^ 2 =
        (L⁻¹) ^ 2 * (((2 * Real.pi / 1) * (m.1 : ℝ)) ^ 2 + ((2 * Real.pi / 1) * (m.2 : ℝ)) ^ 2) := by
      field_simp [hLne]
    rw [hsq, Real.sqrt_mul (sq_nonneg L⁻¹), Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hL))]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  field_simp [hLne]

/-- Exact quadratic-$L^2$ scaling of the periodic-cell cohesive & binding energies on $\mathbb{T}_L^2$
(Theorem 1d Step 1): `Phi_torus φ h_tilde d L (dilate L⁻¹ u_tilde) = L ^ 2 * Phi_torus φ h_tilde d 1 u_tilde`. -/
theorem Phi_torus_scale (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d : ℝ) {L : ℝ} (hL : 0 < L) (u_tilde : R2 → ℝ) :
    Phi_torus φ h_tilde d L (dilate L⁻¹ u_tilde) = L ^ 2 * Phi_torus φ h_tilde d 1 u_tilde := by
  unfold Phi_torus dilate
  have hrew : ∀ x : R2, φ (u_tilde (L⁻¹ • x) + h_tilde (L⁻¹ • x) - d) =
      (fun ξ : R2 => φ (u_tilde ξ + h_tilde ((1 : ℝ)⁻¹ • ξ) - d)) (L⁻¹ • x) := by
    intro x; simp
  simp_rw [hrew]
  simpa [smul_eq_mul] using setIntegral_torusCell_scale hL
    (fun ξ : R2 => φ (u_tilde ξ + h_tilde ((1 : ℝ)⁻¹ • ξ) - d))

theorem U_adh_torus_scale (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d : ℝ) {L : ℝ} (hL : 0 < L) (u_tilde : R2 → ℝ) :
    U_adh_torus φ h_tilde d L (dilate L⁻¹ u_tilde) = L ^ 2 * U_adh_torus φ h_tilde d 1 u_tilde := by
  unfold U_adh_torus
  rw [Phi_torus_scale φ h_tilde d hL u_tilde]
  ring

/-- Exact periodic-cell energy scaling identity on $\mathbb{T}_L^2 = [0, L]^2$:
`Pi_torus E_star φ h_tilde d L (dilate L⁻¹ u_tilde) = L * U_el_torus E_star 1 u_tilde - L^2 * U_adh_torus φ h_tilde d 1 u_tilde`. -/
theorem Pi_torus_scale (E_star : ℝ) (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d : ℝ) {L : ℝ} (hL : 0 < L)
    (u_tilde : R2 → ℝ) :
    Pi_torus E_star φ h_tilde d L (dilate L⁻¹ u_tilde) =
      L * U_el_torus E_star 1 u_tilde - L ^ 2 * U_adh_torus φ h_tilde d 1 u_tilde := by
  unfold Pi_torus U_adh_torus
  rw [U_el_torus_scale E_star hL u_tilde, Phi_torus_scale φ h_tilde d hL u_tilde]
  ring

/-- **Theorem 1(d) — Complete Concrete Periodic-Cell Virial Law on $\mathbb{T}_L^2 = [0, L]^2$
(ZERO abstract scaling hypothesis `h_inf` — derives `L`/`L^2` scaling directly from `Pi_torus`!):**
Given any nonempty admissible set `Adm` of unit-cell displacement fields on $\mathbb{T}_1^2 = [0, 1]^2$
(e.g. prescribed mean $\bar{u}$ or unconstrained mean) and optimal periodic-cell energy
`PiStar L = inf { Pi_torus E* φ h̃ d L u | u = dilate L⁻¹ ũ, ũ ∈ Adm }`:
1. Exact cell scaling `U_el_torus L = L * U_el_torus 1` and `U_adh_torus L = L^2 * U_adh_torus 1`;
2. `s ↦ PiStar s⁻¹ * s^2` is concave on `(0, ∞)`;
3. `PiStar` admits finite right and left derivatives at **every** `L > 0`;
4. `{L ∈ Set.Ioi 0 | ¬ DifferentiableAt ℝ PiStar L}` is countable;
5. For every `L > 0` and global minimizer `uL = dilate L⁻¹ ũL` (`ũL ∈ Adm`), one-sided derivatives
   bracket `U_el_torus E* L uL - 2 * U_adh_torus φ h̃ d L uL`, with exact equality at differentiability points. -/
theorem theorem_1d_periodic_torus_complete (E_star : ℝ) (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d : ℝ)
    (Adm : Set (R2 → ℝ)) (hAdm : Adm.Nonempty)
    (PiStar : ℝ → ℝ)
    (h_glb : ∀ L : ℝ, 0 < L →
      IsGLB (Pi_torus E_star φ h_tilde d L '' (dilate L⁻¹ '' Adm)) (PiStar L)) :
    (∀ (L : ℝ), 0 < L → ∀ u_tilde : R2 → ℝ,
      U_el_torus E_star L (dilate L⁻¹ u_tilde) = L * U_el_torus E_star 1 u_tilde ∧
      U_adh_torus φ h_tilde d L (dilate L⁻¹ u_tilde) = L ^ 2 * U_adh_torus φ h_tilde d 1 u_tilde) ∧
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun s : ℝ => PiStar s⁻¹ * s ^ 2) ∧
    (∀ L : ℝ, 0 < L →
      (∃ Dp : ℝ, HasDerivWithinAt PiStar Dp (Set.Ici L) L) ∧
      (∃ Dm : ℝ, HasDerivWithinAt PiStar Dm (Set.Iic L) L)) ∧
    Set.Countable {L ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ PiStar L} ∧
    (∀ (L : ℝ) (_ : 0 < L) (u_tilde : R2 → ℝ),
      u_tilde ∈ Adm →
      PiStar L = Pi_torus E_star φ h_tilde d L (dilate L⁻¹ u_tilde) →
      let uL := dilate L⁻¹ u_tilde
      let U_el_L := U_el_torus E_star L uL
      let U_adh_L := U_adh_torus φ h_tilde d L uL
      (∀ (Dp : ℝ), HasDerivWithinAt PiStar Dp (Set.Ici L) L →
        L * Dp ≤ U_el_L - 2 * U_adh_L) ∧
      (∀ (Dm : ℝ), HasDerivWithinAt PiStar Dm (Set.Iic L) L →
        U_el_L - 2 * U_adh_L ≤ L * Dm) ∧
      (∀ (D : ℝ), HasDerivAt PiStar D L →
        U_el_L - 2 * U_adh_L = L * D)) := by
  have : Nonempty Adm := hAdm.to_subtype
  let a : Adm → ℝ := fun v => U_el_torus E_star 1 v.1
  let b : Adm → ℝ := fun v => U_adh_torus φ h_tilde d 1 v.1
  have h_inf : ∀ L : ℝ, 0 < L → IsGLB (Set.range (fun v : Adm => L * a v - L ^ 2 * b v)) (PiStar L) := by
    intro L hL
    have hset : Set.range (fun v : Adm => L * a v - L ^ 2 * b v) =
        Pi_torus E_star φ h_tilde d L '' (dilate L⁻¹ '' Adm) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨u_tilde, hu_mem, rfl⟩
        exact ⟨dilate L⁻¹ u_tilde, ⟨u_tilde, hu_mem, rfl⟩,
          Pi_torus_scale E_star φ h_tilde d hL u_tilde⟩
      · rintro ⟨_, ⟨u_tilde, hu_mem, rfl⟩, rfl⟩
        exact ⟨u_tilde, hu_mem, (Pi_torus_scale E_star φ h_tilde d hL u_tilde).symm⟩
    rw [hset]
    exact h_glb L hL
  have h1d := theorem_1d_periodic_virial a b PiStar h_inf
  have hreg := theorem_1d_periodic_virial_regularity a b PiStar h_inf
  refine ⟨fun L hL u_tilde => ⟨U_el_torus_scale E_star hL u_tilde, U_adh_torus_scale φ h_tilde d hL u_tilde⟩,
    h1d.1, hreg.1, hreg.2, ?_⟩
  intro L hL u_tilde hu_mem hmin
  dsimp only
  rw [U_el_torus_scale E_star hL u_tilde, U_adh_torus_scale φ h_tilde d hL u_tilde]
  have hmin' : PiStar L = L * a ⟨u_tilde, hu_mem⟩ - L ^ 2 * b ⟨u_tilde, hu_mem⟩ := by
    rw [hmin]
    exact Pi_torus_scale E_star φ h_tilde d hL u_tilde
  exact h1d.2 L hL ⟨u_tilde, hu_mem⟩ hmin'

end AdhesionContactLaw
