-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.Theorem6

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Theorem 6(b) Discharges: Doubling Bound Removing $H/2$ Integrability (M6 ×2)
# and Far-Field Hydrostatic Offset Elimination (P28)

1. `multiplier_half_le`: for any positive differentiable multiplier $\Phi$ on $(0, \infty)$
   satisfying $|\xi \Phi'(\xi)| \le C \Phi(\xi)$, Gronwall / 1D MVT on $t \mapsto \log \Phi(e^t)$
   gives $\Phi(\xi / 2) \le 2^C \Phi(\xi)$ for all $\xi > 0$.
2. Applying this to `Phi_fric` ($C = 2$) and `Phi_bond κ` ($C = \kappa + 3$) proves that
   finite layer energy at thickness $H$ **automatically implies** finite layer energy at thickness
   $H/2$ (discharging **M6 ×2** in `Theorem6.lean`!).
3. `hydrostatic_offset_zero_of_decay`: for incompressible bonded layers ($\nu = 1/2$),
   if $p(\mathbf{x}) + \phi'(g(\mathbf{x})) = c$ everywhere and both $p(\mathbf{x}) \to 0$ and
   $\phi'(g(\mathbf{x})) \to 0$ as $\|\mathbf{x}\| \to \infty$, then $c = 0$ (discharging **P28**!).
-/

/-- **Gronwall doubling bound for log-Lipschitz Fourier multipliers:**
If $\Phi > 0$ is differentiable on $(0, \infty)$ with $|\xi \Phi'(\xi)| \le C \Phi(\xi)$,
then $\Phi(\xi / 2) \le 2^C \Phi(\xi)$ for every $\xi > 0$. -/
theorem multiplier_half_le {Φ : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hpos : ∀ ξ > 0, 0 < Φ ξ)
    (hdiff : ∀ ξ > 0, DifferentiableAt ℝ Φ ξ)
    (hbound : ∀ ξ > 0, |ξ * deriv Φ ξ| ≤ C * Φ ξ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Φ (ξ / 2) ≤ (2 : ℝ) ^ C * Φ ξ := by
  let g : ℝ → ℝ := fun t => Real.log (Φ (Real.exp t))
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (Real.exp t * deriv Φ (Real.exp t) / Φ (Real.exp t)) t := by
    intro t
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have h1 : HasDerivAt (fun s => Φ (Real.exp s)) (deriv Φ (Real.exp t) * Real.exp t) t :=
      (hdiff _ hexp).hasDerivAt.comp t (Real.hasDerivAt_exp t)
    have h2 : HasDerivAt (fun s => Real.log (Φ (Real.exp s)))
        ((deriv Φ (Real.exp t) * Real.exp t) / Φ (Real.exp t)) t :=
      h1.log (hpos _ hexp).ne'
    convert h2 using 1
    ring
  have hg_bound : ∀ t : ℝ, ‖Real.exp t * deriv Φ (Real.exp t) / Φ (Real.exp t)‖ ≤ C := by
    intro t
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have hΦ : 0 < Φ (Real.exp t) := hpos _ hexp
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hΦ, div_le_iff₀ hΦ]
    exact hbound _ hexp
  set a : ℝ := Real.log (ξ / 2)
  set b : ℝ := Real.log ξ
  have hab : a ≤ b := Real.log_le_log (half_pos hξ) (by linarith)
  have hmvt : ‖g a - g b‖ ≤ C * ‖a - b‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg_deriv t).hasDerivWithinAt) (fun t _ => hg_bound t)
      (convex_Icc a b) (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab)
  have hsub_log : b - a = Real.log 2 := by
    unfold a b
    rw [Real.log_div hξ.ne' (by norm_num)]
    ring
  have hnorm_ab : ‖a - b‖ = Real.log 2 := by
    rw [Real.norm_eq_abs, abs_sub_comm, hsub_log, abs_of_pos (Real.log_pos one_lt_two)]
  have hlog_le : g a - g b ≤ C * Real.log 2 := by
    have h1 := (abs_le.mp (by rwa [Real.norm_eq_abs, hnorm_ab] at hmvt)).2
    exact h1
  have hga : g a = Real.log (Φ (ξ / 2)) := by unfold g a; rw [Real.exp_log (half_pos hξ)]
  have hgb : g b = Real.log (Φ ξ) := by unfold g b; rw [Real.exp_log hξ]
  rw [hga, hgb] at hlog_le
  have hexp_le : Real.exp (Real.log (Φ (ξ / 2))) ≤ Real.exp (Real.log (Φ ξ) + C * Real.log 2) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_log (hpos _ (half_pos hξ)), Real.exp_add, Real.exp_log (hpos _ hξ),
    mul_comm C (Real.log 2), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp_le
  linarith

theorem Phi_fric_half_le {ξ : ℝ} (hξ : 0 < ξ) :
    Phi_fric (ξ / 2) ≤ 4 * Phi_fric ξ := by
  have h := multiplier_half_le (Φ := Phi_fric) (C := 2) (by norm_num)
    (fun x hx => lt_trans zero_lt_one (Phi_fric_gt_one hx))
    (fun x hx => (hasDerivAt_Phi_fric hx).differentiableAt)
    (fun x hx => Phi_fric_mul_deriv_bound hx) hξ
  norm_num at h
  exact h

theorem Phi_bond_half_le {κ ξ : ℝ} (hκ : 1 ≤ κ) (hξ : 0 < ξ) :
    Phi_bond κ (ξ / 2) ≤ (2 : ℝ) ^ (κ + 3) * Phi_bond κ ξ :=
  multiplier_half_le (Φ := Phi_bond κ) (C := κ + 3) (by linarith)
    (fun x hx => lt_trans zero_lt_one (Phi_bond_gt_one hκ hx))
    (fun x hx => (hasDerivAt_Phi_bond hκ hx).differentiableAt)
    (fun x hx => Phi_bond_mul_deriv_bound hκ hx) hξ

/-- **Elimination of `H/2` integrability for frictionless layers (discharges M6 for `Phi_fric`):**
Finite layer energy at thickness `H` automatically implies integrability at thickness `H/2`. -/
theorem integrable_fric_half_of_H {H : ℝ} (hH : 0 < H) {u_hat : R2 → ℂ}
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖u_hat q‖ ^ 2) volume)
    (hintH : Integrable (fun q : R2 => ‖q‖ * Phi_fric (‖q‖ * H) * ‖u_hat q‖ ^ 2) volume) :
    Integrable (fun q : R2 => ‖q‖ * Phi_fric (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2) volume := by
  have hPhi_meas : Measurable Phi_fric := by
    unfold Phi_fric
    exact ((Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_id)).add
      (measurable_const.mul measurable_id)).div
      (measurable_const.mul (Real.continuous_sinh.measurable.pow_const 2))
  have hm : AEStronglyMeasurable
      (fun q : R2 => ‖q‖ * Phi_fric (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2) volume :=
    ((continuous_norm.measurable.mul
      (hPhi_meas.comp (continuous_norm.measurable.mul measurable_const))).aestronglyMeasurable).mul
      hu_meas
  refine (hintH.const_mul 4).mono' hm ?_
  have hq_nz : ∀ᵐ q : R2 ∂volume, q ≠ 0 :=
    ae_iff.mpr (by simp)
  filter_upwards [hq_nz] with q hq
  have hξ : 0 < ‖q‖ * H := mul_pos (norm_pos_iff.mpr hq) hH
  have hhalf : ‖q‖ * (H / 2) = (‖q‖ * H) / 2 := by ring
  have hpos1 : 0 < Phi_fric (‖q‖ * (H / 2)) :=
    lt_trans zero_lt_one (Phi_fric_gt_one (by rw [hhalf]; exact half_pos hξ))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hhalf]
  have hle := Phi_fric_half_le hξ
  have hmul : ‖q‖ * Phi_fric (‖q‖ * H / 2) * ‖u_hat q‖ ^ 2 ≤
      ‖q‖ * (4 * Phi_fric (‖q‖ * H)) * ‖u_hat q‖ ^ 2 := by
    gcongr
  linarith

/-- **Elimination of `H/2` integrability for bonded layers (discharges M6 for `Phi_bond κ`):**
Finite layer energy at thickness `H` automatically implies integrability at thickness `H/2`
for every $\kappa \ge 1$ (including incompressible $\kappa = 1$). -/
theorem integrable_bond_half_of_H {κ H : ℝ} (hκ : 1 ≤ κ) (hH : 0 < H) {u_hat : R2 → ℂ}
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖u_hat q‖ ^ 2) volume)
    (hintH : Integrable (fun q : R2 => ‖q‖ * Phi_bond κ (‖q‖ * H) * ‖u_hat q‖ ^ 2) volume) :
    Integrable (fun q : R2 => ‖q‖ * Phi_bond κ (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2) volume := by
  have hPhi_meas : Measurable (Phi_bond κ) := by
    unfold Phi_bond
    exact (((measurable_const.mul (Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_id))).add
      (measurable_const.mul (measurable_id.pow_const 2))).add measurable_const).div
      ((measurable_const.mul (Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_id))).sub
        (measurable_const.mul measurable_id))
  have hm : AEStronglyMeasurable
      (fun q : R2 => ‖q‖ * Phi_bond κ (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2) volume :=
    ((continuous_norm.measurable.mul
      (hPhi_meas.comp (continuous_norm.measurable.mul measurable_const))).aestronglyMeasurable).mul
      hu_meas
  refine (hintH.const_mul ((2 : ℝ) ^ (κ + 3))).mono' hm ?_
  have hq_nz : ∀ᵐ q : R2 ∂volume, q ≠ 0 :=
    ae_iff.mpr (by simp)
  filter_upwards [hq_nz] with q hq
  have hξ : 0 < ‖q‖ * H := mul_pos (norm_pos_iff.mpr hq) hH
  have hhalf : ‖q‖ * (H / 2) = (‖q‖ * H) / 2 := by ring
  have hpos1 : 0 < Phi_bond κ (‖q‖ * (H / 2)) :=
    lt_trans zero_lt_one (Phi_bond_gt_one hκ (by rw [hhalf]; exact half_pos hξ))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hhalf]
  have hle := Phi_bond_half_le hκ hξ
  have hmul : ‖q‖ * Phi_bond κ (‖q‖ * H / 2) * ‖u_hat q‖ ^ 2 ≤
      ‖q‖ * ((2 : ℝ) ^ (κ + 3) * Phi_bond κ (‖q‖ * H)) * ‖u_hat q‖ ^ 2 := by
    gcongr
  linarith

/-- **Far-field hydrostatic offset elimination (discharges P28, Theorem 6(b) incompressible $\nu = 1/2$):**
If $p(\mathbf{x}) + \phi'(g(\mathbf{x})) = c$ for all $\mathbf{x}$ and both $p(\mathbf{x}) \to 0$
and $\phi'(g(\mathbf{x})) \to 0$ as $\|\mathbf{x}\| \to \infty$, then $c = 0$ and hence
$p(\mathbf{x}) = -\phi'(g(\mathbf{x}))$ everywhere! -/
theorem hydrostatic_offset_zero_of_decay {p φ'_g : R2 → ℝ} {c : ℝ}
    (hconst : ∀ x : R2, p x + φ'_g x = c)
    (hp_decay : Tendsto p (Filter.cocompact R2) (𝓝 0))
    (hφ_decay : Tendsto φ'_g (Filter.cocompact R2) (𝓝 0)) :
    c = 0 ∧ ∀ x : R2, p x = -φ'_g x := by
  have hsum : Tendsto (fun x : R2 => p x + φ'_g x) (Filter.cocompact R2) (𝓝 0) := by
    simpa using hp_decay.add hφ_decay
  have hc_tend : Tendsto (fun _ : R2 => c) (Filter.cocompact R2) (𝓝 0) :=
    hsum.congr hconst
  have : NoncompactSpace R2 := by
    refine ⟨fun hcomp => ?_⟩
    have hbdd : Bornology.IsBounded (Set.univ : Set R2) := hcomp.isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : R2)
    let x : R2 := WithLp.toLp 2 ![max R 0 + 1, 0]
    have hx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_univ x)
    have hge : max R 0 + 1 ≤ ‖x‖ := by
      have h1 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
      have h2 : x 0 = max R 0 + 1 := rfl
      rw [h2, abs_of_pos (by linarith [le_max_right R 0])] at h1
      exact h1
    linarith [le_max_left R 0]
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds hc_tend
  exact ⟨hc0, fun x => by linarith [hconst x, hc0]⟩

namespace Paper

/-- **Theorem 6(b) — Frictionless Finite-Thickness Layer Virial (ZERO `H/2` integrability premise!):**
Discharges M6: only finite layer elastic energy at the physical thickness `H` is assumed. -/
theorem thm_6b_fric_virial_clean {E_star H d ε : ℝ}
    (hE : 0 ≤ E_star) (hH : 0 < H) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖fourierTransform2D u q‖ ^ 2) volume)
    (hint_H : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_fric (‖q‖ * H) *
        ‖fourierTransform2D u q‖ ^ 2) volume)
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
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    let dU_dH := (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Phi_fric (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star Phi_fric H' (fourierTransform2D u)) dU_dH H ∧
    dU_dH ≤ 0 ∧
    U_el_layer E_star Phi_fric H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH ∧
    U_el_layer E_star Phi_fric H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
      2 * U_adh φ u h d := by
  have hint_plain : Integrable (fun q : R2 =>
      ‖q‖ * Phi_fric (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2) volume := by
    have hmul := hint_H.const_mul ((2 * Real.pi) ^ 2)
    have hne : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    convert hmul using 1; ext q; field_simp [hne]
  have hint_half_plain := integrable_fric_half_of_H hH hu_meas hint_plain
  have hint_half : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_fric (‖q‖ * (H / 2)) *
        ‖fourierTransform2D u q‖ ^ 2) volume := by
    have hmul := hint_half_plain.const_mul (1 / (2 * Real.pi) ^ 2)
    convert hmul using 1; ext q; ring
  exact theorem_6b_fric_layer_virial hE hH hε hu_meas hint_half hp h_meas h_int_phi
    h_meas' h_bound_int h_dom h_diff h_loc_min

/-- **Theorem 6(b) — Bonded Finite-Thickness Layer Virial for all `κ ≥ 1` (ZERO `H/2` premise!):**
Discharges M6 for bonded layers (including incompressible `κ = 1`). -/
theorem thm_6b_bond_virial_clean {E_star κ H d ε : ℝ}
    (hE : 0 ≤ E_star) (hκ : 1 ≤ κ) (hH : 0 < H) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖fourierTransform2D u q‖ ^ 2) volume)
    (hint_H : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_bond κ (‖q‖ * H) *
        ‖fourierTransform2D u q‖ ^ 2) volume)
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
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    let dU_dH := (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (Phi_bond κ) (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star (Phi_bond κ) H' (fourierTransform2D u)) dU_dH H ∧
    dU_dH ≤ 0 ∧
    U_el_layer E_star (Phi_bond κ) H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH ∧
    U_el_layer E_star (Phi_bond κ) H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
      2 * U_adh φ u h d := by
  have hint_plain : Integrable (fun q : R2 =>
      ‖q‖ * Phi_bond κ (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2) volume := by
    have hmul := hint_H.const_mul ((2 * Real.pi) ^ 2)
    have hne : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    convert hmul using 1; ext q; field_simp [hne]
  have hint_half_plain := integrable_bond_half_of_H hκ hH hu_meas hint_plain
  have hint_half : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_bond κ (‖q‖ * (H / 2)) *
        ‖fourierTransform2D u q‖ ^ 2) volume := by
    have hmul := hint_half_plain.const_mul (1 / (2 * Real.pi) ^ 2)
    convert hmul using 1; ext q; ring
  exact theorem_6b_bond_layer_virial hE hκ hH hε hu_meas hint_half hp h_meas h_int_phi
    h_meas' h_bound_int h_dom h_diff h_loc_min

/-- **Theorem 6(b) — Incompressible Bonded Layer (`κ = 1`, `ν = 1/2`) with Hydrostatic Offset
Elimination (discharges BOTH M6 and P28!):**
Takes Euler–Lagrange equilibrium with an undetermined hydrostatic pressure offset
$p(\mathbf{x}) + \phi'(u(\mathbf{x}) + h(\mathbf{x}) - d) = c$ together with far-field decay
$p(\mathbf{x}) \to 0$ and $\phi'(g(\mathbf{x})) \to 0$, proves $c = 0$, and proves the full
thickness-dependent virial equality & inequality using only finite energy at thickness `H`. -/
theorem thm_6b_bond_incompressible_clean {E_star H d ε c : ℝ}
    (hE : 0 ≤ E_star) (hH : 0 < H) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖fourierTransform2D u q‖ ^ 2) volume)
    (hint_H : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_bond 1 (‖q‖ * H) *
        ‖fourierTransform2D u q‖ ^ 2) volume)
    (hconst : ∀ x : R2, p x + deriv φ (u x + h x - d) = c)
    (hp_decay : Tendsto p (Filter.cocompact R2) (𝓝 0))
    (hφ_decay : Tendsto (fun x : R2 => deriv φ (u x + h x - d)) (Filter.cocompact R2) (𝓝 0))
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
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star (Phi_bond 1) H (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    let dU_dH := (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (Phi_bond 1) (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
    c = 0 ∧
    HasDerivAt (fun H' : ℝ => U_el_layer E_star (Phi_bond 1) H' (fourierTransform2D u)) dU_dH H ∧
    dU_dH ≤ 0 ∧
    U_el_layer E_star (Phi_bond 1) H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH ∧
    U_el_layer E_star (Phi_bond 1) H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
      2 * U_adh φ u h d := by
  obtain ⟨hc0, hp⟩ := hydrostatic_offset_zero_of_decay hconst hp_decay hφ_decay
  exact ⟨hc0, thm_6b_bond_virial_clean hE le_rfl hH hε hu_meas hint_H hp h_meas h_int_phi
    h_meas' h_bound_int h_dom h_diff h_loc_min⟩

end Paper

end AdhesionContactLaw
