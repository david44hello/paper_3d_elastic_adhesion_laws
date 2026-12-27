-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinFlat
public import AdhesionContactLaw.Proofs.BoundedCapacity
public import AdhesionContactLaw.Paper.OpenTrace
public import AdhesionContactLaw.Paper.Sphere

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Kelvin Inversion Exterior Bound for the Disk Capacitary Potential,
# Outer Half-Order Capacity Algebra, and Thomson Lower Bound for `K_varENN`

1. `disk_potential_kelvin_le`: By the exact Kelvin inversion identity for $x' = (a^2 / \|x\|^2) x$,
   the exact disk Riesz potential $v_D(x) = \frac{1}{\pi E^*} \int_{B(0,a)} \frac{\sigma_D(y)}{\|x - y\|}\,dy$
   satisfies $v_D(x) \le a / \|x\| < 1$ strictly for every $x$ with $\|x\| > a$.
2. `disk_potential_unique_and_kelvin`: Given `RieszHalfSpace`,
   any finite-energy field $w$ with $w \ge 1$ a.e. on $B(0, a)$ attaining $2 U_{\mathrm{el}}[w] = 2 E^* a$
   agrees a.e. with $v_D$, hence satisfies $w(x) \le a / \|x\| < 1$ a.e. outside $\overline{B(0, a)}$.
3. `QuasiGeOne`, `K_qcapENN`, `volume_eq_zero_of_outerHalfCap_eq_zero`,
   `outerHalfCap_union_le`, `outerHalfCap_iUnion_eq_zero`, `K_qcapENN_eq_K_varENN_of_isOpen`,
   and `K_qcapENN_biUnion_le`: quasi-everywhere capacity infrastructure built directly on
   `outerHalfCap` from `QuasiEnergy.lean`.
4. `thomson_lower_bound_K_varENN`: derives the Thomson variational stiffness lower bound
   $K_{\mathrm{var}}(\Omega) \ge \pi E^* / I(\mu)$ directly from `CoulombDualEstimate` for any
   diffuse probability measure $\mu \ll \mathrm{volume}|_\Omega$ of finite Coulomb energy.
-/

/-- Exact Kelvin inversion norm-squared identity on $\mathbb{R}^2$:
for $x \ne 0$ and $x' = (a^2 / \|x\|^2) x$,
$\|x' - y\|^2 = \frac{a^2}{\|x\|^2} \big(\|x - y\|^2 - \frac{(\|x\|^2 - a^2)(a^2 - \|y\|^2)}{a^2}\big)$. -/
theorem kelvin_norm_sq_identity {a : ℝ} (ha : 0 < a) {x y : R2} (hx : x ≠ 0) :
    ‖(a ^ 2 / ‖x‖ ^ 2) • x - y‖ ^ 2 =
      (a ^ 2 / ‖x‖ ^ 2) * (‖x - y‖ ^ 2 - (‖x‖ ^ 2 - a ^ 2) * (a ^ 2 - ‖y‖ ^ 2) / a ^ 2) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
    inner_smul_left]
  simp only [conj_trivial]
  field_simp [ha.ne', hx_pos.ne']
  ring

/-- For $\|x\| > a$, $\|y\| < a$, and $y \ne (a^2 / \|x\|^2) x$, Kelvin inversion gives
$\|x - y\|^{-1} \le (a / \|x\|) \|(a^2 / \|x\|^2) x - y\|^{-1}$. -/
theorem kelvin_inv_norm_le_of_ne {a : ℝ} (ha : 0 < a) {x y : R2}
    (hx : a < ‖x‖) (hy : ‖y‖ < a) (hne : (a ^ 2 / ‖x‖ ^ 2) • x ≠ y) :
    ‖x - y‖⁻¹ ≤ (a / ‖x‖) * ‖(a ^ 2 / ‖x‖ ^ 2) • x - y‖⁻¹ := by
  have hx_pos : 0 < ‖x‖ := lt_trans ha hx
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  set x' : R2 := (a ^ 2 / ‖x‖ ^ 2) • x
  have hsq := kelvin_norm_sq_identity ha hx_ne (y := y)
  have hextra : 0 < (‖x‖ ^ 2 - a ^ 2) * (a ^ 2 - ‖y‖ ^ 2) / a ^ 2 := by
    have h1 : 0 < ‖x‖ ^ 2 - a ^ 2 := by nlinarith
    have h2 : 0 < a ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    positivity
  have hle_sq : ‖x' - y‖ ^ 2 ≤ ((a / ‖x‖) * ‖x - y‖) ^ 2 := by
    have h1 : ‖x' - y‖ ^ 2 ≤ (a ^ 2 / ‖x‖ ^ 2) * ‖x - y‖ ^ 2 := by
      rw [hsq]
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ‖x' - y‖ ^ 2 ≤ (a ^ 2 / ‖x‖ ^ 2) * ‖x - y‖ ^ 2 := h1
      _ = ((a / ‖x‖) * ‖x - y‖) ^ 2 := by ring
  have hle : ‖x' - y‖ ≤ (a / ‖x‖) * ‖x - y‖ := by
    have := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
  have hx'y_pos : 0 < ‖x' - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [show (a / ‖x‖) * ‖x' - y‖⁻¹ = (‖x' - y‖ / (a / ‖x‖))⁻¹ by
    field_simp [ha.ne', hx_pos.ne', hx'y_pos.ne']]
  apply inv_anti₀ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Pointwise Kelvin bound on the exact Galin circular-disk Riesz potential:**
For every $x \in \mathbb{R}^2$ with $\|x\| > a$, the exact circular-disk potential
$v_D(x) = \frac{1}{\pi E^*} \int_{\mathbb{R}^2} \frac{\mathrm{load}_{a,a}(y)}{\|x - y\|}\,dy$
satisfies $v_D(x) \le a / \|x\| < 1$. -/
theorem disk_potential_kelvin_le {E a : ℝ} (hE : 0 < E) (ha : 0 < a) {x : R2} (hx : a < ‖x‖) :
    let l := E * a / (2 * ellipticK (1 - (1 : ℝ) ^ 2))
    (1 / (Real.pi * E)) * (∫ y : R2, Galin.load a (1 * a) l 0 0 y / ‖x - y‖) ≤ a / ‖x‖ := by
  intro l
  have hK : ellipticK (1 - (1 : ℝ) ^ 2) = Real.pi / 2 := by
    rw [one_pow, sub_self, ellipticK_zero]
  have hl : 0 < l := by unfold l; rw [hK]; positivity
  have hx_pos : 0 < ‖x‖ := lt_trans ha hx
  set x' : R2 := (a ^ 2 / ‖x‖ ^ 2) • x
  have hx'_norm : ‖x'‖ < a := by
    unfold x'
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have heq : a ^ 2 / ‖x‖ ^ 2 * ‖x‖ = a * (a / ‖x‖) := by field_simp [hx_pos.ne']
    rw [heq]
    have hlt1 : a / ‖x‖ < 1 := (div_lt_one hx_pos).mpr hx
    nlinarith
  have hx'_in : (x' 0 / a) ^ 2 + (x' 1 / (1 * a)) ^ 2 < 1 := by
    have hmem : x' ∈ Metric.ball (0 : R2) a := by
      simpa [Metric.mem_ball, dist_zero_right] using hx'_norm
    rwa [← Paper.disk_eq ha] at hmem
  have heval' : (1 / (Real.pi * E)) * (∫ y : R2, Galin.load a (1 * a) l 0 0 y / ‖x' - y‖) = 1 := by
    rw [Galin.evaluate ha zero_lt_one le_rfl l 0 0 x' hx'_in]
    simp only [Galin.tracePoly, mul_zero, add_zero, M0_closed, l]
    rw [hK]
    field_simp [hE.ne', ha.ne', Real.pi_ne_zero]
  have hint' : Integrable (fun y : R2 => Galin.load a (1 * a) l 0 0 y / ‖x' - y‖) volume := by
    by_contra hni
    rw [integral_undef hni, mul_zero] at heval'
    exact zero_ne_one heval'
  have hload_nn : ∀ y : R2, 0 ≤ Galin.load a (1 * a) l 0 0 y := fun y => by
    unfold Galin.load Galin.disk
    simp only [mul_zero, zero_mul, add_zero]
    split <;> positivity
  have hdom_ae : ∀ᵐ y : R2 ∂volume,
      Galin.load a (1 * a) l 0 0 y / ‖x - y‖ ≤
        (a / ‖x‖) * (Galin.load a (1 * a) l 0 0 y / ‖x' - y‖) := by
    have hne_ae : ∀ᵐ y : R2 ∂volume, x' ≠ y := by
      rw [ae_iff]
      have : {y : R2 | ¬ (x' ≠ y)} = {x'} := by ext y; simp [eq_comm]
      rw [this]; exact measure_singleton x'
    filter_upwards [hne_ae] with y hne
    by_cases hy : y ∈ Metric.ball (0 : R2) a
    · have hy_norm : ‖y‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hkel := kelvin_inv_norm_le_of_ne ha hx hy_norm hne
      have hmul := mul_le_mul_of_nonneg_left hkel (hload_nn y)
      calc Galin.load a (1 * a) l 0 0 y / ‖x - y‖
          = Galin.load a (1 * a) l 0 0 y * ‖x - y‖⁻¹ := div_eq_mul_inv _ _
        _ ≤ Galin.load a (1 * a) l 0 0 y * (a / ‖x‖ * ‖x' - y‖⁻¹) := hmul
        _ = a / ‖x‖ * (Galin.load a (1 * a) l 0 0 y / ‖x' - y‖) := by rw [div_eq_mul_inv]; ring
    · have hnot_ell : y ∉ openEllipse a (1 * a) := by rwa [Paper.disk_eq ha]
      change ¬ ((y 0 / a) ^ 2 + (y 1 / (1 * a)) ^ 2 < 1) at hnot_ell
      rw [one_mul] at hnot_ell
      have h0 : Galin.load a (1 * a) l 0 0 y = 0 := by
        rw [one_mul]; unfold Galin.load Galin.disk; simp [hnot_ell]
      rw [h0, zero_div, zero_div, mul_zero]
  have hint_x : Integrable (fun y : R2 => Galin.load a (1 * a) l 0 0 y / ‖x - y‖) volume := by
    refine (hint'.const_mul (a / ‖x‖)).mono' ?_ ?_
    · exact ((Galin.load_meas a (1 * a) l 0 0).div
        (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable
    · filter_upwards [hdom_ae] with y hy
      rw [Real.norm_of_nonneg (div_nonneg (hload_nn y) (norm_nonneg _))]
      exact hy
  have hint_le : (∫ y : R2, Galin.load a (1 * a) l 0 0 y / ‖x - y‖) ≤
      (a / ‖x‖) * (∫ y : R2, Galin.load a (1 * a) l 0 0 y / ‖x' - y‖) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hint_x (hint'.const_mul (a / ‖x‖)) hdom_ae
  calc (1 / (Real.pi * E)) * (∫ y : R2, Galin.load a (1 * a) l 0 0 y / ‖x - y‖)
      ≤ (1 / (Real.pi * E)) * ((a / ‖x‖) * (∫ y : R2, Galin.load a (1 * a) l 0 0 y / ‖x' - y‖)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (a / ‖x‖) * ((1 / (Real.pi * E)) * (∫ y : R2, Galin.load a (1 * a) l 0 0 y / ‖x' - y‖)) := by
        ring
    _ = a / ‖x‖ := by rw [heval', mul_one]

/-- **Existence, uniqueness, and unconditional Kelvin exterior decay of the circular-disk
capacitary minimizer:**
Given `RieszHalfSpace`, the exact disk capacitary potential $v_D$ satisfies:
1. `FiniteField v_D`, $v_D = 1$ a.e. on $B(0, a)$, and $2 U_{\mathrm{el}}[v_D] = 2 E^* a$;
2. $v_D(x) \le a / \|x\| < 1$ a.e. outside $\overline{B(0, a)}$;
3. Every `FiniteField w` with $w \ge 1$ a.e. on $B(0, a)$ and $2 U_{\mathrm{el}}[w] = 2 E^* a$
   satisfies $w =^{\text{a.e.}} v_D$ (hence $w(x) \le a / \|x\| < 1$ a.e. outside $\overline{B(0, a)}$). -/
theorem disk_potential_unique_and_kelvin {E a : ℝ} (hE : 0 < E) (ha : 0 < a)
    (R : RieszHalfSpace) :
    ∃ v_D : R2 → ℝ, FiniteField v_D ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) a), v_D x = 1) ∧
      2 * U_elENN E v_D = ENNReal.ofReal (2 * E * a) ∧
      (∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : R2) a)ᶜ,
        v_D x ≤ a / ‖x‖ ∧ v_D x < 1) ∧
      (∀ w : R2 → ℝ, FiniteField w →
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) a), 1 ≤ w x) →
        2 * U_elENN E w = ENNReal.ofReal (2 * E * a) →
        w =ᵐ[volume] v_D) := by
  let l := E * a / (2 * ellipticK (1 - (1 : ℝ) ^ 2))
  have hK_ell : ellipticK (1 - (1 : ℝ) ^ 2) = Real.pi / 2 := by
    rw [one_pow, sub_self, ellipticK_zero]
  have hp := Galin.load_four_thirds ha (mul_pos zero_lt_one ha) l 0 0
  obtain ⟨v_D, hv_D, hpot, hweak⟩ := R E hE _ (Galin.load_meas a (1 * a) l 0 0) hp
  have ht : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) a), v_D x = 1 := by
    rw [← Paper.disk_eq ha]
    filter_upwards [ae_restrict_mem (Galin.ellipse_meas a (1 * a)), ae_restrict_of_ae hpot] with x hx he
    rw [he, Galin.evaluate ha zero_lt_one le_rfl l 0 0 x hx]
    simp only [Galin.tracePoly, mul_zero, add_zero, M0_closed, l]
    rw [hK_ell]
    field_simp [hE.ne', ha.ne', Real.pi_ne_zero]
  have hB_self : B_el E v_D v_D = 2 * E * a := by
    rw [hweak v_D hv_D]
    have hl_eq : 2 * Real.pi * l = 2 * E * a := by
      unfold l; rw [hK_ell]; field_simp [Real.pi_ne_zero]
    rw [← hl_eq, ← Galin.flat_load ha (mul_pos zero_lt_one ha)]
    refine integral_congr_ae ?_
    have ht_ell : ∀ᵐ x ∂volume.restrict (openEllipse a (1 * a)), v_D x = 1 := by
      rwa [Paper.disk_eq ha]
    filter_upwards [(ae_restrict_iff' (Galin.ellipse_meas a (1 * a))).mp ht_ell] with x hx
    by_cases h : x ∈ openEllipse a (1 * a)
    · rw [hx h, mul_one]
    · change ¬ ((x 0 / a) ^ 2 + (x 1 / (1 * a)) ^ 2 < 1) at h
      rw [one_mul] at h
      rw [one_mul]; unfold Galin.load Galin.disk; simp [h]
  have h2U : 2 * U_elENN E v_D = ENNReal.ofReal (2 * E * a) := by
    rw [← hB_self, Galin.B_self hE hv_D, ENNReal.ofReal_mul (by norm_num),
      show ENNReal.ofReal 2 = 2 by norm_num, show U_el E v_D = (U_elENN E v_D).toReal by rfl,
      ENNReal.ofReal_toReal (Galin.finite_elastic hv_D E)]
  have hkelvin : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : R2) a)ᶜ,
      v_D x ≤ a / ‖x‖ ∧ v_D x < 1 := by
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.isOpen_compl.measurableSet,
      ae_restrict_of_ae hpot] with x hx hpx
    have hgt : a < ‖x‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hle : v_D x ≤ a / ‖x‖ := by
      rw [hpx]
      exact disk_potential_kelvin_le hE ha hgt
    have hlt1 : a / ‖x‖ < 1 := (div_lt_one (lt_trans ha hgt)).mpr hgt
    exact ⟨hle, lt_of_le_of_lt hle hlt1⟩
  refine ⟨v_D, hv_D, ht, h2U, hkelvin, fun w hw hw_ge hw_eq => ?_⟩
  obtain ⟨V, hV⟩ := HdotHalf.exists_HdotHalf_of_func hv_D.1 hv_D.2.1 hv_D.2.2
  obtain ⟨W, hW⟩ := HdotHalf.exists_HdotHalf_of_func hw.1 hw.2.1 hw.2.2
  have hV_norm : (E / 4) * ‖V‖ ^ 2 = E * a := by
    have h1 := HdotHalf.U_el_eq_of_ae_toLp4 hE.le hV.symm
    have h2 : U_el E v_D = E * a := by
      have := congrArg ENNReal.toReal h2U
      rw [ENNReal.toReal_mul, show (2 : ENNReal).toReal = 2 by norm_num,
        ENNReal.toReal_ofReal (by positivity)] at this
      change (U_elENN E v_D).toReal = E * a
      linarith
    linarith
  have hW_norm : (E / 4) * ‖W‖ ^ 2 = E * a := by
    have h1 := HdotHalf.U_el_eq_of_ae_toLp4 hE.le hW.symm
    have h2 : U_el E w = E * a := by
      have := congrArg ENNReal.toReal hw_eq
      rw [ENNReal.toReal_mul, show (2 : ENNReal).toReal = 2 by norm_num,
        ENNReal.toReal_ofReal (by positivity)] at this
      change (U_elENN E w).toReal = E * a
      linarith
    linarith
  let M : HdotHalf := ((1 / 2 : ℝ)) • (W + V)
  have hM_ge : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) a), 1 ≤ HdotHalf.reprFunc M x := by
    have hM_ae : HdotHalf.reprFunc M =ᵐ[volume] fun x => (1 / 2 : ℝ) * (w x + v_D x) := by
      have h1 := HdotHalf.reprFunc_ae_eq M
      have h2 : HdotHalf.toLp4 M = (1 / 2 : ℝ) • (HdotHalf.toLp4 W + HdotHalf.toLp4 V) := by
        simp only [M, HdotHalf.toLp4_smul, HdotHalf.toLp4_add]
      rw [h2] at h1
      filter_upwards [h1, Lp.coeFn_smul (1 / 2 : ℝ) (HdotHalf.toLp4 W + HdotHalf.toLp4 V),
        Lp.coeFn_add (HdotHalf.toLp4 W) (HdotHalf.toLp4 V), hW, hV] with x hx1 hx2 hx3 hwx hvx
      rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, Pi.add_apply, hwx, hvx]
    filter_upwards [ae_restrict_of_ae hM_ae, hw_ge, ht] with x hx h1 h2
    rw [hx, h2]; linarith
  have hM_min : E * a ≤ (E / 4) * ‖M‖ ^ 2 := by
    have hK_le : K_varENN E (Metric.ball (0 : R2) a) ≤ 2 * U_elENN E (HdotHalf.reprFunc M) := by
      unfold K_varENN
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact iInf_le_of_le (HdotHalf.reprFunc M)
        (iInf_le_of_le (HdotHalf.reprFunc_measurable M)
          (iInf_le_of_le (HdotHalf.reprFunc_memLp M) (iInf_le _ hM_ge)))
    rw [(Paper.disk_solution R hE ha 1).1] at hK_le
    have hM_fin : U_elENN E (HdotHalf.reprFunc M) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable M)
          (HdotHalf.reprFunc_ae_eq M)).ne
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hM_fin) hK_le
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      show (2 : ENNReal).toReal = 2 by norm_num] at hreal
    have hMu := HdotHalf.U_el_eq_of_ae_toLp4 hE.le (HdotHalf.reprFunc_ae_eq M)
    change 2 * E * a ≤ 2 * U_el E (HdotHalf.reprFunc M) at hreal
    linarith
  have hpar : ‖W + V‖ ^ 2 + ‖W - V‖ ^ 2 = 2 * ‖W‖ ^ 2 + 2 * ‖V‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hM_sq : ‖M‖ ^ 2 = (1 / 4 : ℝ) * ‖W + V‖ ^ 2 := by
    unfold M
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    norm_num
  have hWV_zero : ‖W - V‖ = 0 := by
    have hnorm_eq : ‖W‖ ^ 2 = 4 * a ∧ ‖V‖ ^ 2 = 4 * a := by
      constructor <;> nlinarith
    have hM_ge4a : 4 * a ≤ ‖M‖ ^ 2 := by nlinarith
    have hsq0 : ‖W - V‖ ^ 2 ≤ 0 := by linarith [hpar, hM_sq, hnorm_eq.1, hnorm_eq.2, hM_ge4a]
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hEqHV : W = V := sub_eq_zero.mp (norm_eq_zero.mp hWV_zero)
  have hLp_eq : (HdotHalf.toLp4 W : R2 → ℝ) =ᵐ[volume] (HdotHalf.toLp4 V : R2 → ℝ) := by
    rw [hEqHV]
  exact hW.symm.trans (hLp_eq.trans hV)

/-! ### Quasi-Everywhere Variational Capacity `K_qcapENN` and `outerHalfCap` Algebra -/

/-- Quasi-everywhere obstacle condition: $v$ admits a half-order quasi-continuous representative
$f =^{\text{a.e.}} v$ satisfying $f \ge 1$ outside a set of zero outer half-order capacity. -/
def QuasiGeOne (Ω : Set R2) (v : R2 → ℝ) : Prop :=
  ∃ f : R2 → ℝ, f =ᵐ[volume] v ∧ HalfQuasiContinuous f ∧
    ∃ S : Set R2, outerHalfCap S = 0 ∧ ∀ x ∈ Ω \ S, 1 ≤ f x

/-- Quasi-everywhere variational flat-punch stiffness $K_{\mathrm{qcap}}(\Omega)$ (Theorem 4(c),
matching the paper's $\tilde{v} \ge 1$ q.e. on $\Omega$ definition). -/
noncomputable def K_qcapENN (E : ℝ) (Ω : Set R2) : ENNReal :=
  2 * ⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : QuasiGeOne Ω v), U_elENN E v

theorem outerHalfCap_mono {S₁ S₂ : Set R2} (hsub : S₁ ⊆ S₂) :
    outerHalfCap S₁ ≤ outerHalfCap S₂ := by
  unfold outerHalfCap
  refine le_iInf fun O => le_iInf fun hO => le_iInf fun h2O => le_iInf fun v =>
    le_iInf fun hv => le_iInf fun ht => ?_
  exact iInf_le_of_le O (iInf_le_of_le hO (iInf_le_of_le (hsub.trans h2O)
    (iInf_le_of_le v (iInf_le_of_le hv (iInf_le _ ht)))))

/-- Every set of zero outer half-order capacity has zero Lebesgue measure. -/
theorem volume_eq_zero_of_outerHalfCap_eq_zero {S : Set R2} (hS : outerHalfCap S = 0) :
    volume S = 0 := by
  apply le_bot_iff.mp
  by_contra h
  have hpos : 0 < volume S := lt_of_not_ge h
  have hlt : ∀ ε : ENNReal, 0 < ε → volume S ≤ ε ^ 2 := by
    intro ε hε
    have hcap : outerHalfCap S < ε := by rwa [hS]
    unfold outerHalfCap at hcap
    simp only [iInf_lt_iff] at hcap
    obtain ⟨O, hO, hSO, v, hv, hge, hnorm⟩ := hcap
    have hLp_lt : (eLpNorm v 4 volume) ^ 2 < ε := lt_of_le_of_lt le_self_add hnorm
    have hvol_le : volume O ≤ (eLpNorm v 4 volume) ^ 4 := by
      have h1 : (∫⁻ _x in O, (1 : ENNReal)) ≤ ∫⁻ x, (‖v x‖ₑ) ^ (4 : ℝ) := by
        calc (∫⁻ _x in O, (1 : ENNReal))
            ≤ ∫⁻ x in O, (‖v x‖ₑ) ^ (4 : ℝ) := by
              refine setLIntegral_mono_ae' hO.measurableSet ?_
              filter_upwards [(ae_restrict_iff' hO.measurableSet).mp hge] with x hx hxO
              have h1v : (1 : ENNReal) ≤ ‖v x‖ₑ := by
                rw [Real.eNorm_eq_ofReal (le_trans zero_le_one (hx hxO)), ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (hx hxO)
              simpa using ENNReal.rpow_le_rpow h1v (by norm_num : (0 : ℝ) ≤ 4)
          _ ≤ ∫⁻ x, (‖v x‖ₑ) ^ (4 : ℝ) := setLIntegral_le_lintegral O _
      rw [setLIntegral_one] at h1
      have he4 : (eLpNorm v 4 volume) ^ 4 = ∫⁻ x, (‖v x‖ₑ) ^ (4 : ℝ) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hv.1.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [he4]
      exact h1
    calc volume S ≤ volume O := measure_mono hSO
      _ ≤ (eLpNorm v 4 volume) ^ 4 := hvol_le
      _ = ((eLpNorm v 4 volume) ^ 2) ^ 2 := by ring
      _ ≤ ε ^ 2 := pow_le_pow_left hLp_lt.le 2
  by_cases htop : volume S = ⊤
  · have h1 := hlt 1 zero_lt_one
    rw [htop, one_pow] at h1
    exact absurd h1 (by simp)
  · set r : ℝ := (volume S).toReal
    have hr : 0 < r := ENNReal.toReal_pos hpos.ne' htop
    have hε_pos : 0 < ENNReal.ofReal (Real.sqrt (r / 2)) := ENNReal.ofReal_pos.mpr (by positivity)
    have hle := hlt (ENNReal.ofReal (Real.sqrt (r / 2))) hε_pos
    rw [← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity),
      ← ENNReal.ofReal_toReal htop] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    change r ≤ r / 2 at hreal
    linarith

/-- Positive part `max v 0` preserves `FiniteField` with non-increasing norms. -/
theorem finiteField_posPart {v : R2 → ℝ} (hv : FiniteField v) :
    FiniteField (fun x => max (v x) 0) ∧
    eLpNorm (fun x => max (v x) 0) 4 volume ≤ eLpNorm v 4 volume ∧
    gagliardoEnergyENN univ (fun x => max (v x) 0) ≤ gagliardoEnergyENN univ v := by
  have hm : Measurable (fun x => max (v x) 0) := hv.1.max measurable_const
  have hle_pt : ∀ x : R2, ‖max (v x) 0‖ ≤ |v x| := fun x => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hmem : MemLp (fun x => max (v x) 0) 4 volume :=
    hv.2.1.abs.mono' hm.aestronglyMeasurable (Eventually.of_forall hle_pt)
  have hLp_le : eLpNorm (fun x => max (v x) 0) 4 volume ≤ eLpNorm v 4 volume := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hv.1.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
    gcongr with x
    rw [Real.eNorm_eq_ofReal (le_max_right _ _), Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
  have hgag_le : gagliardoEnergyENN univ (fun x => max (v x) 0) ≤ gagliardoEnergyENN univ v := by
    unfold gagliardoEnergyENN
    refine setLIntegral_mono_ae' MeasurableSet.univ (Eventually.of_forall fun x _ => ?_)
    refine setLIntegral_mono_ae' MeasurableSet.univ (Eventually.of_forall fun y _ => ?_)
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    have habs : |max (v x) 0 - max (v y) 0| ≤ |v x - v y| := by
      rcases le_total (v x) 0 with hx | hx <;> rcases le_total (v y) 0 with hy | hy
      · simp [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hx, max_eq_left hy]
    nlinarith [sq_abs (max (v x) 0 - max (v y) 0), sq_abs (v x - v y),
      abs_nonneg (max (v x) 0 - max (v y) 0)]
  exact ⟨⟨hm, hmem, lt_of_le_of_lt hgag_le hv.2.2⟩, hLp_le, hgag_le⟩

/-- Unit truncation `min (max v 0) 1` preserves `FiniteField` with non-increasing norms. -/
theorem finiteField_unitTrunc (E : ℝ) {v : R2 → ℝ} (hv : FiniteField v) :
    FiniteField (fun x => min (max (v x) 0) 1) ∧
    U_elENN E (fun x => min (max (v x) 0) 1) ≤ U_elENN E v := by
  have hm : Measurable (fun x => min (max (v x) 0) 1) := (hv.1.max measurable_const).min measurable_const
  have hle_pt : ∀ x : R2, ‖min (max (v x) 0) 1‖ ≤ |v x| := fun x => by
    have hnn : 0 ≤ min (max (v x) 0) 1 := le_min (le_max_right _ _) zero_le_one
    rw [Real.norm_of_nonneg hnn]
    exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
  have hmem : MemLp (fun x => min (max (v x) 0) 1) 4 volume :=
    hv.2.1.abs.mono' hm.aestronglyMeasurable (Eventually.of_forall hle_pt)
  have hgag_le : gagliardoEnergyENN univ (fun x => min (max (v x) 0) 1) ≤ gagliardoEnergyENN univ v := by
    unfold gagliardoEnergyENN
    refine setLIntegral_mono_ae' MeasurableSet.univ (Eventually.of_forall fun x _ => ?_)
    refine setLIntegral_mono_ae' MeasurableSet.univ (Eventually.of_forall fun y _ => ?_)
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hlip : ∀ a b : ℝ, |min (max a 0) 1 - min (max b 0) 1| ≤ |a - b| := fun a b => by
      have h1 : |min (max a 0) 1 - min (max b 0) 1| ≤ |max a 0 - max b 0| := by
        rcases le_total (max a 0) 1 with ha | ha <;> rcases le_total (max b 0) 1 with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · simp [min_eq_right ha, min_eq_right hb]
      have h2 : |max a 0 - max b 0| ≤ |a - b| := by
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
        · simp [max_eq_right ha, max_eq_right hb]
        · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
            abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
            abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left ha, max_eq_left hb]
      exact h1.trans h2
    have h := hlip (v x) (v y)
    nlinarith [sq_abs (min (max (v x) 0) 1 - min (max (v y) 0) 1), sq_abs (v x - v y),
      abs_nonneg (min (max (v x) 0) 1 - min (max (v y) 0) 1)]
  exact ⟨⟨hm, hmem, lt_of_le_of_lt hgag_le hv.2.2⟩,
    mul_le_mul_of_nonneg_left hgag_le bot_le⟩

/-- **Finite subadditivity bound for `outerHalfCap`:**
`outerHalfCap (S₁ ∪ S₂) ≤ 4 * (outerHalfCap S₁ + outerHalfCap S₂)`. -/
theorem outerHalfCap_union_le (S₁ S₂ : Set R2) :
    outerHalfCap (S₁ ∪ S₂) ≤ 4 * (outerHalfCap S₁ + outerHalfCap S₂) := by
  have hpair : ∀ (O₁ O₂ : Set R2), IsOpen O₁ → S₁ ⊆ O₁ → IsOpen O₂ → S₂ ⊆ O₂ →
      ∀ (v₁ v₂ : R2 → ℝ), FiniteField v₁ → (∀ᵐ x ∂volume.restrict O₁, 1 ≤ v₁ x) →
        FiniteField v₂ → (∀ᵐ x ∂volume.restrict O₂, 1 ≤ v₂ x) →
        outerHalfCap (S₁ ∪ S₂) ≤
          4 * (((eLpNorm v₁ 4 volume) ^ 2 + gagliardoEnergyENN univ v₁) +
               ((eLpNorm v₂ 4 volume) ^ 2 + gagliardoEnergyENN univ v₂)) := by
    intro O₁ O₂ hO₁ hS₁ hO₂ hS₂ v₁ v₂ hv₁ ht₁ hv₂ ht₂
    obtain ⟨hw₁, hLp₁, hgag₁⟩ := finiteField_posPart hv₁
    obtain ⟨hw₂, hLp₂, hgag₂⟩ := finiteField_posPart hv₂
    let w₁ : R2 → ℝ := fun x => max (v₁ x) 0
    let w₂ : R2 → ℝ := fun x => max (v₂ x) 0
    let u : R2 → ℝ := fun x => w₁ x + w₂ x
    have hum : Measurable u := hw₁.1.add hw₂.1
    have hu_lp : MemLp u 4 volume := hw₁.2.1.add hw₂.2.1
    have hu_gag_le : gagliardoEnergyENN univ u ≤
        2 * gagliardoEnergyENN univ w₁ + 2 * gagliardoEnergyENN univ w₂ := by
      have hm_ker : ∀ f : R2 → ℝ, Measurable f →
          Measurable (fun x : R2 => ∫⁻ y : R2, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ 3)) := by
        intro f hf
        exact Measurable.lintegral_prod_right' (ν := (volume : Measure R2))
          ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2 |>.div
            (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal)
      unfold gagliardoEnergyENN
      rw [Measure.restrict_univ, ← lintegral_const_mul _ (hm_ker w₁ hw₁.1),
        ← lintegral_const_mul _ (hm_ker w₂ hw₂.1),
        ← lintegral_add_left ((hm_ker w₁ hw₁.1).const_mul 2)]
      refine lintegral_mono fun x => ?_
      have hmx1 : Measurable (fun y : R2 => ENNReal.ofReal ((w₁ x - w₁ y) ^ 2 / ‖x - y‖ ^ 3)) :=
        (((measurable_const.sub hw₁.1).pow_const 2).div
          (((continuous_const.sub continuous_id).norm.pow 3).measurable)).ennreal_ofReal
      have hmx2 : Measurable (fun y : R2 => ENNReal.ofReal ((w₂ x - w₂ y) ^ 2 / ‖x - y‖ ^ 3)) :=
        (((measurable_const.sub hw₂.1).pow_const 2).div
          (((continuous_const.sub continuous_id).norm.pow 3).measurable)).ennreal_ofReal
      rw [← lintegral_const_mul _ hmx1, ← lintegral_const_mul _ hmx2,
        ← lintegral_add_left (hmx1.const_mul 2)]
      refine lintegral_mono fun y => ?_
      have h2eq : ∀ a : ℝ, 0 ≤ a → (2 : ENNReal) * ENNReal.ofReal a = ENNReal.ofReal (2 * a) :=
        fun a ha => by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      rw [h2eq _ (by positivity), h2eq _ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsq : (u x - u y) ^ 2 ≤ 2 * (w₁ x - w₁ y) ^ 2 + 2 * (w₂ x - w₂ y) ^ 2 := by
        dsimp only [u]; nlinarith [sq_nonneg ((w₁ x - w₁ y) - (w₂ x - w₂ y))]
      have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ ‖x - y‖ ^ 3)
      linarith [add_div (2 * (w₁ x - w₁ y) ^ 2) (2 * (w₂ x - w₂ y) ^ 2) (‖x - y‖ ^ 3),
        mul_div_assoc (2 : ℝ) ((w₁ x - w₁ y) ^ 2) (‖x - y‖ ^ 3),
        mul_div_assoc (2 : ℝ) ((w₂ x - w₂ y) ^ 2) (‖x - y‖ ^ 3)]
    have hu_fin : FiniteField u :=
      ⟨hum, hu_lp, lt_of_le_of_lt hu_gag_le
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hw₁.2.2,
          ENNReal.mul_lt_top (by simp) hw₂.2.2⟩)⟩
    have hu_ge : ∀ᵐ x ∂volume.restrict (O₁ ∪ O₂), 1 ≤ u x := by
      apply (ae_restrict_iff' (hO₁.union hO₂).measurableSet).mpr
      filter_upwards [(ae_restrict_iff' hO₁.measurableSet).mp ht₁,
        (ae_restrict_iff' hO₂.measurableSet).mp ht₂] with x hx1 hx2 hxU
      rcases hxU with h1 | h2
      · have : 1 ≤ w₁ x := le_trans (hx1 h1) (le_max_left _ _)
        have : 0 ≤ w₂ x := le_max_right _ _
        dsimp only [u]; linarith
      · have : 0 ≤ w₁ x := le_max_right _ _
        have : 1 ≤ w₂ x := le_trans (hx2 h2) (le_max_left _ _)
        dsimp only [u]; linarith
    have hu_lp_sq : (eLpNorm u 4 volume) ^ 2 ≤
        4 * (eLpNorm v₁ 4 volume) ^ 2 + 4 * (eLpNorm v₂ 4 volume) ^ 2 := by
      have htri : eLpNorm u 4 volume ≤ eLpNorm v₁ 4 volume + eLpNorm v₂ 4 volume :=
        (eLpNorm_add_le (f := w₁) (g := w₂) (p := 4) (μ := volume) (by norm_num)).trans
          (add_le_add hLp₁ hLp₂)
      rcases le_total (eLpNorm v₁ 4 volume) (eLpNorm v₂ 4 volume) with h | h
      · calc (eLpNorm u 4 volume) ^ 2
            ≤ (eLpNorm v₂ 4 volume + eLpNorm v₂ 4 volume) ^ 2 :=
              pow_le_pow_left (htri.trans (add_le_add_left h _)) 2
          _ = 4 * (eLpNorm v₂ 4 volume) ^ 2 := by ring
          _ ≤ 4 * (eLpNorm v₁ 4 volume) ^ 2 + 4 * (eLpNorm v₂ 4 volume) ^ 2 := le_add_self
      · calc (eLpNorm u 4 volume) ^ 2
            ≤ (eLpNorm v₁ 4 volume + eLpNorm v₁ 4 volume) ^ 2 :=
              pow_le_pow_left (htri.trans (add_le_add_right h _)) 2
          _ = 4 * (eLpNorm v₁ 4 volume) ^ 2 := by ring
          _ ≤ 4 * (eLpNorm v₁ 4 volume) ^ 2 + 4 * (eLpNorm v₂ 4 volume) ^ 2 := le_self_add
    have hcap_u : outerHalfCap (S₁ ∪ S₂) ≤ (eLpNorm u 4 volume) ^ 2 + gagliardoEnergyENN univ u := by
      unfold outerHalfCap
      exact iInf_le_of_le (O₁ ∪ O₂) (iInf_le_of_le (hO₁.union hO₂)
        (iInf_le_of_le (Set.union_subset_union hS₁ hS₂)
          (iInf_le_of_le u (iInf_le_of_le hu_fin (iInf_le _ hu_ge)))))
    have hg4 : gagliardoEnergyENN univ u ≤
        4 * gagliardoEnergyENN univ v₁ + 4 * gagliardoEnergyENN univ v₂ := by
      calc gagliardoEnergyENN univ u
          ≤ 2 * gagliardoEnergyENN univ w₁ + 2 * gagliardoEnergyENN univ w₂ := hu_gag_le
        _ ≤ 4 * gagliardoEnergyENN univ v₁ + 4 * gagliardoEnergyENN univ v₂ :=
          add_le_add (mul_le_mul' (by norm_num) hgag₁) (mul_le_mul' (by norm_num) hgag₂)
    calc outerHalfCap (S₁ ∪ S₂)
        ≤ (eLpNorm u 4 volume) ^ 2 + gagliardoEnergyENN univ u := hcap_u
      _ ≤ (4 * (eLpNorm v₁ 4 volume) ^ 2 + 4 * (eLpNorm v₂ 4 volume) ^ 2) +
          (4 * gagliardoEnergyENN univ v₁ + 4 * gagliardoEnergyENN univ v₂) :=
        add_le_add hu_lp_sq hg4
      _ = 4 * (((eLpNorm v₁ 4 volume) ^ 2 + gagliardoEnergyENN univ v₁) +
               ((eLpNorm v₂ 4 volume) ^ 2 + gagliardoEnergyENN univ v₂)) := by ring
  -- Take infimum over (O₁, v₁) and (O₂, v₂) via ε-criterion
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
  have hsum_ne : outerHalfCap S₁ + outerHalfCap S₂ ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (by norm_num)] at htop
    exact lt_irrefl ⊤ htop
  have h1 : outerHalfCap S₁ ≠ ⊤ := fun h => hsum_ne (by simp [h])
  have h2 : outerHalfCap S₂ ≠ ⊤ := fun h => hsum_ne (by simp [h])
  have hε_pos : (0 : ENNReal) < (ε : ENNReal) := ENNReal.coe_pos.mpr hε
  have hε8 : 0 < (ε : ENNReal) / 8 := ENNReal.div_pos hε_pos.ne' (by norm_num)
  have hlt1 : outerHalfCap S₁ < outerHalfCap S₁ + (ε : ENNReal) / 8 := ENNReal.lt_add_right h1 hε8.ne'
  have hlt2 : outerHalfCap S₂ < outerHalfCap S₂ + (ε : ENNReal) / 8 := ENNReal.lt_add_right h2 hε8.ne'
  unfold outerHalfCap at hlt1 hlt2
  simp only [iInf_lt_iff] at hlt1 hlt2
  obtain ⟨O₁, hO₁, hS₁, v₁, hv₁, ht₁, hb₁⟩ := hlt1
  obtain ⟨O₂, hO₂, hS₂, v₂, hv₂, ht₂, hb₂⟩ := hlt2
  calc outerHalfCap (S₁ ∪ S₂)
      ≤ 4 * (((eLpNorm v₁ 4 volume) ^ 2 + gagliardoEnergyENN univ v₁) +
             ((eLpNorm v₂ 4 volume) ^ 2 + gagliardoEnergyENN univ v₂)) :=
        hpair O₁ O₂ hO₁ hS₁ hO₂ hS₂ v₁ v₂ hv₁ ht₁ hv₂ ht₂
    _ ≤ 4 * ((outerHalfCap S₁ + (ε : ENNReal) / 8) + (outerHalfCap S₂ + (ε : ENNReal) / 8)) :=
        mul_le_mul_of_nonneg_left (add_le_add hb₁.le hb₂.le) bot_le
    _ = 4 * (outerHalfCap S₁ + outerHalfCap S₂) + (4 * ((ε : ENNReal) / 8) + 4 * ((ε : ENNReal) / 8)) := by ring
    _ = 4 * (outerHalfCap S₁ + outerHalfCap S₂) + (ε : ENNReal) := by
        congr 1
        rw [← two_mul, ← mul_assoc, show (2 : ENNReal) * 4 = 8 by norm_num,
          ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

theorem outerHalfCap_union_eq_zero {S₁ S₂ : Set R2}
    (h1 : outerHalfCap S₁ = 0) (h2 : outerHalfCap S₂ = 0) :
    outerHalfCap (S₁ ∪ S₂) = 0 := by
  apply le_bot_iff.mp
  calc outerHalfCap (S₁ ∪ S₂) ≤ 4 * (outerHalfCap S₁ + outerHalfCap S₂) := outerHalfCap_union_le S₁ S₂
    _ = 0 := by rw [h1, h2]; simp

/-- **Countable union of zero-capacity sets has zero capacity** (using `CompleteSpace HdotHalf`). -/
theorem outerHalfCap_iUnion_eq_zero {E : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {S : ℕ → Set R2} (hS : ∀ n : ℕ, outerHalfCap (S n) = 0) :
    outerHalfCap (⋃ n : ℕ, S n) = 0 := by
  have : CompleteSpace HdotHalf := HdotHalf.completeSpace_HdotHalf D
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  apply le_bot_iff.mp
  by_contra h
  have hpos : 0 < outerHalfCap (⋃ n : ℕ, S n) := lt_of_not_ge h
  obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < outerHalfCap (⋃ n : ℕ, S n) := by
    by_cases htop : outerHalfCap (⋃ n : ℕ, S n) = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · set tr : ℝ := (outerHalfCap (⋃ n : ℕ, S n)).toReal
      have htr : 0 < tr := ENNReal.toReal_pos hpos.ne' htop
      refine ⟨tr / 2, half_pos htr, ?_⟩
      have heq : outerHalfCap (⋃ n : ℕ, S n) = ENNReal.ofReal tr := (ENNReal.ofReal_toReal htop).symm
      rw [heq]
      exact (ENNReal.ofReal_lt_ofReal_iff htr).mpr (half_lt_self htr)
  set C_tot : ℝ := (D.C_DL + 1) * (4 * Real.pi)
  have hC_pos : 0 < C_tot := by unfold C_tot; have := D.C_DL_pos; positivity
  set δ : ℝ := Real.sqrt (r / (4 * C_tot))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  -- For each n, choose O_n open ⊇ S_n and v_n ≥ 0 with (eLpNorm v_n 4)^2 + gagliardo v_n < 4π * (δ / 2^(n+1))^2
  have hex : ∀ n : ℕ, ∃ (O : Set R2) (v : R2 → ℝ), IsOpen O ∧ S n ⊆ O ∧
      FiniteField v ∧ (∀ x, 0 ≤ v x) ∧ (∀ᵐ x ∂volume.restrict O, 1 ≤ v x) ∧
      gagliardoEnergyENN univ v < ENNReal.ofReal (4 * Real.pi * (δ / (2 : ℝ) ^ (n + 1)) ^ 2) := by
    intro n
    set ε_n : ℝ := 4 * Real.pi * (δ / (2 : ℝ) ^ (n + 1)) ^ 2
    have hε_pos : 0 < ε_n := by unfold ε_n; positivity
    have hlt : outerHalfCap (S n) < ENNReal.ofReal ε_n := by
      rw [hS n]; exact ENNReal.ofReal_pos.mpr hε_pos
    unfold outerHalfCap at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨O, hO, hSO, v₀, hv₀, ht₀, hnorm⟩ := hlt
    obtain ⟨hv, _, hgag_le⟩ := finiteField_posPart hv₀
    refine ⟨O, fun x => max (v₀ x) 0, hO, hSO, hv, fun x => le_max_right _ _,
      ht₀.mono fun _ hx => hx.trans (le_max_left _ _), ?_⟩
    exact lt_of_le_of_lt hgag_le (lt_of_le_of_lt le_add_self hnorm)
  choose O v hO hSO hv hv_nn hvt hvgag using hex
  -- Lift each v n to V n : HdotHalf with ‖V n‖ ≤ δ / 2^(n+1)
  have hlift : ∀ n : ℕ, ∃ V : HdotHalf, (HdotHalf.toLp4 V : R2 → ℝ) =ᵐ[volume] v n ∧
      ‖V‖ ≤ δ / (2 : ℝ) ^ (n + 1) := by
    intro n
    obtain ⟨V, hV⟩ := HdotHalf.exists_HdotHalf_of_func (hv n).1 (hv n).2.1 (hv n).2.2
    refine ⟨V, hV, ?_⟩
    have hE1 : U_el 1 (v n) = (1 / 4 : ℝ) * ‖V‖ ^ 2 :=
      HdotHalf.U_el_eq_of_ae_toLp4 zero_le_one hV.symm
    have hU_eq : U_el 1 (v n) = (1 / (16 * Real.pi)) * (gagliardoEnergyENN univ (v n)).toReal := by
      unfold U_el U_gag U_gagENN
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hgag_real : (gagliardoEnergyENN univ (v n)).toReal ≤ 4 * Real.pi * (δ / (2 : ℝ) ^ (n + 1)) ^ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvgag n).le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hsq : ‖V‖ ^ 2 ≤ (δ / (2 : ℝ) ^ (n + 1)) ^ 2 := by
      have h4 : ‖V‖ ^ 2 = (gagliardoEnergyENN univ (v n)).toReal / (4 * Real.pi) := by
        have hpi : 4 * Real.pi ≠ 0 := by positivity
        rw [eq_div_iff hpi]
        have h1' : 4 * U_el 1 (v n) = ‖V‖ ^ 2 := by linarith
        have h2' : 16 * Real.pi * U_el 1 (v n) = (gagliardoEnergyENN univ (v n)).toReal := by
          field_simp [Real.pi_ne_zero] at hU_eq ⊢; linarith
        rw [← h1', ← h2']; ring
      rw [h4, div_le_iff₀ (by positivity)]
      linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
  choose V hV hV_norm using hlift
  have hsumm_norm : Summable (fun n : ℕ => ‖V n‖) := by
    have hgeom : Summable (fun n : ℕ => δ / (2 : ℝ) ^ (n + 1)) := by
      have h1 : Summable (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (h1.mul_left (δ / 2)).congr fun n => ?_
      rw [pow_succ, one_div, inv_pow]; ring
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hV_norm hgeom
  have hsumm : Summable V := hsumm_norm.of_norm
  set W : HdotHalf := ∑' n : ℕ, V n
  have hW_norm : ‖W‖ ≤ δ := by
    calc ‖W‖ ≤ ∑' n : ℕ, ‖V n‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' n : ℕ, δ / (2 : ℝ) ^ (n + 1) := by
        have hgeom : Summable (fun n : ℕ => δ / (2 : ℝ) ^ (n + 1)) := by
          have h1 : Summable (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          refine (h1.mul_left (δ / 2)).congr fun n => ?_
          rw [pow_succ, one_div, inv_pow]; ring
        exact hsumm_norm.tsum_le_tsum hV_norm hgeom
      _ = δ := by
        have hrew : (fun n : ℕ => δ / (2 : ℝ) ^ (n + 1)) = fun n => (δ / 2) * ((1 / 2 : ℝ)) ^ n := by
          ext n; rw [pow_succ, one_div, inv_pow]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  -- Check W ≥ V n ≥ 1 a.e. on O n!
  let w : R2 → ℝ := HdotHalf.reprFunc W
  have hw_fin : FiniteField w :=
    ⟨HdotHalf.reprFunc_measurable W, HdotHalf.reprFunc_memLp W,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable W)
        (HdotHalf.reprFunc_ae_eq W)⟩
  have hW_ge_Vn : ∀ n : ℕ, ∀ᵐ x ∂volume, v n x ≤ w x := by
    intro n
    -- Partial sums S_k = ∑_{i < k} V i satisfy S_k → W in HdotHalf, hence toLp4 S_k → toLp4 W in L⁴!
    have hdiff_nn : ∀ᵐ x ∂volume, 0 ≤ HdotHalf.toLp4 (W - V n) x := by
      have hconv : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, V i) atTop (𝓝 W) :=
        hsumm.hasSum.tendsto_sum_nat
      have hconv_sub : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, V i) - V n) atTop (𝓝 (W - V n)) :=
        hconv.sub tendsto_const_nhds
      have hnn_k : ∀ k : ℕ, n < k →
          ∀ᵐ x ∂volume, (0 : ℝ) ≤ HdotHalf.toLp4 ((∑ i ∈ Finset.range k, V i) - V n) x := by
        intro k hk
        have hsum_eq : (∑ i ∈ Finset.range k, V i) - V n = ∑ i ∈ (Finset.range k).erase n, V i := by
          rw [← Finset.add_sum_erase (Finset.range k) V (Finset.mem_range.mpr hk), add_sub_cancel_left]
        rw [hsum_eq]
        have hfin_nn : ∀ s : Finset ℕ, ∀ᵐ x ∂volume, (0 : ℝ) ≤ HdotHalf.toLp4 (∑ i ∈ s, V i) x := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty, HdotHalf.toLp4_zero]
            filter_upwards [Lp.coeFn_zero ℝ 4 (volume : Measure R2)] with x _
            simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, HdotHalf.toLp4_add]
            filter_upwards [Lp.coeFn_add (HdotHalf.toLp4 (V a)) (HdotHalf.toLp4 (∑ i ∈ s, V i)),
              hV a, ih] with x hadd hva hs
            rw [hadd, Pi.add_apply, hva]
            exact add_nonneg (hv_nn a x) hs
        exact hfin_nn _
      -- Nonnegative cone in HdotHalf is closed by HdotHalf.isClosed_of_ae_closed!
      have hclosed : IsClosed {u : HdotHalf | ∀ᵐ x ∂volume, (0 : ℝ) ≤ HdotHalf.toLp4 u x} := by
        have h := HdotHalf.isClosed_of_ae_closed D (Ω := Set.univ) (P := fun _ y => (0 : ℝ) ≤ y)
          (fun _ => isClosed_Ici)
        simpa [Measure.restrict_univ] using h
      exact hclosed.mem_of_tendsto hconv_sub (eventually_atTop.mpr ⟨n + 1, fun k hk => hnn_k k hk⟩)
    filter_upwards [HdotHalf.reprFunc_ae_eq W,
      HdotHalf.toLp4_sub W (V n) ▸ Lp.coeFn_sub (HdotHalf.toLp4 W) (HdotHalf.toLp4 (V n)),
      hdiff_nn, hV n] with x hW_r hsub hnn hVn
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hVn] at hnn
    dsimp only [w]; linarith
  have hw_ge_union : ∀ᵐ x ∂volume.restrict (⋃ n : ℕ, O n), 1 ≤ w x := by
    rw [ae_restrict_iff' (isOpen_iUnion hO).measurableSet]
    have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, (x ∈ O n → 1 ≤ v n x) ∧ v n x ≤ w x := by
      refine ae_all_iff.mpr fun n => ?_
      filter_upwards [(ae_restrict_iff' (hO n).measurableSet).mp (hvt n), hW_ge_Vn n] with x h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hall] with x hx hxU
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxU
    exact (hx n).1 hn |>.trans (hx n).2
  have hcap_le : outerHalfCap (⋃ n : ℕ, S n) ≤
      (eLpNorm w 4 volume) ^ 2 + gagliardoEnergyENN univ w := by
    unfold outerHalfCap
    exact iInf_le_of_le (⋃ n, O n) (iInf_le_of_le (isOpen_iUnion hO)
      (iInf_le_of_le (Set.iUnion_mono hSO)
        (iInf_le_of_le w (iInf_le_of_le hw_fin (iInf_le _ hw_ge_union)))))
  have hgag_W : gagliardoEnergyENN univ w ≤ ENNReal.ofReal (4 * Real.pi * δ ^ 2) := by
    have h1 : U_el 1 w = (1 / 4 : ℝ) * ‖W‖ ^ 2 :=
      HdotHalf.U_el_eq_of_ae_toLp4 zero_le_one (HdotHalf.reprFunc_ae_eq W)
    have h2 : U_el 1 w = (1 / (16 * Real.pi)) * (gagliardoEnergyENN univ w).toReal := by
      unfold U_el U_gag U_gagENN
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hreal : (gagliardoEnergyENN univ w).toReal ≤ 4 * Real.pi * δ ^ 2 := by
      have hsq : ‖W‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW_norm 2
      have hpi : 4 * Real.pi ≠ 0 := by positivity
      have h4 : (gagliardoEnergyENN univ w).toReal = 4 * Real.pi * ‖W‖ ^ 2 := by
        have h1' : 4 * U_el 1 w = ‖W‖ ^ 2 := by linarith
        have h2' : 16 * Real.pi * U_el 1 w = (gagliardoEnergyENN univ w).toReal := by
          field_simp [Real.pi_ne_zero] at h2 ⊢; linarith
        rw [← h1', ← h2']; ring
      rw [h4]; nlinarith [Real.pi_pos]
    rw [← ENNReal.ofReal_toReal hw_fin.2.2.ne]
    exact ENNReal.ofReal_le_ofReal hreal
  have htot_le : (eLpNorm w 4 volume) ^ 2 + gagliardoEnergyENN univ w ≤ ENNReal.ofReal (r / 4) := by
    have hLp := D.deny_lions_L4 w hw_fin.1 hw_fin.2.1
    calc (eLpNorm w 4 volume) ^ 2 + gagliardoEnergyENN univ w
        ≤ ENNReal.ofReal D.C_DL * gagliardoEnergyENN univ w + gagliardoEnergyENN univ w :=
          add_le_add_left hLp _
      _ = ENNReal.ofReal (D.C_DL + 1) * gagliardoEnergyENN univ w := by
          rw [ENNReal.ofReal_add D.C_DL_pos.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      _ ≤ ENNReal.ofReal (D.C_DL + 1) * ENNReal.ofReal (4 * Real.pi * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hgag_W bot_le
      _ = ENNReal.ofReal (C_tot * δ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by linarith [D.C_DL_pos])]
          congr 1; unfold C_tot; ring
      _ = ENNReal.ofReal (r / 4) := by
          congr 1; unfold δ
          rw [Real.sq_sqrt (by positivity)]
          field_simp [hC_pos.ne']
  have hcontr : ENNReal.ofReal r < ENNReal.ofReal (r / 4) :=
    lt_of_lt_of_le hr_lt (hcap_le.trans htot_le)
  have hreal_contr := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r / 4)).mp hcontr
  linarith

/-- For every set $\Omega$, $K_{\mathrm{var}}(\Omega) \le K_{\mathrm{qcap}}(\Omega)$. -/
theorem K_varENN_le_K_qcapENN (E : ℝ) (Ω : Set R2) :
    K_varENN E Ω ≤ K_qcapENN E Ω := by
  unfold K_varENN K_qcapENN
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun hq => ?_
  obtain ⟨f, hfv, _, S, hS0, hfge⟩ := hq
  have hS_null : volume S = 0 := volume_eq_zero_of_outerHalfCap_eq_zero hS0
  have hvge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x := by
    rw [ae_iff]
    have hm_bad : MeasurableSet {x : R2 | ¬ (1 ≤ v x)} :=
      (measurableSet_le measurable_const hv.1).compl
    rw [Measure.restrict_apply hm_bad]
    have hsub : {x : R2 | ¬ (1 ≤ v x)} ∩ Ω ⊆ {x : R2 | f x ≠ v x} ∪ S := by
      intro x ⟨hnot, hxΩ⟩
      by_cases hfv_x : f x = v x
      · right
        by_contra hxnotS
        exact hnot (hfv_x ▸ hfge x ⟨hxΩ, hxnotS⟩)
      · exact Or.inl hfv_x
    exact measure_mono_null hsub (measure_union_null (ae_iff.mp hfv) hS_null)
  exact iInf_le_of_le v (iInf_le_of_le hv.1 (iInf_le_of_le hv.2.1 (iInf_le _ hvge)))

/-- On every open set $\Omega$, quasi-everywhere capacity agrees identically with a.e. capacity
(given `QuasiRepresentativeInput`). -/
theorem K_qcapENN_eq_K_varENN_of_isOpen (Q : QuasiRepresentativeInput) {E : ℝ} (hE : 0 < E)
    {Ω : Set R2} (ho : IsOpen Ω) :
    K_qcapENN E Ω = K_varENN E Ω := by
  apply le_antisymm _ (K_varENN_le_K_qcapENN E Ω)
  unfold K_qcapENN K_varENN
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine le_iInf fun v => le_iInf fun hvm => le_iInf fun hvlp => le_iInf fun hvge => ?_
  by_cases htop : gagliardoEnergyENN univ v = ⊤
  · rw [U_elENN, U_gagENN, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hv_fin : FiniteField v := ⟨hvm, hvlp, lt_top_iff_ne_top.mpr htop⟩
  obtain ⟨hw_fin, hw_le⟩ := finiteField_unitTrunc E hv_fin
  let w : R2 → ℝ := fun x => min (max (v x) 0) 1
  have hw_eq1 : w =ᵐ[volume.restrict Ω] fun _ => (1 : ℝ) := by
    filter_upwards [hvge] with x hx
    dsimp only [w]
    rw [max_eq_left (le_trans zero_le_one hx), min_eq_right hx]
  obtain ⟨f, hfw, hfq⟩ := Q w hw_fin
  have hfeq : f =ᵐ[volume.restrict Ω] fun _ => (1 : ℝ) :=
    EventuallyEq.trans (ae_restrict_of_ae hfw) hw_eq1
  have hpol : outerHalfCap {x ∈ Ω | f x ≠ 1} = 0 :=
    polar_mismatch hfq ho continuousOn_const hfeq
  have hq : QuasiGeOne Ω w := by
    refine ⟨f, hfw, hfq, {x ∈ Ω | f x ≠ 1}, hpol, fun x hx => ?_⟩
    have heq : f x = 1 := of_not_not fun hn => hx.2 ⟨hx.1, hn⟩
    linarith
  have hle_inf : (⨅ (u : R2 → ℝ) (_ : FiniteField u) (_ : QuasiGeOne Ω u), U_elENN E u) ≤ U_elENN E w :=
    iInf_le_of_le w (iInf_le_of_le hw_fin (iInf_le _ hq))
  exact hle_inf.trans hw_le

/-- Pointwise maximum of two half-order quasi-continuous functions is half-order quasi-continuous. -/
theorem halfQuasiContinuous_max {f₁ f₂ : R2 → ℝ}
    (h1 : HalfQuasiContinuous f₁) (h2 : HalfQuasiContinuous f₂) :
    HalfQuasiContinuous (fun x => max (f₁ x) (f₂ x)) := by
  intro ε hε
  have hε8 : 0 < ε / 8 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨O₁, hO₁, hc₁, hcont₁⟩ := h1 (ε / 8) hε8
  obtain ⟨O₂, hO₂, hc₂, hcont₂⟩ := h2 (ε / 8) hε8
  refine ⟨O₁ ∪ O₂, hO₁.union hO₂, ?_, ?_⟩
  · by_cases htop : ε = ⊤
    · subst htop
      exact lt_of_le_of_lt (outerHalfCap_union_le O₁ O₂)
        (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨hc₁.trans_le le_top, hc₂.trans_le le_top⟩))
    · calc outerHalfCap (O₁ ∪ O₂)
          ≤ 4 * (outerHalfCap O₁ + outerHalfCap O₂) := outerHalfCap_union_le O₁ O₂
        _ < 4 * (ε / 8 + ε / 8) := by
            have hadd : outerHalfCap O₁ + outerHalfCap O₂ < ε / 8 + ε / 8 :=
              ENNReal.add_lt_add hc₁ hc₂
            exact ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hadd
        _ = ε := by
            rw [← two_mul, ← mul_assoc, show (4 : ENNReal) * 2 = 8 by norm_num,
              ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  · have hsub1 : (O₁ ∪ O₂)ᶜ ⊆ O₁ᶜ := Set.compl_subset_compl.mpr Set.subset_union_left
    have hsub2 : (O₁ ∪ O₂)ᶜ ⊆ O₂ᶜ := Set.compl_subset_compl.mpr Set.subset_union_right
    exact (hcont₁.mono hsub1).sup (hcont₂.mono hsub2)

/-- Binary subadditivity of `K_qcapENN` (by Beurling–Deny lattice contraction on `max v₁ v₂`). -/
theorem K_qcapENN_union_le (E : ℝ) (S₁ S₂ : Set R2) :
    K_qcapENN E (S₁ ∪ S₂) ≤ K_qcapENN E S₁ + K_qcapENN E S₂ := by
  have hpair : ∀ (v₁ v₂ : R2 → ℝ), FiniteField v₁ → QuasiGeOne S₁ v₁ →
      FiniteField v₂ → QuasiGeOne S₂ v₂ →
      K_qcapENN E (S₁ ∪ S₂) ≤ 2 * U_elENN E v₁ + 2 * U_elENN E v₂ := by
    intro v₁ v₂ hv₁ hq₁ hv₂ hq₂
    let u : R2 → ℝ := fun x => max (v₁ x) (v₂ x)
    have hum : Measurable u := hv₁.1.max hv₂.1
    have hu_lp : MemLp u 4 volume := by
      have hsum_lp : MemLp (fun x => |v₁ x| + |v₂ x|) 4 volume :=
        hv₁.2.1.abs.add hv₂.2.1.abs
      refine hsum_lp.mono' hum.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      rcases le_total (v₁ x) (v₂ x) with h | h
      · rw [show u x = v₂ x from max_eq_right h]; linarith [abs_nonneg (v₁ x)]
      · rw [show u x = v₁ x from max_eq_left h]; linarith [abs_nonneg (v₂ x)]
    have hu_gag_le : gagliardoEnergyENN univ u ≤
        gagliardoEnergyENN univ v₁ + gagliardoEnergyENN univ v₂ := by
      have hm_ker1 : Measurable (fun x : R2 => ∫⁻ y : R2, ENNReal.ofReal ((v₁ x - v₁ y) ^ 2 / ‖x - y‖ ^ 3)) :=
        Measurable.lintegral_prod_right' (ν := (volume : Measure R2))
          ((((hv₁.1.comp measurable_fst).sub (hv₁.1.comp measurable_snd)).pow_const 2 |>.div
            (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal)
      unfold gagliardoEnergyENN
      rw [Measure.restrict_univ, ← lintegral_add_left hm_ker1]
      refine lintegral_mono fun x => ?_
      rw [← lintegral_add_left (by
        exact (((measurable_const.sub hv₁.1).pow_const 2).div
          (((continuous_const.sub continuous_id).norm.pow 3).measurable)).ennreal_ofReal)]
      refine lintegral_mono fun y => ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      -- Elementary Beurling–Deny inequality: (max a₁ a₂ - max b₁ b₂)² ≤ (a₁ - b₁)² + (a₂ - b₂)²
      rcases le_total (v₁ x) (v₂ x) with hx | hx <;> rcases le_total (v₁ y) (v₂ y) with hy | hy
      · dsimp only [u]; rw [max_eq_right hx, max_eq_right hy]; nlinarith [sq_nonneg (v₁ x - v₁ y)]
      · dsimp only [u]; rw [max_eq_right hx, max_eq_left hy]
        have h1 : v₂ x - v₁ y ≤ v₂ x - v₂ y := by linarith
        have h2 : v₁ x - v₁ y ≤ v₂ x - v₁ y := by linarith
        rcases le_total (v₂ x) (v₁ y) with hxy | hxy
        · have : (v₂ x - v₁ y) ^ 2 ≤ (v₁ x - v₁ y) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (v₂ x - v₂ y)]
        · have : (v₂ x - v₁ y) ^ 2 ≤ (v₂ x - v₂ y) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (v₁ x - v₁ y)]
      · dsimp only [u]; rw [max_eq_left hx, max_eq_right hy]
        rcases le_total (v₁ x) (v₂ y) with hxy | hxy
        · have : (v₁ x - v₂ y) ^ 2 ≤ (v₂ x - v₂ y) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (v₁ x - v₁ y)]
        · have : (v₁ x - v₂ y) ^ 2 ≤ (v₁ x - v₁ y) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (v₂ x - v₂ y)]
      · dsimp only [u]; rw [max_eq_left hx, max_eq_left hy]; nlinarith [sq_nonneg (v₂ x - v₂ y)]
    have hu_fin : FiniteField u :=
      ⟨hum, hu_lp, lt_of_le_of_lt hu_gag_le (ENNReal.add_lt_top.mpr ⟨hv₁.2.2, hv₂.2.2⟩)⟩
    obtain ⟨f₁, hf₁v, hf₁q, N₁, hN₁, hf₁ge⟩ := hq₁
    obtain ⟨f₂, hf₂v, hf₂q, N₂, hN₂, hf₂ge⟩ := hq₂
    have hu_q : QuasiGeOne (S₁ ∪ S₂) u := by
      refine ⟨fun x => max (f₁ x) (f₂ x), ?_, halfQuasiContinuous_max hf₁q hf₂q,
        N₁ ∪ N₂, outerHalfCap_union_eq_zero hN₁ hN₂, fun x ⟨hxU, hxN⟩ => ?_⟩
      · filter_upwards [hf₁v, hf₂v] with x h1 h2
        dsimp only [u]; rw [h1, h2]
      · rcases hxU with h1 | h2
        · exact (hf₁ge x ⟨h1, fun hn => hxN (Or.inl hn)⟩).trans (le_max_left _ _)
        · exact (hf₂ge x ⟨h2, fun hn => hxN (Or.inr hn)⟩).trans (le_max_right _ _)
    have hU_le : U_elENN E u ≤ U_elENN E v₁ + U_elENN E v₂ := by
      unfold U_elENN U_gagENN
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hu_gag_le bot_le
    calc K_qcapENN E (S₁ ∪ S₂)
        ≤ 2 * U_elENN E u :=
          mul_le_mul_of_nonneg_left
            (iInf_le_of_le u (iInf_le_of_le hu_fin (iInf_le _ hu_q))) bot_le
      _ ≤ 2 * (U_elENN E v₁ + U_elENN E v₂) := mul_le_mul_of_nonneg_left hU_le bot_le
      _ = 2 * U_elENN E v₁ + 2 * U_elENN E v₂ := mul_add _ _ _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
  have h1 : K_qcapENN E S₁ ≠ ⊤ := fun h => (lt_irrefl (⊤ : ENNReal)) (by simp [h] at htop)
  have h2 : K_qcapENN E S₂ ≠ ⊤ := fun h => (lt_irrefl (⊤ : ENNReal)) (by simp [h] at htop)
  have hε_pos : (0 : ENNReal) < (ε : ENNReal) := ENNReal.coe_pos.mpr hε
  have hε2 : 0 < (ε : ENNReal) / 2 := ENNReal.div_pos hε_pos.ne' (by norm_num)
  have hlt1 : K_qcapENN E S₁ < K_qcapENN E S₁ + (ε : ENNReal) / 2 := ENNReal.lt_add_right h1 hε2.ne'
  have hlt2 : K_qcapENN E S₂ < K_qcapENN E S₂ + (ε : ENNReal) / 2 := ENNReal.lt_add_right h2 hε2.ne'
  have hlt1' : (⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : QuasiGeOne S₁ v), 2 * U_elENN E v) <
      K_qcapENN E S₁ + (ε : ENNReal) / 2 := by
    simpa only [K_qcapENN, ENNReal.mul_iInf_of_ne (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤)] using hlt1
  have hlt2' : (⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : QuasiGeOne S₂ v), 2 * U_elENN E v) <
      K_qcapENN E S₂ + (ε : ENNReal) / 2 := by
    simpa only [K_qcapENN, ENNReal.mul_iInf_of_ne (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤)] using hlt2
  simp only [iInf_lt_iff] at hlt1' hlt2'
  obtain ⟨v₁, hv₁, hq₁, hb₁⟩ := hlt1'
  obtain ⟨v₂, hv₂, hq₂, hb₂⟩ := hlt2'
  calc K_qcapENN E (S₁ ∪ S₂)
      ≤ 2 * U_elENN E v₁ + 2 * U_elENN E v₂ := hpair v₁ v₂ hv₁ hq₁ hv₂ hq₂
    _ ≤ (K_qcapENN E S₁ + (ε : ENNReal) / 2) + (K_qcapENN E S₂ + (ε : ENNReal) / 2) := add_le_add hb₁.le hb₂.le
    _ = K_qcapENN E S₁ + K_qcapENN E S₂ + ((ε : ENNReal) / 2 + (ε : ENNReal) / 2) := by ring
    _ = K_qcapENN E S₁ + K_qcapENN E S₂ + (ε : ENNReal) := by rw [ENNReal.add_halves]

theorem K_qcapENN_empty (E : ℝ) : K_qcapENN E ∅ = 0 := by
  apply le_bot_iff.mp
  unfold K_qcapENN
  have hz : FiniteField (0 : R2 → ℝ) := by
    refine ⟨measurable_const, ?_, ?_⟩
    · exact MemLp.zero
    · simp [gagliardoEnergyENN]
  have hqz : QuasiGeOne ∅ (0 : R2 → ℝ) :=
    ⟨0, EventuallyEq.rfl, Paper.continuous_halfQuasiContinuous continuous_const, ∅, cap_empty,
      fun _ h => absurd h.1 (Set.notMem_empty _)⟩
  have hle : 2 * ⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : QuasiGeOne ∅ v), U_elENN E v ≤
      2 * U_elENN E (0 : R2 → ℝ) :=
    mul_le_mul_of_nonneg_left (iInf_le_of_le 0 (iInf_le_of_le hz (iInf_le _ hqz))) bot_le
  have h0 : U_elENN E (0 : R2 → ℝ) = 0 := by
    simp [U_elENN, U_gagENN, gagliardoEnergyENN]
  rw [h0, mul_zero] at hle
  exact hle

theorem K_qcapENN_biUnion_le {ι : Type*} (E : ℝ) (s : Finset ι) (A : ι → Set R2) :
    K_qcapENN E (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, K_qcapENN E (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [K_qcapENN_empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (K_qcapENN_union_le E (A a) (⋃ i ∈ s, A i)).trans (add_le_add_right ih _)

/-! ### Thomson Variational Lower Bound for `K_varENN` Directly from `CoulombDualEstimate` -/

/-- **Thomson variational stiffness lower bound directly from `CoulombDualEstimate`:**
For any diffuse probability measure $\mu \ll \mathrm{volume}|_\Omega$ of finite positive
Coulomb energy, $K_{\mathrm{var}}(\Omega) \ge \pi E^* / I(\mu)$. -/
theorem thomson_lower_bound_K_varENN {E : ℝ} (hE : 0 < E) (C : CoulombDualEstimate)
    {Ω : Set R2} {μ : Measure R2} [IsProbabilityMeasure μ]
    (habs : μ ≪ volume.restrict Ω) (hfin : planarEnergy μ < ⊤)
    (hI_pos : 0 < (planarEnergy μ).toReal) :
    ENNReal.ofReal (Real.pi * E / (planarEnergy μ).toReal) ≤ K_varENN E Ω := by
  have hac : μ ≪ volume := habs.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  unfold K_varENN
  simp only [ENNReal.mul_iInf_of_ne (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)]
  refine le_iInf fun f => le_iInf fun hfm => le_iInf fun hflp => le_iInf fun hfge => ?_
  by_cases htop : gagliardoEnergyENN univ f = ⊤
  · rw [U_elENN, U_gagENN, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
      ENNReal.mul_top (by norm_num)]
    exact le_top
  have hf_lt : gagliardoEnergyENN univ f < ⊤ := lt_top_iff_ne_top.mpr htop
  obtain ⟨hint, hle⟩ := C μ hac hfin f hfm hflp hf_lt
  have h1_le : (1 : ℝ) ≤ ∫ x, f x ∂μ := by
    have hconst : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂μ := by simp
    rw [hconst]
    exact integral_mono_ae (integrable_const (1 : ℝ)) hint (hfge.filter_mono habs.ae_le)
  have h1_sq : (1 : ℝ) ≤ (∫ x, f x ∂μ) ^ 2 := by nlinarith
  have hbound : Real.pi * E / (planarEnergy μ).toReal ≤ 2 * U_el E f := by
    have hmul := mul_le_mul_of_nonneg_left (h1_sq.trans hle)
      (by positivity : 0 ≤ Real.pi * E / (planarEnergy μ).toReal)
    rw [mul_one] at hmul
    refine hmul.trans ?_
    unfold U_el U_gag U_gagENN
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hI_pos.ne', hpi]
    linarith
  have hfin_U : U_elENN E f ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  have heq_rhs : ENNReal.ofReal (2 * U_el E f) = 2 * U_elENN E f := by
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num]
    change 2 * ENNReal.ofReal (U_elENN E f).toReal = 2 * U_elENN E f
    rw [ENNReal.ofReal_toReal hfin_U]
  rw [← heq_rhs]
  exact ENNReal.ofReal_le_ofReal hbound

/-! ### Strict Quasi-Everywhere Subadditivity for Arbitrary Bounded Measurable Islands -/

theorem K_qcapENN_mono {E : ℝ} {S₁ S₂ : Set R2} (hsub : S₁ ⊆ S₂) :
    K_qcapENN E S₁ ≤ K_qcapENN E S₂ := by
  unfold K_qcapENN
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun hq => ?_
  obtain ⟨f, hfv, hfq, N, hN0, hfge⟩ := hq
  exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le _ ⟨f, hfv, hfq, N, hN0,
    fun x ⟨hx1, hxN⟩ => hfge x ⟨hsub hx1, hxN⟩⟩))

theorem K_qcapENN_ne_top_of_isBounded (Q : QuasiRepresentativeInput) {E : ℝ} (hE : 0 < E)
    {S : Set R2} (hbdd : Bornology.IsBounded S) :
    K_qcapENN E S ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : R2)
  have hsub : S ⊆ Metric.ball (0 : R2) (max R 0 + 1) :=
    hR.trans (Metric.closedBall_subset_ball (by linarith [le_max_left R 0]))
  have hle : K_qcapENN E S ≤ K_varENN E (Metric.ball (0 : R2) (max R 0 + 1)) := by
    rw [← K_qcapENN_eq_K_varENN_of_isOpen Q hE Metric.isOpen_ball]
    exact K_qcapENN_mono hsub
  exact ne_top_of_le_ne_top (K_varENN_ne_top_of_isBounded hE Metric.isBounded_ball) hle

theorem halfQuasiContinuous_add {f₁ f₂ : R2 → ℝ}
    (h1 : HalfQuasiContinuous f₁) (h2 : HalfQuasiContinuous f₂) :
    HalfQuasiContinuous (fun x => f₁ x + f₂ x) := by
  intro ε hε
  have hε8 : 0 < ε / 8 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨O₁, hO₁, hc₁, hcont₁⟩ := h1 (ε / 8) hε8
  obtain ⟨O₂, hO₂, hc₂, hcont₂⟩ := h2 (ε / 8) hε8
  refine ⟨O₁ ∪ O₂, hO₁.union hO₂, ?_, ?_⟩
  · by_cases htop : ε = ⊤
    · subst htop
      exact lt_of_le_of_lt (outerHalfCap_union_le O₁ O₂)
        (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨hc₁.trans_le le_top, hc₂.trans_le le_top⟩))
    · calc outerHalfCap (O₁ ∪ O₂)
          ≤ 4 * (outerHalfCap O₁ + outerHalfCap O₂) := outerHalfCap_union_le O₁ O₂
        _ < 4 * (ε / 8 + ε / 8) :=
            ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) (ENNReal.add_lt_add hc₁ hc₂)
        _ = ε := by
            rw [← two_mul, ← mul_assoc, show (4 : ENNReal) * 2 = 8 by norm_num,
              ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  · exact (hcont₁.mono (Set.compl_subset_compl.mpr Set.subset_union_left)).add
      (hcont₂.mono (Set.compl_subset_compl.mpr Set.subset_union_right))

theorem halfQuasiContinuous_const_mul {f : R2 → ℝ} (c : ℝ) (hf : HalfQuasiContinuous f) :
    HalfQuasiContinuous (fun x => c * f x) := by
  intro ε hε
  obtain ⟨O, hO, hc, hcont⟩ := hf ε hε
  exact ⟨O, hO, hc, continuousOn_const.mul hcont⟩

theorem halfQuasiContinuous_posPart {f : R2 → ℝ} (hf : HalfQuasiContinuous f) :
    HalfQuasiContinuous (fun x => max (f x) 0) :=
  halfQuasiContinuous_max hf (Paper.continuous_halfQuasiContinuous continuous_const)

/-- Minimizing-sequence limit in `HdotHalf` for `K_qcapENN`: any set $S$ with
$0 < K_{\mathrm{qcap}}(S) < \infty$ admits a sequence $v_n$ of `QuasiGeOne S` functions
whose `HdotHalf` classes converge strongly (at geometric rate $2^{-n}$, hence also a.e.!)
to a nonzero $U \in \dot{H}^{1/2}$ satisfying $2 U_{\mathrm{el}}(U) = K_{\mathrm{qcap}}(S)$
and the nonnegative variational inequality $\langle U, W \rangle \ge 0$ for every $W \ge 0$ a.e. -/
private theorem qcap_minimizing_limit {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (Q : QuasiRepresentativeInput)
    {S : Set R2} (hpos : 0 < K_qcapENN E S) (hfin : K_qcapENN E S ≠ ⊤) :
    ∃ (U : HdotHalf) (v : ℕ → R2 → ℝ),
      (∀ n, FiniteField (v n) ∧ QuasiGeOne S (v n)) ∧
      Tendsto (fun n => (2 * U_elENN E (v n)).toReal) atTop (𝓝 (K_qcapENN E S).toReal) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => v n x) atTop (𝓝 (HdotHalf.reprFunc U x))) ∧
      (¬ (∀ᵐ x ∂volume, HdotHalf.toLp4 U x = 0)) ∧
      (∀ W : HdotHalf, (∀ᵐ x ∂volume, 0 ≤ HdotHalf.toLp4 W x) → 0 ≤ inner ℝ U W) := by
  set K_r : ℝ := (K_qcapENN E S).toReal
  have hKr_pos : 0 < K_r := ENNReal.toReal_pos hpos.ne' hfin
  -- Choose v n with 2 U_el(v n) < K_r + (E / 2) * (1 / 16 ^ n)
  have hex : ∀ n : ℕ, ∃ v : R2 → ℝ, FiniteField v ∧ QuasiGeOne S v ∧
      2 * U_elENN E v < K_qcapENN E S + ENNReal.ofReal ((E / 2) * (1 / (16 : ℝ) ^ n)) := by
    intro n
    have hδ : (0 : ENNReal) < ENNReal.ofReal ((E / 2) * (1 / (16 : ℝ) ^ n)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : K_qcapENN E S < K_qcapENN E S + ENNReal.ofReal ((E / 2) * (1 / (16 : ℝ) ^ n)) :=
      ENNReal.lt_add_right hfin hδ.ne'
    have hlt' : (⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : QuasiGeOne S v), 2 * U_elENN E v) <
        K_qcapENN E S + ENNReal.ofReal ((E / 2) * (1 / (16 : ℝ) ^ n)) := by
      simpa only [K_qcapENN, ENNReal.mul_iInf_of_ne (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤)] using hlt
    simp only [iInf_lt_iff] at hlt'
    obtain ⟨v, hv, hq, he⟩ := hlt'
    exact ⟨v, hv, hq, he⟩
  choose v hv_fin hv_q hv_en using hex
  have hV_ex : ∀ n : ℕ, ∃ V : HdotHalf, (HdotHalf.toLp4 V : R2 → ℝ) =ᵐ[volume] v n := fun n =>
    HdotHalf.exists_HdotHalf_of_func (hv_fin n).1 (hv_fin n).2.1 (hv_fin n).2.2
  choose V hV using hV_ex
  -- Exact norm relation: (E / 2) * ‖V n‖² = (2 * U_elENN E (v n)).toReal
  have hV_norm : ∀ n : ℕ, (E / 2) * ‖V n‖ ^ 2 = (2 * U_elENN E (v n)).toReal := fun n => by
    have h1 := HdotHalf.U_el_eq_of_ae_toLp4 hE.le (hV n).symm
    have h2 : (2 * U_elENN E (v n)).toReal = 2 * U_el E (v n) := by
      rw [ENNReal.toReal_mul, show (2 : ENNReal).toReal = 2 by norm_num]; rfl
    linarith
  have hV_ge_K : ∀ n : ℕ, K_r ≤ (E / 2) * ‖V n‖ ^ 2 := fun n => by
    rw [hV_norm n]
    have hle : K_qcapENN E S ≤ 2 * U_elENN E (v n) :=
      mul_le_mul_of_nonneg_left (iInf_le_of_le (v n) (iInf_le_of_le (hv_fin n) (iInf_le _ (hv_q n)))) bot_le
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (Galin.finite_elastic (hv_fin n) E)) hle
  have hV_lt_K : ∀ n : ℕ, (E / 2) * ‖V n‖ ^ 2 < K_r + (E / 2) * (1 / (16 : ℝ) ^ n) := fun n => by
    rw [hV_norm n]
    have hlt := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) (hv_en n)
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hlt
  -- Convexity of QuasiGeOne S ⇒ midpoint energy ≥ K_r ⇒ parallelogram Cauchy bound!
  have hmid_ge : ∀ m n : ℕ, K_r ≤ (E / 2) * ‖((1 / 2 : ℝ)) • (V m + V n)‖ ^ 2 := by
    intro m n
    let w : R2 → ℝ := fun x => (1 / 2 : ℝ) * (v m x + v n x)
    have hwm : Measurable w := measurable_const.mul ((hv_fin m).1.add (hv_fin n).1)
    have hw_ae : w =ᵐ[volume] (HdotHalf.toLp4 (((1 / 2 : ℝ)) • (V m + V n)) : R2 → ℝ) := by
      rw [HdotHalf.toLp4_smul, HdotHalf.toLp4_add]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (HdotHalf.toLp4 (V m) + HdotHalf.toLp4 (V n)),
        Lp.coeFn_add (HdotHalf.toLp4 (V m)) (HdotHalf.toLp4 (V n)), hV m, hV n] with x h1 h2 h3 h4
      dsimp only [w]; rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, h4]
    have hw_fin : FiniteField w :=
      ⟨hwm, ((hv_fin m).2.1.add (hv_fin n).2.1).const_mul (1 / 2),
        HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 hwm hw_ae⟩
    obtain ⟨f₁, hf₁v, hf₁q, N₁, hN₁, hf₁ge⟩ := hv_q m
    obtain ⟨f₂, hf₂v, hf₂q, N₂, hN₂, hf₂ge⟩ := hv_q n
    have hw_q : QuasiGeOne S w := by
      refine ⟨fun x => (1 / 2 : ℝ) * (f₁ x + f₂ x), ?_,
        halfQuasiContinuous_const_mul (1 / 2) (halfQuasiContinuous_add hf₁q hf₂q),
        N₁ ∪ N₂, outerHalfCap_union_eq_zero hN₁ hN₂, fun x ⟨hxS, hxN⟩ => ?_⟩
      · filter_upwards [hf₁v, hf₂v] with x h1 h2; dsimp only [w]; rw [h1, h2]
      · have h1 := hf₁ge x ⟨hxS, fun h => hxN (Or.inl h)⟩
        have h2 := hf₂ge x ⟨hxS, fun h => hxN (Or.inr h)⟩
        linarith
    have hle : K_qcapENN E S ≤ 2 * U_elENN E w :=
      mul_le_mul_of_nonneg_left (iInf_le_of_le w (iInf_le_of_le hw_fin (iInf_le _ hw_q))) bot_le
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (Galin.finite_elastic hw_fin E)) hle
    rw [ENNReal.toReal_mul, show (2 : ENNReal).toReal = 2 by norm_num] at hreal
    have hU := HdotHalf.U_el_eq_of_ae_toLp4 hE.le hw_ae
    change K_r ≤ 2 * U_el E w at hreal
    linarith
  have hdiff_sq : ∀ m n : ℕ, ‖V m - V n‖ ^ 2 ≤ 2 * (1 / (16 : ℝ) ^ m) + 2 * (1 / (16 : ℝ) ^ n) := by
    intro m n
    have hpar : ‖V m + V n‖ ^ 2 + ‖V m - V n‖ ^ 2 = 2 * ‖V m‖ ^ 2 + 2 * ‖V n‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hmsq : ‖((1 / 2 : ℝ)) • (V m + V n)‖ ^ 2 = (1 / 4 : ℝ) * ‖V m + V n‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
    have h1 := hV_lt_K m
    have h2 := hV_lt_K n
    have h3 := hmid_ge m n
    have hE2 : 0 < E / 2 := half_pos hE
    have hprod : (E / 2) * ‖V m - V n‖ ^ 2 ≤ (E / 2) * (2 * (1 / (16 : ℝ) ^ m) + 2 * (1 / (16 : ℝ) ^ n)) := by
      nlinarith [hpar, hmsq]
    exact le_of_mul_le_mul_left hprod hE2
  have hcauchy : CauchySeq V := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hpow : ∀ k : ℕ, N ≤ k → (1 / (16 : ℝ) ^ k) ≤ 1 / ((N : ℝ) + 1) := by
      intro k hk
      have h16 : (N : ℝ) + 1 ≤ (16 : ℝ) ^ k := by
        have hk' : (k : ℝ) + 1 ≤ (16 : ℝ) ^ k := by
          clear hN hk
          induction k with
          | zero => norm_num
          | succ k ih =>
            push_cast
            have : (16 : ℝ) ^ (k + 1) = 16 * (16 : ℝ) ^ k := by ring
            nlinarith [show (1 : ℝ) ≤ (16 : ℝ) ^ k from one_le_pow₀ (by norm_num)]
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      exact one_div_le_one_div_of_le (by positivity) h16
    have hsq : ‖V m - V n‖ ^ 2 < ε ^ 2 := by
      have h1 := hdiff_sq m n
      have h2 := hpow m hm
      have h3 := hpow n hn
      have h4 : 4 / ((N : ℝ) + 1) < ε ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hN_lt : 4 / ε ^ 2 < (N : ℝ) + 1 := lt_trans hN (by linarith)
        rwa [div_lt_iff₀ (sq_pos_of_pos hε), mul_comm] at hN_lt
      have h23 : 2 * (1 / ((N : ℝ) + 1)) + 2 * (1 / ((N : ℝ) + 1)) = 4 / ((N : ℝ) + 1) := by ring
      linarith
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at hlt
  have : CompleteSpace HdotHalf := HdotHalf.completeSpace_HdotHalf D
  obtain ⟨U, hU_tend⟩ := CompleteSpace.complete hcauchy
  -- Strong convergence in HdotHalf gives ‖V n - U‖ ≤ 2 / 4^n (geometric rate in L⁴ ⇒ a.e. convergence!)
  have hrate : ∀ n : ℕ, ‖V n - U‖ ≤ 2 / (4 : ℝ) ^ n := by
    intro n
    have htend : Tendsto (fun m => ‖V n - V m‖ ^ 2) atTop (𝓝 (‖V n - U‖ ^ 2)) :=
      ((continuous_const.sub continuous_id).norm.pow 2).continuousAt.tendsto.comp hU_tend
    have hlim_rhs : Tendsto (fun m => 2 * (1 / (16 : ℝ) ^ n) + 2 * (1 / (16 : ℝ) ^ m))
        atTop (𝓝 (2 * (1 / (16 : ℝ) ^ n))) := by
      have h0 : Tendsto (fun m : ℕ => (1 / (16 : ℝ)) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h0' : Tendsto (fun m : ℕ => 2 * (1 / (16 : ℝ) ^ m)) atTop (𝓝 0) := by
        simpa [one_div_pow] using h0.const_mul 2
      simpa using h0'.const_add (2 * (1 / (16 : ℝ) ^ n))
    have hle_sq : ‖V n - U‖ ^ 2 ≤ 2 * (1 / (16 : ℝ) ^ n) :=
      le_of_tendsto_of_tendsto htend hlim_rhs (Eventually.of_forall fun m => hdiff_sq n m)
    have h4 : (2 / (4 : ℝ) ^ n) ^ 2 = 4 * (1 / (16 : ℝ) ^ n) := by
      have hpow16 : ((4 : ℝ) ^ n) ^ 2 = (16 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [div_pow, one_div, div_eq_mul_inv, hpow16]; norm_num
    have hsq_le : ‖V n - U‖ ^ 2 ≤ (2 / (4 : ℝ) ^ n) ^ 2 := by
      rw [h4]; linarith [show (0 : ℝ) ≤ 1 / (16 : ℝ) ^ n by positivity]
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
  -- Almost-everywhere convergence v n → reprFunc U via Borel-Cantelli on ∑ ‖toLp4 (V n - U)‖_{L⁴} < ∞!
  have hU_ae_tend : ∀ᵐ x ∂volume, Tendsto (fun n => v n x) atTop (𝓝 (HdotHalf.reprFunc U x)) := by
    -- By Deny–Lions: ‖toLp4 (V n - U)‖_{L⁴} ≤ C_sob * ‖V n - U‖ ≤ C_sob * 2 / 4^n
    have hC_sob : ∃ C > 0, ∀ W : HdotHalf, (eLpNorm (HdotHalf.toLp4 W) 4 volume) ≤ ENNReal.ofReal (C * ‖W‖) := by
      refine ⟨Real.sqrt (D.C_DL * (4 * Real.pi)), Real.sqrt_pos.mpr (mul_pos D.C_DL_pos (by positivity)), fun W => ?_⟩
      have hdl := D.deny_lions_L4 (HdotHalf.reprFunc W) (HdotHalf.reprFunc_measurable W) (HdotHalf.reprFunc_memLp W)
      have heq_lp : eLpNorm (HdotHalf.toLp4 W) 4 volume = eLpNorm (HdotHalf.reprFunc W) 4 volume :=
        eLpNorm_congr_ae (HdotHalf.reprFunc_ae_eq W).symm
      rw [heq_lp]
      have hgag_eq : gagliardoEnergyENN univ (HdotHalf.reprFunc W) = ENNReal.ofReal (4 * Real.pi * ‖W‖ ^ 2) := by
        have h1 := HdotHalf.U_el_eq_of_ae_toLp4 zero_le_one (HdotHalf.reprFunc_ae_eq W)
        have h2 : U_el 1 (HdotHalf.reprFunc W) = (1 / (16 * Real.pi)) * (gagliardoEnergyENN univ (HdotHalf.reprFunc W)).toReal := by
          unfold U_el U_gag U_gagENN; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        have hfin_g : gagliardoEnergyENN univ (HdotHalf.reprFunc W) ≠ ⊤ :=
          (HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable W) (HdotHalf.reprFunc_ae_eq W)).ne
        rw [← ENNReal.ofReal_toReal hfin_g]; congr 1
        have h1' : 4 * U_el 1 (HdotHalf.reprFunc W) = ‖W‖ ^ 2 := by linarith
        have h2' : 16 * Real.pi * U_el 1 (HdotHalf.reprFunc W) = (gagliardoEnergyENN univ (HdotHalf.reprFunc W)).toReal := by
          field_simp [Real.pi_ne_zero] at h2 ⊢; linarith
        rw [← h1', ← h2']; ring
      rw [hgag_eq, ← ENNReal.ofReal_mul D.C_DL_pos.le] at hdl
      have hsq_rhs : ENNReal.ofReal (D.C_DL * (4 * Real.pi * ‖W‖ ^ 2)) =
          (ENNReal.ofReal (Real.sqrt (D.C_DL * (4 * Real.pi)) * ‖W‖)) ^ 2 := by
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by have := D.C_DL_pos; positivity)]
        congr 1; ring
      rw [hsq_rhs] at hdl
      have hrp := ENNReal.rpow_le_rpow hdl (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hrp
      exact hrp
    obtain ⟨C, hC_pos, hC⟩ := hC_sob
    -- Show ∑' n, ∫⁻ x, ‖v n x - reprFunc U x‖ₑ ^ 4 < ∞, hence ‖v n x - reprFunc U x‖ₑ ^ 4 → 0 a.e.!
    have hsum_fin : (∑' n : ℕ, ∫⁻ x : R2, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) < ⊤ := by
      have heach : ∀ n : ℕ, (∫⁻ x : R2, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) ≤
          ENNReal.ofReal ((2 * C) ^ 4) * (ENNReal.ofReal (1 / 256)) ^ n := by
        intro n
        have hae_sub : (fun x => v n x - HdotHalf.reprFunc U x) =ᵐ[volume] (HdotHalf.toLp4 (V n - U) : R2 → ℝ) := by
          rw [HdotHalf.toLp4_sub]
          filter_upwards [hV n, HdotHalf.reprFunc_ae_eq U,
            Lp.coeFn_sub (HdotHalf.toLp4 (V n)) (HdotHalf.toLp4 U)] with x h1 h2 h3
          rw [h3, Pi.sub_apply, h1, h2]
        have hlp_eq : (∫⁻ x : R2, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) =
            (eLpNorm (HdotHalf.toLp4 (V n - U)) 4 volume) ^ 4 := by
          have h1 : (∫⁻ x : R2, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) =
              ∫⁻ x : R2, (‖(HdotHalf.toLp4 (V n - U) : R2 → ℝ) x‖ₑ) ^ (4 : ℝ) :=
            lintegral_congr_ae (hae_sub.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
          rw [h1, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _),
            eLpNorm'_eq_lintegral_eNorm]
          simp only [ENNReal.toReal_ofNat, one_div]
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        rw [hlp_eq]
        calc (eLpNorm (HdotHalf.toLp4 (V n - U)) 4 volume) ^ 4
            ≤ (ENNReal.ofReal (C * ‖V n - U‖)) ^ 4 := pow_le_pow_left (hC (V n - U)) 4
          _ ≤ (ENNReal.ofReal (C * (2 / (4 : ℝ) ^ n))) ^ 4 :=
              pow_le_pow_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hrate n) hC_pos.le)) 4
          _ = ENNReal.ofReal ((2 * C) ^ 4) * (ENNReal.ofReal (1 / 256)) ^ n := by
              rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [show C * (2 / (4 : ℝ) ^ n) = (2 * C) / (4 : ℝ) ^ n by ring, div_pow,
                show ((4 : ℝ) ^ n) ^ 4 = (256 : ℝ) ^ n by
                  rw [← pow_mul, mul_comm n 4, pow_mul]; norm_num,
                one_div_pow, div_eq_mul_inv, one_div]
      calc (∑' n : ℕ, ∫⁻ x : R2, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ))
          ≤ ∑' n : ℕ, ENNReal.ofReal ((2 * C) ^ 4) * (ENNReal.ofReal (1 / 256)) ^ n :=
            tsum_le_tsum heach
        _ = ENNReal.ofReal ((2 * C) ^ 4) * ∑' n : ℕ, (ENNReal.ofReal (1 / 256)) ^ n :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal ((2 * C) ^ 4) * (1 - ENNReal.ofReal (1 / 256))⁻¹ := by
            rw [ENNReal.tsum_geometric]
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr ?_)
            have hlt1 : ENNReal.ofReal (1 / 256) < 1 := by
              rw [← ENNReal.ofReal_one]
              exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
            exact tsub_pos_of_lt hlt1
    have hmeas_term : ∀ n : ℕ, Measurable (fun x : R2 => (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) :=
      fun n => (((hv_fin n).1.sub (HdotHalf.reprFunc_measurable U)).eNorm).pow_const (4 : ℝ)
    have hlint_sum : (∫⁻ x : R2, ∑' n : ℕ, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) < ⊤ := by
      have heq_tsum := lintegral_tsum (μ := (volume : Measure R2))
        (f := fun n x => (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ))
        (fun n => (hmeas_term n).aemeasurable)
      rw [heq_tsum]
      exact hsum_fin
    have htsum_meas : Measurable (fun x : R2 => ∑' n : ℕ, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) := by
      have heq : (fun x : R2 => ∑' n : ℕ, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) =
          fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ) := by
        ext x; exact ENNReal.tsum_eq_iSup_nat
      rw [heq]
      exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hmeas_term n
    have hae_fin : ∀ᵐ x ∂volume, (∑' n : ℕ, (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) < ⊤ :=
      ae_lt_top htsum_meas hlint_sum.ne
    filter_upwards [hae_fin] with x hx
    have hto0 : Tendsto (fun n : ℕ => (‖v n x - HdotHalf.reprFunc U x‖ₑ) ^ (4 : ℝ)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε4 : (0 : ENNReal) < ENNReal.ofReal ((ε / 2) ^ 4) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hto0) (ENNReal.ofReal ((ε / 2) ^ 4)) hε4
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hle := hN n hn
    rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    have habs_le : |v n x - HdotHalf.reprFunc U x| ≤ ε / 2 := by
      by_contra hgt; push Not at hgt
      have hpow_lt : (ε / 2) ^ 4 < |v n x - HdotHalf.reprFunc U x| ^ 4 :=
        pow_lt_pow_left₀ hgt (by positivity) (by decide)
      linarith
    linarith
  have hU_norm : (E / 2) * ‖U‖ ^ 2 = K_r := by
    have ht1 : Tendsto (fun n => (E / 2) * ‖V n‖ ^ 2) atTop (𝓝 ((E / 2) * ‖U‖ ^ 2)) :=
      ((continuous_const.mul (continuous_norm.pow 2)).continuousAt.tendsto).comp hU_tend
    have ht2 : Tendsto (fun n => (E / 2) * ‖V n‖ ^ 2) atTop (𝓝 K_r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hV_ge_K (fun n => (hV_lt_K n).le)
      have h0 : Tendsto (fun n : ℕ => (1 / (16 : ℝ)) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h0' : Tendsto (fun n : ℕ => K_r + (E / 2) * (1 / (16 : ℝ) ^ n)) atTop (𝓝 K_r) := by
        simpa [one_div_pow] using (h0.const_mul (E / 2)).const_add K_r
      exact h0'
    exact tendsto_nhds_unique ht1 ht2
  have hU_nz : ¬ (∀ᵐ x ∂volume, HdotHalf.toLp4 U x = 0) := by
    intro h0
    have hnorm0 : ‖U‖ = 0 := by
      have hz : ∀ᵐ x ∂volume, HdotHalf.reprFunc U x = 0 := by
        filter_upwards [HdotHalf.reprFunc_ae_eq U, h0] with x hx h0x; exact hx.trans h0x
      have hgag0 : gagliardoEnergyENN univ (HdotHalf.reprFunc U) = 0 := by
        simp only [gagliardoEnergyENN, Measure.restrict_univ]
        refine le_antisymm ?_ bot_le
        rw [← lintegral_zero (μ := (volume : Measure R2))]
        refine lintegral_mono_ae ?_
        filter_upwards [hz] with x hx
        change (∫⁻ y, ENNReal.ofReal ((HdotHalf.reprFunc U x - HdotHalf.reprFunc U y) ^ 2 / ‖x - y‖ ^ 3)) ≤ 0
        rw [← lintegral_zero (μ := (volume : Measure R2))]
        refine lintegral_mono_ae ?_
        filter_upwards [hz] with y hy; simp [hx, hy]
      have hU0 := HdotHalf.U_el_eq_of_ae_toLp4 hE.le (HdotHalf.reprFunc_ae_eq U)
      have hUe0 : U_el E (HdotHalf.reprFunc U) = 0 := by
        unfold U_el U_gag U_gagENN; rw [hgag0, mul_zero]; simp
      have hsq0 : ‖U‖ ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    rw [hnorm0] at hU_norm
    linarith
  have hvar_nn : ∀ W : HdotHalf, (∀ᵐ x ∂volume, 0 ≤ HdotHalf.toLp4 W x) → 0 ≤ inner ℝ U W := by
    intro W hW_nn
    have hw_fin : FiniteField (HdotHalf.reprFunc W) :=
      ⟨HdotHalf.reprFunc_measurable W, HdotHalf.reprFunc_memLp W,
        HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable W) (HdotHalf.reprFunc_ae_eq W)⟩
    obtain ⟨g, hgw, hgq⟩ := Q (HdotHalf.reprFunc W) hw_fin
    let g_pos : R2 → ℝ := fun x => max (g x) 0
    have hgp_ae : g_pos =ᵐ[volume] HdotHalf.reprFunc W := by
      filter_upwards [hgw, HdotHalf.reprFunc_ae_eq W, hW_nn] with x h1 h2 h3
      dsimp only [g_pos]; rw [h1, max_eq_left (h2.symm ▸ h3)]
    have hgp_q : HalfQuasiContinuous g_pos := halfQuasiContinuous_posPart hgq
    -- For every n and every t > 0, v n + t • reprFunc W is QuasiGeOne S!
    have hge_t : ∀ (n : ℕ) (t : ℝ), 0 < t → K_r ≤ (E / 2) * ‖V n + t • W‖ ^ 2 := by
      intro n t ht
      let z : R2 → ℝ := fun x => v n x + t * HdotHalf.reprFunc W x
      have hzm : Measurable z := (hv_fin n).1.add (measurable_const.mul (HdotHalf.reprFunc_measurable W))
      have hz_ae : z =ᵐ[volume] (HdotHalf.toLp4 (V n + t • W) : R2 → ℝ) := by
        rw [HdotHalf.toLp4_add, HdotHalf.toLp4_smul]
        filter_upwards [Lp.coeFn_add (HdotHalf.toLp4 (V n)) (t • HdotHalf.toLp4 W),
          Lp.coeFn_smul t (HdotHalf.toLp4 W), hV n, HdotHalf.reprFunc_ae_eq W] with x h1 h2 h3 h4
        dsimp only [z]; rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
      have hz_fin : FiniteField z :=
        ⟨hzm, (hv_fin n).2.1.add ((HdotHalf.reprFunc_memLp W).const_mul t),
          HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 hzm hz_ae⟩
      obtain ⟨f_n, hfnv, hfnq, N_n, hNn, hfnge⟩ := hv_q n
      have hz_q : QuasiGeOne S z := by
        refine ⟨fun x => f_n x + t * g_pos x, ?_,
          halfQuasiContinuous_add hfnq (halfQuasiContinuous_const_mul t hgp_q),
          N_n, hNn, fun x hx => ?_⟩
        · filter_upwards [hfnv, hgp_ae] with x h1 h2; dsimp only [z]; rw [h1, h2]
        · have h1 := hfnge x hx
          have h2 : 0 ≤ t * g_pos x := mul_nonneg ht.le (le_max_right _ _)
          linarith
      have hle : K_qcapENN E S ≤ 2 * U_elENN E z :=
        mul_le_mul_of_nonneg_left (iInf_le_of_le z (iInf_le_of_le hz_fin (iInf_le _ hz_q))) bot_le
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (Galin.finite_elastic hz_fin E)) hle
      rw [ENNReal.toReal_mul, show (2 : ENNReal).toReal = 2 by norm_num] at hreal
      have hUz := HdotHalf.U_el_eq_of_ae_toLp4 hE.le hz_ae
      change K_r ≤ 2 * U_el E z at hreal
      linarith
    -- Send n → ∞ for any t > 0: K_r ≤ (E / 2) * ‖U + t • W‖² ⇒ 0 ≤ inner ℝ U W!
    by_contra hneg; push Not at hneg
    set t : ℝ := -(inner ℝ U W) / (‖W‖ ^ 2 + 1)
    have ht : 0 < t := div_pos (neg_pos.mpr hneg) (by positivity)
    have htend : Tendsto (fun n => (E / 2) * ‖V n + t • W‖ ^ 2) atTop (𝓝 ((E / 2) * ‖U + t • W‖ ^ 2)) :=
      ((continuous_const.mul ((continuous_id.add continuous_const).norm.pow 2)).continuousAt.tendsto).comp hU_tend
    have hle_U : K_r ≤ (E / 2) * ‖U + t • W‖ ^ 2 :=
      ge_of_tendsto htend (Eventually.of_forall fun n => hge_t n t ht)
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le, HdotHalf.inner_smul_right_H, mul_pow] at hle_U
    have heq_t : t * (‖W‖ ^ 2 + 1) = -(inner ℝ U W) := div_mul_cancel₀ _ (by positivity)
    have hneg_t : t * (2 * inner ℝ U W + t * ‖W‖ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg ht (by linarith)
    nlinarith [hU_norm, half_pos hE]
  have hEn_tend : Tendsto (fun n => (2 * U_elENN E (v n)).toReal) atTop (𝓝 K_r) := by
    simp_rw [← hV_norm]
    have ht1 : Tendsto (fun n => (E / 2) * ‖V n‖ ^ 2) atTop (𝓝 ((E / 2) * ‖U‖ ^ 2)) :=
      ((continuous_const.mul (continuous_norm.pow 2)).continuousAt.tendsto).comp hU_tend
    rwa [hU_norm] at ht1
  exact ⟨U, v, fun n => ⟨hv_fin n, hv_q n⟩, hEn_tend, hU_ae_tend, hU_nz, hvar_nn⟩

/-- **Strict Subadditivity of Quasi-Everywhere Capacity `K_qcapENN` for Arbitrary Bounded
Measurable Islands (NO `IsOpen` restriction!):**
Proves $K_{\mathrm{qcap}}(\bigcup_k A_k) < \sum_k K_{\mathrm{qcap}}(A_k)$ whenever all $A_k$
are bounded and at least two have strictly positive quasi-everywhere capacity. -/
theorem strict_qcap_union {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (Q : QuasiRepresentativeInput)
    {N : ℕ} (A : Fin N → Set R2) (hbdd : ∀ k, Bornology.IsBounded (A k))
    (i j : Fin N) (hne : i ≠ j)
    (hi : 0 < K_qcapENN E (A i)) (hj : 0 < K_qcapENN E (A j)) :
    K_qcapENN E (⋃ k, A k) < ∑ k : Fin N, K_qcapENN E (A k) := by
  have hfin : ∀ k : Fin N, K_qcapENN E (A k) ≠ ⊤ := fun k =>
    K_qcapENN_ne_top_of_isBounded Q hE (hbdd k)
  obtain ⟨U_i, v_i, hvi, hvi_en, hvi_ae, hUi_nz, hUi_nn⟩ := qcap_minimizing_limit D Q hi (hfin i)
  obtain ⟨U_j, v_j, hvj, hvj_en, hvj_ae, hUj_nz, _⟩ := qcap_minimizing_limit D Q hj (hfin j)
  -- Step 1: Overlap — min(reprFunc U_i, reprFunc U_j) is NOT a.e. zero!
  have hoverlap : volume {x : R2 | min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x) ≠ 0} ≠ 0 := by
    intro h0
    have hz : ∀ᵐ x ∂volume, min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x) = 0 := ae_iff.mpr h0
    have hf : ∀ᵐ x ∂volume, 0 ≤ HdotHalf.toLp4 U_i x ∧ 0 ≤ HdotHalf.toLp4 U_j x ∧
        HdotHalf.toLp4 U_i x * HdotHalf.toLp4 U_j x = 0 := by
      filter_upwards [hz, HdotHalf.reprFunc_ae_eq U_i, HdotHalf.reprFunc_ae_eq U_j] with x hx hui huj
      have hm : min (HdotHalf.toLp4 U_i x) (HdotHalf.toLp4 U_j x) = 0 := by rwa [← hui, ← huj]
      rcases le_total (HdotHalf.toLp4 U_i x) (HdotHalf.toLp4 U_j x) with hab | hba
      · rw [min_eq_left hab] at hm; exact ⟨hm.ge, hm ▸ hab, by simp [hm]⟩
      · rw [min_eq_right hba] at hm; exact ⟨hm ▸ hba, hm.ge, by simp [hm]⟩
    have hinner : 0 ≤ inner ℝ U_i U_j := hUi_nn U_j (hf.mono fun _ hx => hx.2.1)
    let f := fun p : R2 × R2 => inner ℝ (U_i.val p) (U_j.val p)
    have hint : Integrable f gagliardoProdMeasure := L2.integrable_inner U_i.val U_j.val
    have hid : ∀ᵐ p ∂gagliardoProdMeasure,
        -f p = HdotHalf.toLp4 U_i p.1 * HdotHalf.toLp4 U_j p.2 +
               HdotHalf.toLp4 U_i p.2 * HdotHalf.toLp4 U_j p.1 ∧ 0 ≤ -f p := by
      filter_upwards [HdotHalf.diff_eq U_i, HdotHalf.diff_eq U_j,
        ae_gagliardo_of_ae_prod (Measure.quasiMeasurePreserving_fst.ae hf),
        ae_gagliardo_of_ae_prod (Measure.quasiMeasurePreserving_snd.ae hf)] with p hp hq h1 h2
      have heq : -f p = HdotHalf.toLp4 U_i p.1 * HdotHalf.toLp4 U_j p.2 +
          HdotHalf.toLp4 U_i p.2 * HdotHalf.toLp4 U_j p.1 := by
        unfold f; simp only [hp, hq, RCLike.inner_apply, conj_trivial]
        linear_combination -h1.2.2 - h2.2.2
      exact ⟨heq, heq.symm ▸ add_nonneg (mul_nonneg h1.1 h2.2.1) (mul_nonneg h2.1 h1.2.1)⟩
    have hnn : 0 ≤ᵐ[gagliardoProdMeasure] (fun p => -f p) := hid.mono fun _ hp => hp.2
    have hint0 : (∫ p, -f p ∂gagliardoProdMeasure) = 0 := by
      apply le_antisymm _ (integral_nonneg_of_ae hnn)
      rw [integral_neg, neg_nonpos]
      exact (L2.inner_def (𝕜 := ℝ) U_i.val U_j.val) ▸ hinner
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint.neg).mp hint0
    have hcross : ∀ᵐ p ∂gagliardoProdMeasure,
        HdotHalf.toLp4 U_i p.1 * HdotHalf.toLp4 U_j p.2 = 0 := by
      filter_upwards [hid, hae,
        ae_gagliardo_of_ae_prod (Measure.quasiMeasurePreserving_fst.ae hf),
        ae_gagliardo_of_ae_prod (Measure.quasiMeasurePreserving_snd.ae hf)] with p hp hp0 h1 h2
      change -f p = 0 at hp0
      exact le_antisymm (by linarith [hp.1, mul_nonneg h2.1 h1.2.1]) (mul_nonneg h1.1 h2.2.1)
    apply hUi_nz
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_prod_of_ae_gagliardo hcross)] with x hx
    by_contra hne_x
    apply hUj_nz
    filter_upwards [hx] with y hy
    exact (mul_eq_zero.mp hy).resolve_left hne_x
  -- Step 2: 0 < U_elENN E (min U_i U_j)
  have hmin_pos : 0 < U_elENN E (fun x => min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x)) :=
    U_elENN_pos_of_memLp_ne_zero hE
      ((HdotHalf.reprFunc_measurable U_i).min (HdotHalf.reprFunc_measurable U_j))
      (memLp_min_four (HdotHalf.reprFunc_measurable U_i) (HdotHalf.reprFunc_measurable U_j)
        (HdotHalf.reprFunc_memLp U_i) (HdotHalf.reprFunc_memLp U_j))
      hoverlap
  -- Step 3: Fatou on min(v_i n, v_j n) + Beurling–Deny for max/min!
  have hpair_le : ∀ n : ℕ,
      K_qcapENN E (A i ∪ A j) + 2 * U_elENN E (fun x => min (v_i n x) (v_j n x)) ≤
      2 * U_elENN E (v_i n) + 2 * U_elENN E (v_j n) := by
    intro n
    let u_max : R2 → ℝ := fun x => max (v_i n x) (v_j n x)
    have hum : Measurable u_max := (hvi n).1.1.max (hvj n).1.1
    have hu_lp : MemLp u_max 4 volume := memLp_max_four (hvi n).1.1 (hvj n).1.1 (hvi n).1.2.1 (hvj n).1.2.1
    have hbd := U_elENN_beurling_deny E (v_i n) (v_j n) (hvi n).1.1 (hvj n).1.1
    have hu_gag_lt : gagliardoEnergyENN univ u_max < ⊤ := by
      have hU_lt : U_elENN E u_max < ⊤ :=
        lt_of_le_of_lt (le_trans le_self_add hbd)
          (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (Galin.finite_elastic (hvi n).1 E),
            lt_top_iff_ne_top.mpr (Galin.finite_elastic (hvj n).1 E)⟩)
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [U_elENN, U_gagENN, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hU_lt
      exact lt_irrefl ⊤ hU_lt
    have hu_fin : FiniteField u_max := ⟨hum, hu_lp, hu_gag_lt⟩
    obtain ⟨f₁, hf₁v, hf₁q, N₁, hN₁, hf₁ge⟩ := (hvi n).2
    obtain ⟨f₂, hf₂v, hf₂q, N₂, hN₂, hf₂ge⟩ := (hvj n).2
    have hu_q : QuasiGeOne (A i ∪ A j) u_max := by
      refine ⟨fun x => max (f₁ x) (f₂ x), ?_, halfQuasiContinuous_max hf₁q hf₂q,
        N₁ ∪ N₂, outerHalfCap_union_eq_zero hN₁ hN₂, fun x ⟨hxU, hxN⟩ => ?_⟩
      · filter_upwards [hf₁v, hf₂v] with x h1 h2; dsimp only [u_max]; rw [h1, h2]
      · rcases hxU with h1 | h2
        · exact (hf₁ge x ⟨h1, fun h => hxN (Or.inl h)⟩).trans (le_max_left _ _)
        · exact (hf₂ge x ⟨h2, fun h => hxN (Or.inr h)⟩).trans (le_max_right _ _)
    have hK_le : K_qcapENN E (A i ∪ A j) ≤ 2 * U_elENN E u_max :=
      mul_le_mul_of_nonneg_left (iInf_le_of_le u_max (iInf_le_of_le hu_fin (iInf_le _ hu_q))) bot_le
    calc K_qcapENN E (A i ∪ A j) + 2 * U_elENN E (fun x => min (v_i n x) (v_j n x))
        ≤ 2 * U_elENN E u_max + 2 * U_elENN E (fun x => min (v_i n x) (v_j n x)) :=
          add_le_add hK_le le_rfl
      _ = 2 * (U_elENN E u_max + U_elENN E (fun x => min (v_i n x) (v_j n x))) := (mul_add _ _ _).symm
      _ ≤ 2 * (U_elENN E (v_i n) + U_elENN E (v_j n)) := mul_le_mul_of_nonneg_left hbd bot_le
      _ = 2 * U_elENN E (v_i n) + 2 * U_elENN E (v_j n) := mul_add _ _ _
  -- Fatou on gagliardoEnergyENN of min(v_i n, v_j n)
  have hmin_gag_pos : 0 < gagliardoEnergyENN univ (fun x => min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x)) := by
    by_contra hle; push Not at hle
    have h0 : gagliardoEnergyENN univ (fun x => min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x)) = 0 :=
      le_antisymm hle bot_le
    rw [U_elENN, U_gagENN, h0, mul_zero] at hmin_pos
    exact lt_irrefl 0 hmin_pos
  have hfatou_gag : gagliardoEnergyENN univ (fun x => min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x)) ≤
      liminf (fun n => gagliardoEnergyENN univ (fun x => min (v_i n x) (v_j n x))) atTop := by
    unfold gagliardoEnergyENN
    simp only [Measure.restrict_univ]
    have hinner_fatou : ∀ᵐ x ∂volume,
        (∫⁻ y : R2, ENNReal.ofReal
          ((min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x) -
            min (HdotHalf.reprFunc U_i y) (HdotHalf.reprFunc U_j y)) ^ 2 / ‖x - y‖ ^ 3)) ≤
        liminf (fun n => ∫⁻ y : R2, ENNReal.ofReal
          ((min (v_i n x) (v_j n x) - min (v_i n y) (v_j n y)) ^ 2 / ‖x - y‖ ^ 3)) atTop := by
      filter_upwards [hvi_ae, hvj_ae] with x hxi hxj
      calc (∫⁻ y : R2, ENNReal.ofReal
              ((min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x) -
                min (HdotHalf.reprFunc U_i y) (HdotHalf.reprFunc U_j y)) ^ 2 / ‖x - y‖ ^ 3))
          ≤ ∫⁻ y : R2, liminf (fun n => ENNReal.ofReal
              ((min (v_i n x) (v_j n x) - min (v_i n y) (v_j n y)) ^ 2 / ‖x - y‖ ^ 3)) atTop := by
            refine lintegral_mono_ae ?_
            filter_upwards [hvi_ae, hvj_ae] with y hyi hyj
            have htend : Tendsto (fun n => ENNReal.ofReal
                ((min (v_i n x) (v_j n x) - min (v_i n y) (v_j n y)) ^ 2 / ‖x - y‖ ^ 3))
                atTop (𝓝 (ENNReal.ofReal
                  ((min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x) -
                    min (HdotHalf.reprFunc U_i y) (HdotHalf.reprFunc U_j y)) ^ 2 / ‖x - y‖ ^ 3))) :=
              (ENNReal.continuous_ofReal.tendsto _).comp
                ((((hxi.min hxj).sub (hyi.min hyj)).pow 2).div_const (‖x - y‖ ^ 3))
            rw [htend.liminf_eq]
        _ ≤ liminf (fun n => ∫⁻ y : R2, ENNReal.ofReal
              ((min (v_i n x) (v_j n x) - min (v_i n y) (v_j n y)) ^ 2 / ‖x - y‖ ^ 3)) atTop :=
            lintegral_liminf_le fun n =>
              ((((measurable_const.sub ((hvi n).1.1.min (hvj n).1.1)).pow_const 2).div
                (((continuous_const.sub continuous_id).norm.pow 3).measurable)).ennreal_ofReal)
    calc (∫⁻ x : R2, ∫⁻ y : R2, ENNReal.ofReal
            ((min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x) -
              min (HdotHalf.reprFunc U_i y) (HdotHalf.reprFunc U_j y)) ^ 2 / ‖x - y‖ ^ 3))
        ≤ ∫⁻ x : R2, liminf (fun n => ∫⁻ y : R2, ENNReal.ofReal
            ((min (v_i n x) (v_j n x) - min (v_i n y) (v_j n y)) ^ 2 / ‖x - y‖ ^ 3)) atTop :=
          lintegral_mono_ae hinner_fatou
      _ ≤ liminf (fun n => ∫⁻ x : R2, ∫⁻ y : R2, ENNReal.ofReal
            ((min (v_i n x) (v_j n x) - min (v_i n y) (v_j n y)) ^ 2 / ‖x - y‖ ^ 3)) atTop :=
          lintegral_liminf_le fun n =>
            Measurable.lintegral_prod_right' (ν := (volume : Measure R2))
              (((((hvi n).1.1.min (hvj n).1.1 |>.comp measurable_fst).sub
                ((hvi n).1.1.min (hvj n).1.1 |>.comp measurable_snd)).pow_const 2 |>.div
                (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal)
  -- Pick 0 < z₀ < gagliardo(min U_i U_j): eventually z₀ < gagliardo(min v_i n v_j n), so pass to limit!
  have hstrict_pair : K_qcapENN E (A i ∪ A j) < K_qcapENN E (A i) + K_qcapENN E (A j) := by
    obtain ⟨z₀, hz₀_pos, hz₀_lt⟩ : ∃ z₀ : ENNReal, 0 < z₀ ∧
        z₀ < gagliardoEnergyENN univ (fun x => min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x)) := by
      rcases lt_or_eq_of_le (le_top : gagliardoEnergyENN univ (fun x => min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x)) ≤ ⊤) with hlt | htop
      · exact ⟨(gagliardoEnergyENN univ (fun x => min (HdotHalf.reprFunc U_i x) (HdotHalf.reprFunc U_j x))) / 2,
          ENNReal.div_pos hmin_gag_pos.ne' (by norm_num),
          ENNReal.half_lt_self hmin_gag_pos.ne' hlt.ne⟩
      · exact ⟨1, zero_lt_one, htop.symm ▸ ENNReal.one_lt_top⟩
    have hev_gt : ∀ᶠ n in atTop,
        z₀ < gagliardoEnergyENN univ (fun x => min (v_i n x) (v_j n x)) :=
      eventually_lt_of_lt_liminf (lt_of_lt_of_le hz₀_lt hfatou_gag)
    set δ_en : ENNReal := 2 * (ENNReal.ofReal (E / (16 * Real.pi)) * z₀)
    have hδ_pos : 0 < δ_en :=
      ENNReal.mul_pos (by norm_num) (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hz₀_pos.ne').ne'
    have hrhs_tend : Tendsto (fun n => 2 * U_elENN E (v_i n) + 2 * U_elENN E (v_j n))
        atTop (𝓝 (K_qcapENN E (A i) + K_qcapENN E (A j))) := by
      have h1 : Tendsto (fun n => 2 * U_elENN E (v_i n)) atTop (𝓝 (K_qcapENN E (A i))) := by
        have h := (ENNReal.continuous_ofReal.tendsto _).comp hvi_en
        rw [ENNReal.ofReal_toReal (hfin i)] at h
        refine h.congr fun n => ?_
        exact ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) (Galin.finite_elastic (hvi n).1 E))
      have h2 : Tendsto (fun n => 2 * U_elENN E (v_j n)) atTop (𝓝 (K_qcapENN E (A j))) := by
        have h := (ENNReal.continuous_ofReal.tendsto _).comp hvj_en
        rw [ENNReal.ofReal_toReal (hfin j)] at h
        refine h.congr fun n => ?_
        exact ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) (Galin.finite_elastic (hvj n).1 E))
      exact h1.add h2
    have hlim_le : K_qcapENN E (A i ∪ A j) + δ_en ≤ K_qcapENN E (A i) + K_qcapENN E (A j) := by
      refine ge_of_tendsto hrhs_tend ?_
      filter_upwards [hev_gt] with n hn
      have hδ_le : δ_en ≤ 2 * U_elENN E (fun x => min (v_i n x) (v_j n x)) := by
        unfold δ_en U_elENN U_gagENN
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn.le bot_le) bot_le
      exact (add_le_add le_rfl hδ_le).trans (hpair_le n)
    have hKij_fin : K_qcapENN E (A i ∪ A j) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin i, hfin j⟩) (K_qcapENN_union_le E (A i) (A j))
    exact lt_of_lt_of_le (ENNReal.lt_add_right hKij_fin hδ_pos.ne') hlim_le
  -- Step 4: Lift strictness from (A i ∪ A j) to ⋃ k, A k!
  let s_rest : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hcov : (⋃ k : Fin N, A k) = (A i ∪ A j) ∪ (⋃ k ∈ s_rest, A k) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union, s_rest, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · exact Or.inl (Or.inl (hki ▸ hk))
      · by_cases hkj : k = j
        · exact Or.inl (Or.inr (hkj ▸ hk))
        · exact Or.inr ⟨k, ⟨hkj, hki⟩, hk⟩
    · rintro ((h | h) | ⟨k, _, h⟩)
      · exact ⟨i, h⟩
      · exact ⟨j, h⟩
      · exact ⟨k, h⟩
  have hsum_eq : ∑ k : Fin N, K_qcapENN E (A k) =
      (K_qcapENN E (A i) + K_qcapENN E (A j)) + ∑ k ∈ s_rest, K_qcapENN E (A k) := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ (fun k => K_qcapENN E (A k)) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k => K_qcapENN E (A k)) hj_mem,
      ← add_assoc]
  have hrest_fin : (∑ k ∈ s_rest, K_qcapENN E (A k)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => hfin k
  rw [hcov, hsum_eq]
  calc K_qcapENN E ((A i ∪ A j) ∪ ⋃ k ∈ s_rest, A k)
      ≤ K_qcapENN E (A i ∪ A j) + K_qcapENN E (⋃ k ∈ s_rest, A k) := K_qcapENN_union_le E _ _
    _ ≤ K_qcapENN E (A i ∪ A j) + ∑ k ∈ s_rest, K_qcapENN E (A k) :=
        add_le_add le_rfl (K_qcapENN_biUnion_le E s_rest A)
    _ < (K_qcapENN E (A i) + K_qcapENN E (A j)) + ∑ k ∈ s_rest, K_qcapENN E (A k) :=
        ENNReal.add_lt_add_right hrest_fin hstrict_pair

end AdhesionContactLaw
