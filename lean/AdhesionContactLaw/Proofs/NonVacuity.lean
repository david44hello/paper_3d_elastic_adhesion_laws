module

public import AdhesionContactLaw.Paper.Statements

@[expose] public section

open MeasureTheory Set Filter Topology Real AdhesionContactLaw.Paper

namespace AdhesionContactLaw.NonVacuity

/-!
# Non-Vacuity Witnesses

Explicit concrete instantiations demonstrating that the hypotheses of the Stage-2 `A: 0, B: 0`
main theorems are jointly satisfiable on non-degenerate physical objects.
-/

/-- Concrete anisotropic ellipsoid witness for Theorem 3(b): `w = 1`, `R1 = 2`, `R2 = 1`
strictly beats `(3/2) π √2` uniformly over all aspect ratios `g ∈ (0, 1]`. -/
theorem witness_thm_3b_ellipsoid :
    ∃ M : ℝ, M < (3 / 2) * Real.pi * 1 * Real.sqrt (2 * 1) ∧
      ∀ g ∈ Set.Ioc (0 : ℝ) 1, B2_ellipsoid 1 2 1 g ≤ M :=
  (thm_3b_ellipsoid_ceiling (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2)).2.2.2.2.2.2.2.2.2

/-- Concrete Weber–Schafheitlin witness for Theorem 3(b) Step 4: `∫_0^∞ j_2(ρ)^2 dρ = π / 10`. -/
theorem witness_thm_3b_weber_schafheitlin :
    ∫ ρ in Set.Ioi (0 : ℝ), sphericalBesselJ2 ρ ^ 2 = Real.pi / 10 :=
  (thm_3b_ellipsoid_ceiling (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2)).2.2.1

/-- Concrete Landen sphere Gagliardo witness for Theorem 4(a) Step 3: `U_Gag(D_1) / U_rough(D_1) = 1 / 2`. -/
theorem witness_thm_4a_sphere_half :
    ((1 * 1 ^ 5 / (20 * 1 ^ 2)) *
      ∫ t in (0 : ℝ)..1, t * (1 + t) * ellipticE (4 * t / (1 + t) ^ 2)) /
      (4 * 1 * 1 ^ 5 / (45 * 1 ^ 2)) = 1 / 2 :=
  ((thm_4a_gagliardo_floor (by norm_num : (0 : ℝ) < 1) 1 (Ω := Set.univ) (h := fun _ => 0)
    MeasurableSet.univ measurable_const).2.2.2.2.2 1 1 (by norm_num) (by norm_num)).2

/-- Concrete Johnson–Greenwood Jensen witness for Theorem 3(b) Step 0: `g = 1/4`, `s = 1/2`. -/
theorem witness_thm_3b_jensen :
    ((1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * Real.sqrt (1 / 4)) ^ 4 <
      1 - (1 - (1 / 4 : ℝ) ^ 2) * (1 / 2 : ℝ) :=
  ((thm_3b_ellipsoid_ceiling (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2)).1 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2 (by norm_num) (by norm_num) (by norm_num) |>.1

/-- Concrete conical JKR witness for Corollary 1: `E* = 1`, `w = 1`, `tan θ = 1`
attains the global maximum `54 / π`. -/
theorem witness_cor_1_cone :
    let a_opt := 18 / Real.pi
    let F_opt := 54 / Real.pi
    0 < a_opt ∧
      (F_opt + (Real.pi / 2) * 1 * a_opt ^ 2 * 1) ^ 2 = 8 * Real.pi * 1 * 1 * a_opt ^ 3 := by
  have h := (cor_1_conical_jkr (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)).2.2.1
  refine ⟨by positivity, ?_⟩
  simpa using h.2.1

/-- Concrete unconditional annulus capacity witness for Theorem 2(c):
area-normalized annular stiffness `K_tilde_ring 1` is strictly larger at `ρ = 1/2` than at `ρ = 1/4`. -/
theorem witness_thm_2c_annulus_mono :
    K_tilde_ring 1 (1 / 4) < K_tilde_ring 1 (1 / 2) :=
  (thm_2c_annulus_capacity_monotonicity (by norm_num : (0 : ℝ) < 1)).2.2.2.1
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- Concrete finite-thickness layer witness for Theorem 6(b): at `ξ = 1`, `κ = 2`,
both `Phi_fric 1 > 1`, `deriv Phi_fric 1 < 0`, `Phi_bond 2 1 > 1`, and `deriv (Phi_bond 2) 1 < 0`. -/
theorem witness_thm_6b_multipliers :
    1 < Phi_fric 1 ∧ deriv Phi_fric 1 < 0 ∧
    1 < Phi_bond 2 1 ∧ deriv (Phi_bond 2) 1 < 0 :=
  ⟨Phi_fric_gt_one (by norm_num), Phi_fric_deriv_neg (by norm_num),
   Phi_bond_gt_one (by norm_num) (by norm_num), Phi_bond_deriv_neg (by norm_num) (by norm_num)⟩

/-- Concrete Dirac-delta spectral measure witness for Corollary 2:
for `μ = Measure.dirac 2`, `E* = 1`, the spectral-moment sandwich holds with equality. -/
theorem witness_cor_2_monochromatic :
    let μ : Measure ℝ := Measure.dirac 2
    let h_rms := Real.sqrt (spectralMoment μ 0)
    let h'_rms := Real.sqrt (spectralMoment μ 2)
    let κ_Δ := Real.sqrt (spectralMoment μ 4)
    (1 / 4 : ℝ) * (h'_rms ^ 3 / κ_Δ) ≤ (1 / 4 : ℝ) * spectralMoment μ 1 ∧
    (1 / 4 : ℝ) * spectralMoment μ 1 ≤ (1 / 4 : ℝ) * h_rms * h'_rms := by
  have h := cor_2_spectral_moment_sandwich (E_star := 1) (by norm_num) (μ := Measure.dirac 2)
    (by simp)
    (integrable_dirac (by norm_num))
    (integrable_dirac (by norm_num))
    (integrable_dirac (by norm_num))
    (integrable_dirac (by norm_num))
    (by unfold spectralMoment; simp)
    (by unfold spectralMoment; simp)
  exact ⟨h.2.1, h.2.2⟩

/-- Concrete `L⁴(ℝ²)` compactly supported bump witness demonstrating that the `L⁴` admissible
space of `K_varENN`, `E_signorini`, and `E_jkr` is non-empty and excludes zero-energy nonzero
functions: `v(x) = max 0 (min 1 (2 - ‖x‖))` satisfies `v ∈ L⁴(ℝ²)`, `v ≥ 1` on `B(0, 1)`, and
`0 < U_elENN 1 v`. -/
theorem witness_L4_bump_pos_energy :
    let v : R2 → ℝ := fun x => max 0 (min 1 (2 - ‖x‖))
    Measurable v ∧ MemLp v 4 volume ∧
      (∀ x ∈ Metric.ball (0 : R2) 1, 1 ≤ v x) ∧
      0 < U_elENN 1 v := by
  intro v
  have hv_cont : Continuous v := by
    dsimp only [v]; fun_prop
  have hv_m : Measurable v := hv_cont.measurable
  have hv_supp : ∀ x : R2, 2 ≤ ‖x‖ → v x = 0 := by
    intro x hx
    dsimp only [v]
    have h1 : 2 - ‖x‖ ≤ 0 := by linarith
    have h2 : min (1 : ℝ) (2 - ‖x‖) ≤ 0 := le_trans (min_le_right _ _) h1
    exact max_eq_left h2
  have hv_le1 : ∀ x : R2, ‖v x‖ ≤ (Metric.ball (0 : R2) 2).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : R2) 2
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      have hnn : 0 ≤ v x := le_max_left _ _
      have hle : v x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      rw [abs_of_nonneg hnn]; exact hle
    · rw [Set.indicator_of_notMem hx]
      have hge : 2 ≤ ‖x‖ := by
        have h' : ¬dist x 0 < 2 := by simpa [Metric.mem_ball] using hx
        simpa [dist_eq_norm] using not_lt.mp h'
      rw [hv_supp x hge, norm_zero]
  have hs : MeasurableSet (Metric.ball (0 : R2) 2) := Metric.isOpen_ball.measurableSet
  have hind_lp : MemLp ((Metric.ball (0 : R2) 2).indicator (fun _ => (1 : ℝ))) 4 volume :=
    memLp_indicator_const 4 hs.nullMeasurableSet (1 : ℝ)
      (Or.inr (by rw [volume_ball_R2 (0 : R2) (by norm_num)]; exact ENNReal.ofReal_ne_top))
  have hv_lp : MemLp v 4 volume :=
    hind_lp.mono' hv_m.aestronglyMeasurable (Eventually.of_forall hv_le1)
  have hv_ge1 : ∀ x ∈ Metric.ball (0 : R2) 1, 1 ≤ v x := by
    intro x hx
    dsimp only [v]
    have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hmin : min (1 : ℝ) (2 - ‖x‖) = 1 := min_eq_left (by linarith)
    rw [hmin]; norm_num
  have hv_nz : volume {x : R2 | v x ≠ 0} ≠ 0 := by
    have hsub : Metric.ball (0 : R2) 1 ⊆ {x : R2 | v x ≠ 0} := fun x hx =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (hv_ge1 x hx))
    intro h0
    have hb : volume (Metric.ball (0 : R2) 1) = 0 :=
      le_antisymm (le_trans (measure_mono hsub) (le_of_eq h0)) zero_le
    rw [volume_ball_R2 (0 : R2) (by norm_num)] at hb
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < Real.pi * 1 ^ 2))) hb
  exact ⟨hv_m, hv_lp, hv_ge1, U_elENN_pos_of_memLp_ne_zero (by norm_num) hv_m hv_lp hv_nz⟩

/-- Concrete Lebesgue-density witness for Theorem 4(b): the unit disk `Metric.ball 0 1` has
`Tendsto (fun δ => volume (densityCore (Metric.ball 0 1) δ)) (𝓝[>] 0) (𝓝 (volume (Metric.ball 0 1)))`. -/
theorem witness_thm_4b_unit_ball_core :
    Tendsto (fun δ : ℝ => volume (densityCore (Metric.ball (0 : R2) 1) δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (volume (Metric.ball (0 : R2) 1))) :=
  tendsto_volume_densityCore Metric.isOpen_ball.measurableSet

/-- Concrete unit-disk witness for Theorem 5(a) (linked real-space `u = 0, v = 0`):
`Ω = Metric.ball 0 1`, `p = -1`, `σ0 = 1`. -/
theorem witness_thm_5a_unit_disk :
    -(∫ _ in Metric.ball (0 : R2) 1, (-1 : ℝ)) ≤ 1 * (volume (Metric.ball (0 : R2) 1)).toReal := by
  have hfin : volume (Metric.ball (0 : R2) 1) ≠ ⊤ := by
    rw [volume_ball_R2 (0 : R2) (by norm_num)]; exact ENNReal.ofReal_ne_top
  have h0_int : Integrable (fun q : R2 × R2 => ((0 : ℝ) - 0) ^ 2 / ‖q.1 - q.2‖ ^ 3) (volume.prod volume) := by
    simp
  have h := thm_5a_cohesive_envelope (Ω := Metric.ball (0 : R2) 1) (p := fun _ => -1)
    (u := fun _ => 0) (v := fun _ => 0) (h := fun _ => 0) (φ := fun _ => 0)
    (E_star := 1) (w := 1) (σ0 := 1) (d := 0)
    (by norm_num) (by norm_num) (by norm_num)
    Metric.isOpen_ball.measurableSet hfin (integrableOn_const hfin) (by intro _ _; norm_num)
    measurable_const measurable_const h0_int h0_int
  exact h.1

end AdhesionContactLaw.NonVacuity
