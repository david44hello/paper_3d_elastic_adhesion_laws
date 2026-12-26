module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.Theorem1
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

namespace AdhesionContactLaw

/-! ### Theorem 5a — Exact Finite-Range Cohesive Strength–Fracture Envelope & Flaw-Tolerance Scale -/

/-- Real-space $\dot{H}^{1/2}$ Cauchy–Schwarz inequality proved directly from quadratic nonnegativity
of the elastic energy `U_el[u + t v] = U_el[u] + t B_el(u, v) + t^2 U_el[v] ≥ 0` for all `t : ℝ`. -/
lemma abs_B_el_le_two_sqrt {U_u U_v B_uv : ℝ}
    (hUu : 0 ≤ U_u) (hUv : 0 ≤ U_v)
    (hquad : ∀ t : ℝ, 0 ≤ U_u + t * B_uv + t ^ 2 * U_v) :
    |B_uv| ≤ 2 * Real.sqrt (U_u * U_v) := by
  have hdisc : B_uv ^ 2 ≤ 4 * (U_u * U_v) := by
    by_cases hv : U_v = 0
    · subst hv
      have h0 : B_uv = 0 := by
        by_contra hne
        have h := hquad (-(U_u + 1) / B_uv)
        have : (-(U_u + 1) / B_uv) * B_uv = -(U_u + 1) := div_mul_cancel₀ _ hne
        linarith
      simp [h0]
    · have hv_pos : 0 < U_v := lt_of_le_of_ne hUv (Ne.symm hv)
      have h := hquad (-B_uv / (2 * U_v))
      have hmul := mul_nonneg (le_of_lt (show 0 < 4 * U_v by linarith)) h
      have hne : U_v ≠ 0 := ne_of_gt hv_pos
      have halg : 4 * U_v * (U_u + -B_uv / (2 * U_v) * B_uv + (-B_uv / (2 * U_v)) ^ 2 * U_v) =
          4 * (U_u * U_v) - B_uv ^ 2 := by
        field_simp [hne]; ring
      linarith
  have hsq : |B_uv| ^ 2 ≤ (2 * Real.sqrt (U_u * U_v)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hUu hUv)]
    linarith
  nlinarith [abs_nonneg B_uv, Real.sqrt_nonneg (U_u * U_v)]

/-- Exact real-space $\dot{H}^{1/2}(\mathbb{R}^2)$ quadratic energy nonnegativity proved directly
from `U_el` and `B_el` in `Core.lean`: for any `E_star > 0` and fields `u, v` with integrable
Gagliardo kernels on `ℝ² × ℝ²`, `0 ≤ U_el E* u + t * B_el E* u v + t^2 * U_el E* v` for all `t : ℝ`. -/
theorem U_el_B_el_quad_nonneg {E_star : ℝ} (hE : 0 < E_star) {u v : R2 → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    (hu_int : Integrable (fun p : R2 × R2 => (u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume))
    (hv_int : Integrable (fun p : R2 × R2 => (v p.1 - v p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume)) :
    ∀ t : ℝ, 0 ≤ U_el E_star u + t * B_el E_star u v + t ^ 2 * U_el E_star v := by
  intro t
  have hcross_meas : AEStronglyMeasurable
      (fun p : R2 × R2 => ((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) :=
    ((((hu_m.comp measurable_fst).sub (hu_m.comp measurable_snd)).mul
      ((hv_m.comp measurable_fst).sub (hv_m.comp measurable_snd))).div
      (((measurable_fst.sub measurable_snd).norm).pow_const 3)).aestronglyMeasurable
  have hcross_int : Integrable
      (fun p : R2 × R2 => ((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) := by
    refine ((hu_int.add hv_int).const_mul (1 / 2 : ℝ)).mono' hcross_meas ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    dsimp only [Pi.add_apply]
    rw [← add_div, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (pow_nonneg (norm_nonneg _) 3)
    have h1 : |u p.1 - u p.2| * |v p.1 - v p.2| ≤
        (1 / 2 : ℝ) * ((u p.1 - u p.2) ^ 2 + (v p.1 - v p.2) ^ 2) := by
      have hsq : 0 ≤ (|u p.1 - u p.2| - |v p.1 - v p.2|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at hsq
      linarith
    rwa [abs_mul]
  -- Relate U_el to the Bochner integral on R2 × R2
  have hU_eq : ∀ (w : R2 → ℝ), Measurable w →
      Integrable (fun p : R2 × R2 => (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) →
      U_el E_star w = (E_star / (16 * Real.pi)) *
        ∫ p : R2 × R2, (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume) := by
    intro w hw_m hw_int
    unfold U_el U_gag U_gagENN gagliardoEnergyENN
    simp only [Measure.restrict_univ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    have hprod_m : Measurable (fun p : R2 × R2 => ENNReal.ofReal ((w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3)) :=
      ((((hw_m.comp measurable_fst).sub (hw_m.comp measurable_snd)).pow_const 2).div
        (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal
    rw [← lintegral_prod _ hprod_m.aemeasurable]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => by positivity)
      hw_int.aestronglyMeasurable).symm
  have hB_eq : B_el E_star u v = (E_star / (8 * Real.pi)) *
      ∫ p : R2 × R2, ((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume) := by
    unfold B_el
    rw [integral_prod _ hcross_int]
  rw [hU_eq u hu_m hu_int, hU_eq v hv_m hv_int, hB_eq]
  have hnn : 0 ≤ (E_star / (16 * Real.pi)) *
      ∫ p : R2 × R2, ((u p.1 - u p.2) + t * (v p.1 - v p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume) :=
    mul_nonneg (by positivity) (integral_nonneg fun p => by positivity)
  have hexp : ∀ p : R2 × R2,
      ((u p.1 - u p.2) + t * (v p.1 - v p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3 =
      ((u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
        (2 * t) * (((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3)) +
      (t ^ 2) * ((v p.1 - v p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) := by
    intro p; ring
  simp_rw [hexp] at hnn
  have hint12 : Integrable (fun p : R2 × R2 =>
      (u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
        (2 * t) * (((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3)) (volume.prod volume) :=
    hu_int.add (hcross_int.const_mul (2 * t))
  rw [integral_add hint12 (hv_int.const_mul (t ^ 2)),
      integral_add hu_int (hcross_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
  have heq : E_star / (16 * Real.pi) *
        ((∫ p : R2 × R2, (u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume)) +
          2 * t * (∫ p : R2 × R2, (u p.1 - u p.2) * (v p.1 - v p.2) / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume)) +
          t ^ 2 * (∫ p : R2 × R2, (v p.1 - v p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume))) =
      E_star / (16 * Real.pi) *
        (∫ p : R2 × R2, (u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume)) +
      t * (E_star / (8 * Real.pi) *
        (∫ p : R2 × R2, (u p.1 - u p.2) * (v p.1 - v p.2) / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume))) +
      t ^ 2 * (E_star / (16 * Real.pi) *
        (∫ p : R2 × R2, (v p.1 - v p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume))) := by ring
  linarith

/-- **Exact real-space $\dot{H}^{1/2}(\mathbb{R}^2)$ quadratic energy expansion:**
`U_el E_star (fun x => u x + t * v x) = U_el E_star u + t * B_el E_star u v + t ^ 2 * U_el E_star v`
for every `t : ℝ` and finite-Gagliardo measurable fields `u, v : R2 → ℝ`. -/
theorem U_el_add_smul {E_star : ℝ} (hE : 0 < E_star) {u v : R2 → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    (hu_int : Integrable (fun p : R2 × R2 => (u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume))
    (hv_int : Integrable (fun p : R2 × R2 => (v p.1 - v p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume))
    (t : ℝ) :
    U_el E_star (fun x => u x + t * v x) =
      U_el E_star u + t * B_el E_star u v + t ^ 2 * U_el E_star v := by
  have hcross_meas : AEStronglyMeasurable
      (fun p : R2 × R2 => ((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) :=
    ((((hu_m.comp measurable_fst).sub (hu_m.comp measurable_snd)).mul
      ((hv_m.comp measurable_fst).sub (hv_m.comp measurable_snd))).div
      (((measurable_fst.sub measurable_snd).norm).pow_const 3)).aestronglyMeasurable
  have hcross_int : Integrable
      (fun p : R2 × R2 => ((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) := by
    refine ((hu_int.add hv_int).const_mul (1 / 2 : ℝ)).mono' hcross_meas ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    dsimp only [Pi.add_apply]
    rw [← add_div, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (pow_nonneg (norm_nonneg _) 3)
    have h1 : |u p.1 - u p.2| * |v p.1 - v p.2| ≤
        (1 / 2 : ℝ) * ((u p.1 - u p.2) ^ 2 + (v p.1 - v p.2) ^ 2) := by
      have hsq : 0 ≤ (|u p.1 - u p.2| - |v p.1 - v p.2|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at hsq
      linarith
    rwa [abs_mul]
  have hU_eq : ∀ (w : R2 → ℝ), Measurable w →
      Integrable (fun p : R2 × R2 => (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) →
      U_el E_star w = (E_star / (16 * Real.pi)) *
        ∫ p : R2 × R2, (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume) := by
    intro w hw_m hw_int
    unfold U_el U_gag U_gagENN gagliardoEnergyENN
    simp only [Measure.restrict_univ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    have hprod_m : Measurable (fun p : R2 × R2 => ENNReal.ofReal ((w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3)) :=
      ((((hw_m.comp measurable_fst).sub (hw_m.comp measurable_snd)).pow_const 2).div
        (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal
    rw [← lintegral_prod _ hprod_m.aemeasurable]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => by positivity)
      hw_int.aestronglyMeasurable).symm
  have hsum_m : Measurable (fun x => u x + t * v x) := hu_m.add (hv_m.const_mul t)
  have hexp : ∀ p : R2 × R2,
      ((u p.1 + t * v p.1) - (u p.2 + t * v p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3 =
      ((u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
        (2 * t) * (((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3)) +
      (t ^ 2) * ((v p.1 - v p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) := by
    intro p; ring
  have hint12 : Integrable (fun p : R2 × R2 =>
      (u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
        (2 * t) * (((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3)) (volume.prod volume) :=
    hu_int.add (hcross_int.const_mul (2 * t))
  have hsum_int : Integrable (fun p : R2 × R2 =>
      ((u p.1 + t * v p.1) - (u p.2 + t * v p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) := by
    simp_rw [hexp]
    exact hint12.add (hv_int.const_mul (t ^ 2))
  have hB_eq : B_el E_star u v = (E_star / (8 * Real.pi)) *
      ∫ p : R2 × R2, ((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume) := by
    unfold B_el
    rw [integral_prod _ hcross_int]
  rw [hU_eq _ hsum_m hsum_int, hU_eq u hu_m hu_int, hU_eq v hv_m hv_int, hB_eq]
  simp_rw [hexp]
  rw [integral_add hint12 (hv_int.const_mul (t ^ 2)),
      integral_add hu_int (hcross_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul]
  ring

/-- **Theorem 2a (Real-Space Variational $\dot{H}^{1/2}$ Pythagorean Decomposition — ZERO PDE Assumptions!):**
If `u0` is any zero-load minimizer attaining `U_roughENN E* Ω h` (so `u0 + t • vΩ = (d0 + t) - h`
a.e. on `Ω` is admissible for every `t : ℝ` whenever `vΩ = 1` a.e. on `Ω`), then first variation
along `vΩ` **proves** $\dot{H}^{1/2}$-orthogonality `B_el E* u0 vΩ = 0` and the exact Pythagorean
energy decomposition `U_el E* (u0 - (F_pull / K) • vΩ) = U_el E* u0 + F_pull ^ 2 / (2 * K)`! -/
theorem theorem_2a_pythagoras_variational {E_star : ℝ} (hE : 0 < E_star)
    {Ω : Set R2} {h u0 vΩ : R2 → ℝ} {d0 : ℝ}
    (hu0_m : Measurable u0) (hv_m : Measurable vΩ)
    (hu0_int : Integrable (fun p : R2 × R2 => (u0 p.1 - u0 p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume))
    (hv_int : Integrable (fun p : R2 × R2 => (vΩ p.1 - vΩ p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume))
    (hu0_bc : ∀ᵐ x ∂(volume.restrict Ω), u0 x = d0 - h x)
    (hv_bc : ∀ᵐ x ∂(volume.restrict Ω), vΩ x = 1)
    (hu0_min : U_roughENN E_star Ω h = U_elENN E_star u0)
    (hK_pos : 0 < 2 * U_el E_star vΩ) :
    let K := 2 * U_el E_star vΩ
    B_el E_star u0 vΩ = 0 ∧
    (∀ F_pull : ℝ,
      U_el E_star (fun x => u0 x - (F_pull / K) * vΩ x) =
        U_el E_star u0 + F_pull ^ 2 / (2 * K)) := by
  intro K
  have hfin_u0 : U_elENN E_star u0 ≠ ⊤ := by
    unfold U_elENN U_gagENN gagliardoEnergyENN
    simp only [Measure.restrict_univ]
    have hprod_m : Measurable (fun p : R2 × R2 => ENNReal.ofReal ((u0 p.1 - u0 p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3)) :=
      ((((hu0_m.comp measurable_fst).sub (hu0_m.comp measurable_snd)).pow_const 2).div
        (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal
    rw [← lintegral_prod _ hprod_m.aemeasurable]
    have hlt : (∫⁻ p : R2 × R2, ENNReal.ofReal ((u0 p.1 - u0 p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) ∂(volume.prod volume)) < ⊤ := by
      have heq := (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => by positivity)
        hu0_int.aestronglyMeasurable).symm
      have hfin := hu0_int.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      have hcongr : (∫⁻ p : R2 × R2, ENNReal.ofReal ((u0 p.1 - u0 p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) ∂(volume.prod volume)) =
          ∫⁻ p : R2 × R2, ‖(u0 p.1 - u0 p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3‖ₑ ∂(volume.prod volume) :=
        lintegral_congr (fun p => (Real.eNorm_eq_ofReal (by positivity)).symm)
      rwa [hcongr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hlt)
  have hquad_ge : ∀ t : ℝ, 0 ≤ t * B_el E_star u0 vΩ + t ^ 2 * U_el E_star vΩ := by
    intro t
    have hsum_m : Measurable (fun x => u0 x + t * vΩ x) := hu0_m.add (hv_m.const_mul t)
    have hsum_bc : ∀ᵐ x ∂(volume.restrict Ω), u0 x + t * vΩ x = (d0 + t) - h x := by
      filter_upwards [hu0_bc, hv_bc] with x hx1 hx2
      rw [hx1, hx2]; ring
    have hle_enn : U_elENN E_star u0 ≤ U_elENN E_star (fun x => u0 x + t * vΩ x) := by
      rw [← hu0_min]
      exact le_trans (iInf_le _ (d0 + t)) (le_trans (iInf_le _ (fun x => u0 x + t * vΩ x))
        (le_trans (iInf_le _ hsum_m) (iInf_le _ hsum_bc)))
    have hfin_sum : U_elENN E_star (fun x => u0 x + t * vΩ x) ≠ ⊤ := by
      -- Follows from U_el_add_smul proof (sum kernel is integrable)!
      have hcross_meas : AEStronglyMeasurable
          (fun p : R2 × R2 => ((u0 p.1 - u0 p.2) * (vΩ p.1 - vΩ p.2)) / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) :=
        ((((hu0_m.comp measurable_fst).sub (hu0_m.comp measurable_snd)).mul
          ((hv_m.comp measurable_fst).sub (hv_m.comp measurable_snd))).div
          (((measurable_fst.sub measurable_snd).norm).pow_const 3)).aestronglyMeasurable
      have hcross_int : Integrable
          (fun p : R2 × R2 => ((u0 p.1 - u0 p.2) * (vΩ p.1 - vΩ p.2)) / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) := by
        refine ((hu0_int.add hv_int).const_mul (1 / 2 : ℝ)).mono' hcross_meas ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
        dsimp only [Pi.add_apply]; rw [← add_div, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (pow_nonneg (norm_nonneg _) 3)
        have hsq : 0 ≤ (|u0 p.1 - u0 p.2| - |vΩ p.1 - vΩ p.2|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs] at hsq
        rw [abs_mul]; linarith
      have hexp : ∀ p : R2 × R2,
          ((u0 p.1 + t * vΩ p.1) - (u0 p.2 + t * vΩ p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3 =
          ((u0 p.1 - u0 p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
            (2 * t) * (((u0 p.1 - u0 p.2) * (vΩ p.1 - vΩ p.2)) / ‖p.1 - p.2‖ ^ 3)) +
          (t ^ 2) * ((vΩ p.1 - vΩ p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) := fun p => by ring
      have hsum_int : Integrable (fun p : R2 × R2 =>
          ((u0 p.1 + t * vΩ p.1) - (u0 p.2 + t * vΩ p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) := by
        simp_rw [hexp]; exact (hu0_int.add (hcross_int.const_mul (2 * t))).add (hv_int.const_mul (t ^ 2))
      unfold U_elENN U_gagENN gagliardoEnergyENN; simp only [Measure.restrict_univ]
      have hprod_m : Measurable (fun p : R2 × R2 =>
          ENNReal.ofReal (((u0 p.1 + t * vΩ p.1) - (u0 p.2 + t * vΩ p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3)) :=
        ((((hsum_m.comp measurable_fst).sub (hsum_m.comp measurable_snd)).pow_const 2).div
          (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal
      rw [← lintegral_prod _ hprod_m.aemeasurable]
      have hfin := hsum_int.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      have hcongr : (∫⁻ p : R2 × R2,
          ENNReal.ofReal (((u0 p.1 + t * vΩ p.1) - (u0 p.2 + t * vΩ p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3) ∂(volume.prod volume)) =
          ∫⁻ p : R2 × R2, ‖((u0 p.1 + t * vΩ p.1) - (u0 p.2 + t * vΩ p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3‖ₑ ∂(volume.prod volume) :=
        lintegral_congr (fun p => (Real.eNorm_eq_ofReal (by positivity)).symm)
      rw [hcongr]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hfin)
    have hle_real : U_el E_star u0 ≤ U_el E_star (fun x => u0 x + t * vΩ x) :=
      ENNReal.toReal_mono hfin_sum hle_enn
    rw [U_el_add_smul hE hu0_m hv_m hu0_int hv_int t] at hle_real
    linarith
  have horth : B_el E_star u0 vΩ = 0 := by
    have hUv_pos : 0 < U_el E_star vΩ := by linarith
    have h := hquad_ge (-B_el E_star u0 vΩ / (2 * U_el E_star vΩ))
    have hmul := mul_nonneg (show 0 ≤ 4 * U_el E_star vΩ by linarith) h
    have halg : 4 * U_el E_star vΩ *
        (-B_el E_star u0 vΩ / (2 * U_el E_star vΩ) * B_el E_star u0 vΩ +
          (-B_el E_star u0 vΩ / (2 * U_el E_star vΩ)) ^ 2 * U_el E_star vΩ) =
        -(B_el E_star u0 vΩ) ^ 2 := by
      field_simp [ne_of_gt hUv_pos]; ring
    have hsq0 : B_el E_star u0 vΩ ^ 2 ≤ 0 := by linarith
    nlinarith [sq_nonneg (B_el E_star u0 vΩ)]
  refine ⟨horth, ?_⟩
  intro F_pull
  have hrew : (fun x => u0 x - (F_pull / K) * vΩ x) = (fun x => u0 x + (-(F_pull / K)) * vΩ x) := by
    ext x; ring
  rw [hrew, U_el_add_smul hE hu0_m hv_m hu0_int hv_int (-(F_pull / K)), horth, mul_zero, add_zero]
  have hKne : K ≠ 0 := ne_of_gt hK_pos
  have hUv : U_el E_star vΩ = K / 2 := by dsimp only [K]; ring
  rw [hUv]
  field_simp [hKne]

/-- **Theorem 5a (Exact Finite-Range Cohesive Strength–Fracture Envelope & Flaw-Tolerance Scale):**
1. Pointwise strength ceiling: if `-p(x) ≤ σ0` on `Ω` with `p ∈ L¹(Ω)`, then `F_pull ≤ σ0 * A`.
2. Thermodynamically bound finite-range envelope: if additionally `U_el ≤ w * A` (from `Π ≤ 0`)
   and `F_pull = -B_el(u, v_Ω)` with `K = 2 U_el[v_Ω]`, then `F_pull ≤ min (σ0 * A) (√(2 w K A))`.
3. Thermodynamic equilibrium crossover on a circular disk `D_a`:
   `σ0 * (π a^2) = √(2 w (2 E* a) (π a^2)) ↔ a = 4 E* w / (π σ0^2)`.
4. Sharp-crack Gao–Yao flaw-tolerance crossover on a circular disk `D_a`:
   `σ0 * (π a^2) = √(8 π E* w a^3) ↔ a = 8 E* w / (π σ0^2)`. -/
theorem theorem_5a_envelope {Ω : Set R2} {p : R2 → ℝ} {E_star w σ0 K U_u B_uv : ℝ}
    (hE : 0 < E_star) (hw : 0 < w) (hσ : 0 < σ0)
    (hK : 0 ≤ K) (hUu : 0 ≤ U_u)
    (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤)
    (hp_int : IntegrableOn p Ω volume)
    (hp_le : ∀ x ∈ Ω, -p x ≤ σ0) :
    let A := (volume Ω).toReal
    let F_pull := -(∫ x in Ω, p x)
    F_pull ≤ σ0 * A ∧
    (U_u ≤ w * A → F_pull = -B_uv →
      (∀ t : ℝ, 0 ≤ U_u + t * B_uv + t ^ 2 * (K / 2)) →
      F_pull ≤ min (σ0 * A) (Real.sqrt (2 * w * K * A))) ∧
    (∀ a : ℝ, 0 < a →
      (σ0 * (Real.pi * a ^ 2) = Real.sqrt (2 * w * (2 * E_star * a) * (Real.pi * a ^ 2)) ↔
        a = 4 * E_star * w / (Real.pi * σ0 ^ 2))) ∧
    (∀ a : ℝ, 0 < a →
      (σ0 * (Real.pi * a ^ 2) = F_Kendall E_star w a ↔
        a = 8 * E_star * w / (Real.pi * σ0 ^ 2))) := by
  intro A F_pull
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have h1 : F_pull ≤ σ0 * A := by
    dsimp only [F_pull, A]
    rw [← integral_neg]
    have hconst : IntegrableOn (fun _ : R2 => σ0) Ω volume :=
      integrableOn_const hΩ_fin
    calc
      ∫ x in Ω, -p x ≤ ∫ _ in Ω, σ0 :=
        setIntegral_mono_on hp_int.neg hconst hΩ_meas hp_le
      _ = σ0 * (volume Ω).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro hUle hF hquad
    refine le_min h1 ?_
    have hcs := abs_B_el_le_two_sqrt hUu (by linarith : 0 ≤ K / 2) hquad
    have hF_le_cs : F_pull ≤ 2 * Real.sqrt (U_u * (K / 2)) := by
      rw [hF]
      exact le_trans (neg_le_abs B_uv) hcs
    have h2 : 2 * Real.sqrt (U_u * (K / 2)) = Real.sqrt (2 * K * U_u) := by
      have hsq2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm
      conv_lhs => arg 1; rw [hsq2]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [h2] at hF_le_cs
    have hmon : 2 * K * U_u ≤ 2 * w * K * A := by nlinarith
    exact le_trans hF_le_cs (Real.sqrt_le_sqrt hmon)
  · intro a ha
    have hpi : 0 < Real.pi := Real.pi_pos
    have hane : a ≠ 0 := ne_of_gt ha
    have hpine : Real.pi ≠ 0 := ne_of_gt hpi
    have hσne : σ0 ≠ 0 := ne_of_gt hσ
    constructor
    · intro heq
      have hsq := congrArg (fun x => x ^ 2) heq
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hfac : (Real.pi * a ^ 3) * (Real.pi * σ0 ^ 2 * a - 4 * E_star * w) = 0 := by
        linarith [show (σ0 * (Real.pi * a ^ 2)) ^ 2 - 2 * w * (2 * E_star * a) * (Real.pi * a ^ 2) =
          (Real.pi * a ^ 3) * (Real.pi * σ0 ^ 2 * a - 4 * E_star * w) by ring]
      have hzero : Real.pi * σ0 ^ 2 * a - 4 * E_star * w = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (by positivity)
      rw [eq_div_iff (by positivity : Real.pi * σ0 ^ 2 ≠ 0)]
      linarith
    · intro ha_eq
      rw [← Real.sqrt_sq (by positivity : 0 ≤ σ0 * (Real.pi * a ^ 2))]
      congr 1
      rw [ha_eq]
      field_simp [hpine, hσne]
      ring
  · intro a ha
    unfold F_Kendall
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpine : Real.pi ≠ 0 := ne_of_gt hpi
    have hσne : σ0 ≠ 0 := ne_of_gt hσ
    constructor
    · intro heq
      have hsq := congrArg (fun x => x ^ 2) heq
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hfac : (Real.pi * a ^ 3) * (Real.pi * σ0 ^ 2 * a - 8 * E_star * w) = 0 := by
        linarith [show (σ0 * (Real.pi * a ^ 2)) ^ 2 - 8 * Real.pi * E_star * w * a ^ 3 =
          (Real.pi * a ^ 3) * (Real.pi * σ0 ^ 2 * a - 8 * E_star * w) by ring]
      have hzero : Real.pi * σ0 ^ 2 * a - 8 * E_star * w = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (by positivity)
      rw [eq_div_iff (by positivity : Real.pi * σ0 ^ 2 ≠ 0)]
      linarith
    · intro ha_eq
      rw [← Real.sqrt_sq (by positivity : 0 ≤ σ0 * (Real.pi * a ^ 2))]
      congr 1
      rw [ha_eq]
      field_simp [hpine, hσne]

/-- **Theorem 5a (Linked Real-Space Cohesive Strength–Fracture Envelope, ZERO untied `K, U_u, B_uv`):**
Ties `U_u := U_el E* u`, `B_uv := B_el E* u v`, and `K := 2 * U_el E* v` directly to the real-space
displacement fields `u, v : R2 → ℝ` in `Core.lean`! -/
theorem theorem_5a_envelope_real {Ω : Set R2} {p u v : R2 → ℝ} {E_star w σ0 : ℝ}
    (hE : 0 < E_star) (hw : 0 < w) (hσ : 0 < σ0)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hp_int : IntegrableOn p Ω volume) (hp_le : ∀ x ∈ Ω, -p x ≤ σ0)
    (hu_m : Measurable u) (hv_m : Measurable v)
    (hu_int : Integrable (fun q : R2 × R2 => (u q.1 - u q.2) ^ 2 / ‖q.1 - q.2‖ ^ 3) (volume.prod volume))
    (hv_int : Integrable (fun q : R2 × R2 => (v q.1 - v q.2) ^ 2 / ‖q.1 - q.2‖ ^ 3) (volume.prod volume)) :
    let A := (volume Ω).toReal
    let F_pull := -(∫ x in Ω, p x)
    let K := 2 * U_el E_star v
    F_pull ≤ σ0 * A ∧
    (U_el E_star u ≤ w * A → F_pull = -B_el E_star u v →
      F_pull ≤ min (σ0 * A) (Real.sqrt (2 * w * K * A))) ∧
    (∀ a : ℝ, 0 < a →
      (σ0 * (Real.pi * a ^ 2) = Real.sqrt (2 * w * (2 * E_star * a) * (Real.pi * a ^ 2)) ↔
        a = 4 * E_star * w / (Real.pi * σ0 ^ 2))) ∧
    (∀ a : ℝ, 0 < a →
      (σ0 * (Real.pi * a ^ 2) = F_Kendall E_star w a ↔
        a = 8 * E_star * w / (Real.pi * σ0 ^ 2))) := by
  intro A F_pull K
  have hUu_nn : 0 ≤ U_el E_star u := ENNReal.toReal_nonneg
  have hUv_nn : 0 ≤ U_el E_star v := ENNReal.toReal_nonneg
  have hK_nn : 0 ≤ K := by dsimp only [K]; linarith
  have hbase := theorem_5a_envelope hE hw hσ hK_nn hUu_nn hΩ_meas hΩ_fin hp_int hp_le
    (B_uv := B_el E_star u v)
  refine ⟨hbase.1, ?_, hbase.2.2.1, hbase.2.2.2⟩
  intro hUle hF
  apply hbase.2.1 hUle hF
  intro t
  have hq := U_el_B_el_quad_nonneg hE hu_m hv_m hu_int hv_int t
  have hK2 : K / 2 = U_el E_star v := by dsimp only [K]; ring
  rwa [hK2]

/-! ### Theorem 5b — Exact Rigid/DMT Ceiling for Ellipsoids & All-μ_T Cohesive Virial Balance -/

/-- Exact 2D radial integral on `R2` via polar coordinates:
for any radial function `g : ℝ → ℝ` (applied to `‖y‖^2`),
`∫ y : R2, g (‖y‖ ^ 2) = π * ∫ s in Ioi (0 : ℝ), g s`. -/
lemma integral_radial_sq_R2 (g : ℝ → ℝ) :
    ∫ y : R2, g (‖y‖ ^ 2) = Real.pi * ∫ s in Set.Ioi (0 : ℝ), g s := by
  -- Map R2 → ℝ × ℝ via measurable volume-preserving equivalence
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume := by
    have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    have h2 := volume_preserving_finTwoArrow ℝ
    exact h2.comp h1
  have hnorm : ∀ y : R2, ‖y‖ ^ 2 = (e y).1 ^ 2 + (e y).2 ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, e, Real.norm_eq_abs, sq_abs]
  have hstep1 : ∫ y : R2, g (‖y‖ ^ 2) = ∫ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) := by
    simp_rw [hnorm]
    exact he_mp.integral_comp' (g := fun p : ℝ × ℝ => g (p.1 ^ 2 + p.2 ^ 2))
  rw [hstep1]
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ => g (p.1 ^ 2 + p.2 ^ 2))]
  have hpol : ∀ p : ℝ × ℝ, p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
      p.1 * g (p.1 ^ 2) := by
    intro p
    simp only [polarCoord_symm_apply, smul_eq_mul]
    congr 2
    calc
      (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simp_rw [hpol]
  -- Evaluate product integral over Ioi 0 × Ioo (-π) π
  rw [polarCoord_target, Measure.volume_eq_prod]
  have hprod_mul : (∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 * g (p.1 ^ 2) ∂(volume.prod volume)) =
      (∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2)) * (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    have h1 : (fun p : ℝ × ℝ => p.1 * g (p.1 ^ 2)) = (fun p : ℝ × ℝ => (p.1 * g (p.1 ^ 2)) * (1 : ℝ)) := by
      ext p; ring
    rw [h1]
    exact setIntegral_prod_mul (f := fun r : ℝ => r * g (r ^ 2)) (g := fun _ : ℝ => (1 : ℝ)) _ _
  rw [hprod_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
  have hlen : (ENNReal.ofReal (Real.pi - -Real.pi)).toReal = 2 * Real.pi := by
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  rw [hlen]
  -- Change of variables s = r^2 on Ioi 0: ∫_{r > 0} (2 r) * g(r^2) dr = ∫_{s > 0} g(s) ds
  have hsub : ∫ r in Set.Ioi (0 : ℝ), (2 * r) * g (r ^ 2) = ∫ s in Set.Ioi (0 : ℝ), g s := by
    have himg : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨r, hr, rfl⟩; positivity
      · intro hy; exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt (le_of_lt hy)⟩
    have hinj : Set.InjOn (fun r : ℝ => r ^ 2) (Set.Ioi (0 : ℝ)) := by
      intro x hx y hy hxy
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      nlinarith
    have hd : ∀ r : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      intro r; simpa [pow_one] using hasDerivAt_pow 2 r
    have h := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
      (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r)
      measurableSet_Ioi
      (fun r _ => (hd r).hasDerivWithinAt)
      hinj g
    rw [himg] at h
    rw [h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    dsimp only
    rw [abs_of_pos (by linarith : 0 < 2 * r), smul_eq_mul]
  have hfactor : (∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2)) * (2 * Real.pi) =
      Real.pi * ∫ r in Set.Ioi (0 : ℝ), (2 * r) * g (r ^ 2) := by
    have : ∫ r in Set.Ioi (0 : ℝ), (2 * r) * g (r ^ 2) =
        2 * ∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2) := by
      rw [← integral_const_mul]
      congr 1; ext r; ring
    rw [this]; ring
  rw [hfactor, hsub]

/-- **Theorem 5b(i) (Exact Rigid / DMT Pull-Off Ceiling for 3D Ellipsoids, arbitrary smooth $\phi$):**
For an ellipsoid $h(x, y) = \frac{x^2}{2 R_1} + \frac{y^2}{2 R_2}$ ($R_1, R_2 > 0$, $R_e = \sqrt{R_1 R_2}$)
and any $C^1$ cohesive potential $\phi$ with $\lim_{g\to+\infty} \phi(g) = 0$ and $\inf \phi = -w$,
$$\int_{\mathbb{R}^2} \phi'(h(\mathbf{x}) - d)\,d^2\mathbf{x} = 2\pi R_e \big(-\phi(-d)\big) \le 2\pi w R_e,$$
attained with exact equality at $-d = g_{\min}$ where $\phi(g_{\min}) = -w$. -/
theorem theorem_5b_dmt_ellipsoid {r1 r2 d w : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    {φ : ℝ → ℝ}
    (hφ_diff : ∀ s : ℝ, 0 ≤ s → HasDerivAt φ (deriv φ (s - d)) (s - d))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hφ_int : IntegrableOn (fun s : ℝ => deriv φ (s - d)) (Set.Ioi (0 : ℝ)) volume)
    (hφ_int_prod : Integrable (fun p : ℝ × ℝ => deriv φ (p.1 ^ 2 / (2 * r1) + p.2 ^ 2 / (2 * r2) - d))
      (volume.prod volume))
    (hφ_lower : ∀ g : ℝ, -w ≤ φ g) :
    ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) =
      2 * Real.pi * Real.sqrt (r1 * r2) * (-φ (-d)) ∧
    2 * Real.pi * Real.sqrt (r1 * r2) * (-φ (-d)) ≤ 2 * Real.pi * w * Real.sqrt (r1 * r2) ∧
    (∀ g_min : ℝ, φ g_min = -w → -d = g_min →
      ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) = 2 * Real.pi * w * Real.sqrt (r1 * r2)) := by
  -- Easier: use the measurable equiv R2 ≃ᵐ ℝ × ℝ and scale each coordinate!
  let e : R2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hstep1 : ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) =
      ∫ p : ℝ × ℝ, deriv φ (p.1 ^ 2 / (2 * r1) + p.2 ^ 2 / (2 * r2) - d) := by
    have heq : ∀ x : R2, ellipsoidProfile r1 r2 x = (e x).1 ^ 2 / (2 * r1) + (e x).2 ^ 2 / (2 * r2) := by
      intro x; rfl
    simp_rw [heq]
    exact he_mp.integral_comp' (g := fun p : ℝ × ℝ => deriv φ (p.1 ^ 2 / (2 * r1) + p.2 ^ 2 / (2 * r2) - d))
  -- Scale p.1 = √(2 r1) u and p.2 = √(2 r2) v
  set s1 := Real.sqrt (2 * r1)
  set s2 := Real.sqrt (2 * r2)
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr (by positivity)
  -- Derive isotropic 2D integrability directly from hφ_int_prod via coordinate rescaling!
  have hφ_int_iso : Integrable (fun q : ℝ × ℝ => deriv φ (q.1 ^ 2 + q.2 ^ 2 - d))
      (volume.prod volume) := by
    let e1 : ℝ ≃ᵐ ℝ := Homeomorph.toMeasurableEquiv (Homeomorph.mulLeft₀ s1 (ne_of_gt hs1))
    let e2 : ℝ ≃ᵐ ℝ := Homeomorph.toMeasurableEquiv (Homeomorph.mulLeft₀ s2 (ne_of_gt hs2))
    let es : ℝ × ℝ ≃ᵐ ℝ × ℝ := e1.prodCongr e2
    have hmap1 : Measure.map e1 (volume : Measure ℝ) = ENNReal.ofReal s1⁻¹ • volume := by
      ext s hs
      rw [Measure.map_apply e1.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hpre : e1 ⁻¹' s = s1⁻¹ • s := by
        ext x; simp only [Set.mem_preimage, Set.mem_smul_set]
        change s1 * x ∈ s ↔ ∃ y ∈ s, s1⁻¹ * y = x
        constructor
        · intro hx; exact ⟨s1 * x, hx, inv_mul_cancel_left₀ (ne_of_gt hs1) x⟩
        · rintro ⟨y, hy, rfl⟩; rwa [mul_inv_cancel_left₀ (ne_of_gt hs1)]
      rw [hpre, Measure.addHaar_smul (volume : Measure ℝ) s1⁻¹ s]
      simp [abs_of_pos (inv_pos.mpr hs1)]
    have hmap2 : Measure.map e2 (volume : Measure ℝ) = ENNReal.ofReal s2⁻¹ • volume := by
      ext s hs
      rw [Measure.map_apply e2.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hpre : e2 ⁻¹' s = s2⁻¹ • s := by
        ext x; simp only [Set.mem_preimage, Set.mem_smul_set]
        change s2 * x ∈ s ↔ ∃ y ∈ s, s2⁻¹ * y = x
        constructor
        · intro hx; exact ⟨s2 * x, hx, inv_mul_cancel_left₀ (ne_of_gt hs2) x⟩
        · rintro ⟨y, hy, rfl⟩; rwa [mul_inv_cancel_left₀ (ne_of_gt hs2)]
      rw [hpre, Measure.addHaar_smul (volume : Measure ℝ) s2⁻¹ s]
      simp [abs_of_pos (inv_pos.mpr hs2)]
    have hmaps : Measure.map es ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
        (ENNReal.ofReal s1⁻¹ * ENNReal.ofReal s2⁻¹) • ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hp : Measure.map (Prod.map e1 e2) ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
          (Measure.map e1 (volume : Measure ℝ)).prod (Measure.map e2 (volume : Measure ℝ)) :=
        (Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ) e1.measurable e2.measurable).symm
      change Measure.map (Prod.map e1 e2) _ = _
      rw [hp, hmap1, hmap2]
      have hsf : ∀ c : ℝ, SigmaFinite (ENNReal.ofReal c • (volume : Measure ℝ)) := by
        intro c
        refine ⟨⟨⟨fun n : ℕ => Set.Icc (-(n : ℝ)) n, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
        · simp only [smul_apply, smul_eq_mul, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        · ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
          rcases exists_nat_ge |x| with ⟨n, hn⟩
          exact ⟨n, by linarith [neg_abs_le x], le_trans (le_abs_self x) hn⟩
      have _ := hsf s1⁻¹
      have _ := hsf s2⁻¹
      apply Measure.prod_eq
      intro s t hs ht
      simp only [smul_apply, smul_eq_mul, Measure.prod_prod]
      ring
    have hint_map : Integrable (fun p : ℝ × ℝ => deriv φ (p.1 ^ 2 / (2 * r1) + p.2 ^ 2 / (2 * r2) - d))
        (Measure.map es ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
      rw [hmaps]
      exact hφ_int_prod.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hcomp := (integrable_map_measure hint_map.aestronglyMeasurable es.measurable.aemeasurable).mp hint_map
    have heq_fn : (fun p : ℝ × ℝ => deriv φ (p.1 ^ 2 / (2 * r1) + p.2 ^ 2 / (2 * r2) - d)) ∘ es =
        (fun q : ℝ × ℝ => deriv φ (q.1 ^ 2 + q.2 ^ 2 - d)) := by
      ext q
      change deriv φ ((s1 * q.1) ^ 2 / (2 * r1) + (s2 * q.2) ^ 2 / (2 * r2) - d) = _
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * r1),
          Real.sq_sqrt (by positivity : 0 ≤ 2 * r2)]
      congr 1
      field_simp [ne_of_gt hr1, ne_of_gt hr2]
    rwa [heq_fn] at hcomp
  have hscale : ∫ p : ℝ × ℝ, deriv φ (p.1 ^ 2 / (2 * r1) + p.2 ^ 2 / (2 * r2) - d) =
      (s1 * s2) * ∫ q : ℝ × ℝ, deriv φ (q.1 ^ 2 + q.2 ^ 2 - d) := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hφ_int_prod]
    have hinner : ∀ p2 : ℝ,
        ∫ p1 : ℝ, deriv φ (p1 ^ 2 / (2 * r1) + p2 ^ 2 / (2 * r2) - d) =
          s1 * ∫ q1 : ℝ, deriv φ (q1 ^ 2 + p2 ^ 2 / (2 * r2) - d) := by
      intro p2
      have h1 := Measure.integral_comp_mul_left
        (g := fun p1 : ℝ => deriv φ (p1 ^ 2 / (2 * r1) + p2 ^ 2 / (2 * r2) - d)) s1
      have harg : ∀ q1 : ℝ, (s1 * q1) ^ 2 / (2 * r1) = q1 ^ 2 := by
        intro q1
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * r1)]
        field_simp [ne_of_gt hr1]
      simp_rw [harg] at h1
      rw [abs_of_pos (inv_pos.mpr hs1), smul_eq_mul] at h1
      have hmul := congrArg (fun z => s1 * z) h1
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs1), one_mul] at hmul
      exact hmul.symm
    simp_rw [hinner, integral_const_mul]
    have houter := Measure.integral_comp_mul_left
      (g := fun p2 : ℝ => ∫ q1 : ℝ, deriv φ (q1 ^ 2 + p2 ^ 2 / (2 * r2) - d)) s2
    have harg2 : ∀ q2 : ℝ, (s2 * q2) ^ 2 / (2 * r2) = q2 ^ 2 := by
      intro q2
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * r2)]
      field_simp [ne_of_gt hr2]
    simp_rw [harg2] at houter
    rw [abs_of_pos (inv_pos.mpr hs2), smul_eq_mul] at houter
    have hmul2 := congrArg (fun z => s2 * z) houter
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs2), one_mul] at hmul2
    rw [← hmul2, ← mul_assoc]
    congr 1
    exact (integral_prod_symm _ hφ_int_iso).symm
  have hs12 : s1 * s2 = 2 * Real.sqrt (r1 * r2) := by
    dsimp only [s1, s2]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * r1)]
    have hrew : 2 * r1 * (2 * r2) = 2 ^ 2 * (r1 * r2) := by ring
    rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  -- Step 2: Apply radial polar integral
  have hrad : ∫ q : ℝ × ℝ, deriv φ (q.1 ^ 2 + q.2 ^ 2 - d) =
      Real.pi * ∫ s in Set.Ioi (0 : ℝ), deriv φ (s - d) := by
    have h0 := integral_radial_sq_R2 (fun s : ℝ => deriv φ (s - d))
    have hback : ∫ y : R2, deriv φ (‖y‖ ^ 2 - d) =
        ∫ q : ℝ × ℝ, deriv φ (q.1 ^ 2 + q.2 ^ 2 - d) := by
      have hnorm : ∀ y : R2, ‖y‖ ^ 2 = (e y).1 ^ 2 + (e y).2 ^ 2 := by
        intro y
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, e, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm]
      exact he_mp.integral_comp' (g := fun q : ℝ × ℝ => deriv φ (q.1 ^ 2 + q.2 ^ 2 - d))
    rw [← hback, h0]
  -- Step 3: Improper Fundamental Theorem of Calculus on (0, ∞)
  have hftc : ∫ s in Set.Ioi (0 : ℝ), deriv φ (s - d) = -φ (-d) := by
    have hd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => φ (t - d)) (deriv φ (s - d)) s := by
      intro s hs
      have h1 : HasDerivAt (fun t : ℝ => t - d) 1 s := (hasDerivAt_id s).sub_const d
      have hc := (hφ_diff s (le_of_lt hs)).comp s h1
      rw [mul_one] at hc
      exact hc
    have hcont0 : ContinuousAt (fun t : ℝ => φ (t - d)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t - d) 1 0 := (hasDerivAt_id 0).sub_const d
      exact ((hφ_diff 0 le_rfl).comp 0 h1).continuousAt
    have hlim : Tendsto (fun t : ℝ => φ (t - d)) atTop (𝓝 0) :=
      hφ_lim.comp (tendsto_atTop_add_const_right atTop (-d) tendsto_id)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont0.continuousWithinAt hd hφ_int hlim
    simpa using h
  have heq_main : ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) =
      2 * Real.pi * Real.sqrt (r1 * r2) * (-φ (-d)) := by
    rw [hstep1, hscale, hs12, hrad, hftc]
    ring
  refine ⟨heq_main, ?_, ?_⟩
  · have h1 : -φ (-d) ≤ w := by linarith [hφ_lower (-d)]
    have hpos : 0 ≤ 2 * Real.pi * Real.sqrt (r1 * r2) := by positivity
    calc
      2 * Real.pi * Real.sqrt (r1 * r2) * (-φ (-d))
          ≤ 2 * Real.pi * Real.sqrt (r1 * r2) * w := mul_le_mul_of_nonneg_left h1 hpos
      _ = 2 * Real.pi * w * Real.sqrt (r1 * r2) := by ring
  · intro g_min hgmin hd_eq
    rw [heq_main, hd_eq, hgmin]
    ring

/-- **Theorem 5b(ii) (All-$\mu_T$ Cohesive Virial Balance for $\alpha$-Homogeneous Indenters):**
Direct specialization of Theorem 1a using Euler homogeneity `fderiv ℝ h x x = α * h x`. -/
theorem theorem_5b_all_tabor_virial {E_star d α : ℝ} {φ : ℝ → ℝ} {u h p : R2 → ℝ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_euler : ∀ x : R2, fderiv ℝ h x x = α * h x)
    (h_phi_deriv : HasDerivAt (fun lam : ℝ => ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1)
    (h_stat_dil : HasDerivAt (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 0 1) :
    U_el E_star u - α * ∫ x : R2, p x * h x = 2 * U_adh φ u h d := by
  have hvir := theorem_1a_cohesive_virial hp h_phi_deriv h_stat_dil
  have hrew : ∫ x : R2, p x * fderiv ℝ h x x = α * ∫ x : R2, p x * h x := by
    simp_rw [h_euler, ← mul_assoc, mul_comm (p _) α, mul_assoc]
    exact integral_const_mul α (fun x => p x * h x)
  linarith

/-- **Theorem 5b(ii) (Local-Minimizer All-$\mu_T$ Cohesive Virial Balance):**
Derives dilation stationarity from `IsLocalMin` and cohesive differentiation from `L¹` domination. -/
theorem theorem_5b_all_tabor_virial_localMin {E_star d α ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_euler : ∀ x : R2, fderiv ℝ h x x = α * h x)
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
    U_el E_star u - α * ∫ x : R2, p x * h x = 2 * U_adh φ u h d := by
  have hvir := theorem_1a_cohesive_virial_localMin hε hp h_meas h_int_phi h_meas' h_bound_int h_dom h_diff h_loc_min
  have hrew : ∫ x : R2, p x * fderiv ℝ h x x = α * ∫ x : R2, p x * h x := by
    simp_rw [h_euler, ← mul_assoc, mul_comm (p _) α, mul_assoc]
    exact integral_const_mul α (fun x => p x * h x)
  linarith

/-- **Theorem 5b(ii) (All-$\mu_T$ Cohesive Virial Balance for ALL $\alpha > 0$, including $\alpha \in (0, 1]$
where `h` is non-$C^1$ at the origin!):**
Uses positive $\alpha$-homogeneity `h (lam⁻¹ • y) = lam ^ (-α) * h y` directly (deriving `HasDerivAt`
of `s ↦ φ (u y + h (s⁻¹ • y) - d)` without assuming `fderiv ℝ h` at `0`)! -/
theorem theorem_5b_all_tabor_virial_hom {E_star d α ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_hom : ∀ (lam : ℝ), 0 < lam → ∀ y : R2, h (lam⁻¹ • y) = lam ^ (-α) * h y)
    (hφ_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      DifferentiableAt ℝ φ (u y + lam ^ (-α) * h y - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(α * h y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + lam ^ (-α) * h y - d) * ((-α * lam ^ (-α - 1)) * h y)‖ ≤ bound y)
    (h_stat : IsLocalMin (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 1 ∨
      HasDerivAt (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 0 1) :
    U_el E_star u - α * ∫ x : R2, p x * h x = 2 * U_adh φ u h d := by
  have hdiff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + lam ^ (-α) * h y - d) * ((-α * lam ^ (-α - 1)) * h y)) lam := by
    filter_upwards [hφ_diff] with y hy lam hlam
    have hlam_pos : 0 < lam := by
      rw [Metric.mem_ball, Real.dist_eq] at hlam
      linarith [(abs_lt.mp hlam).1]
    have hev : (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d)) =ᶠ[𝓝 lam]
        (fun s : ℝ => φ (u y + s ^ (-α) * h y - d)) := by
      filter_upwards [eventually_gt_nhds hlam_pos] with s hs
      rw [h_hom s hs y]
    have hpow : HasDerivAt (fun s : ℝ => s ^ (-α)) (-α * lam ^ (-α - 1)) lam :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlam_pos))
    have hin : HasDerivAt (fun s : ℝ => u y + s ^ (-α) * h y - d) ((-α * lam ^ (-α - 1)) * h y) lam := by
      simpa using ((hpow.mul_const (h y)).const_add (u y)).sub_const d
    have hcomp : HasDerivAt (fun s : ℝ => φ (u y + s ^ (-α) * h y - d))
        (deriv φ (u y + lam ^ (-α) * h y - d) * ((-α * lam ^ (-α - 1)) * h y)) lam :=
      HasDerivAt.comp (h₂ := φ) lam (hy lam hlam).hasDerivAt hin
    exact hcomp.congr_of_eventuallyEq hev
  have h_phi_deriv : HasDerivAt (fun lam : ℝ => ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y))) 1 := by
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball (1 : ℝ) ε) (Metric.ball_mem_nhds 1 hε)
      h_meas (by simpa using h_int_phi)
      (by
        convert h_meas' using 2 with y
        simp only [Real.one_rpow, one_mul, mul_one, neg_mul])
      h_dom h_bound_int hdiff
    convert hres.2 using 1
    congr 1; ext y; simp only [Real.one_rpow, one_mul]; ring
  have hU_deriv : HasDerivAt (fun lam : ℝ => U_el E_star (dilate lam u)) (-(U_el E_star u)) 1 := by
    have hev : (fun lam : ℝ => U_el E_star (dilate lam u)) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el E_star u) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact U_el_dilate E_star u hlam
    exact (by simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (U_el E_star u) :
      HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el E_star u) (-(U_el E_star u)) 1).congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y))) 1 := by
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
          ∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPi_deriv := hU_deriv.add hPhi_deriv
  have hzero : -(U_el E_star u) + ((-2) * Phi_cohesive φ u h d +
      ∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y))) = 0 := by
    rcases h_stat with hloc | hst
    · exact hloc.hasDerivAt_eq_zero hPi_deriv
    · exact hPi_deriv.unique hst
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(α * h y)) =
      α * ∫ x : R2, p x * h x := by
    rw [← integral_const_mul]
    congr 1; ext x; rw [hp x]; ring
  rw [hp_int] at hzero
  unfold U_adh
  linarith

end AdhesionContactLaw
