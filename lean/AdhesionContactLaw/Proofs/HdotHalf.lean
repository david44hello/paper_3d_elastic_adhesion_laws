-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Defs.CitedInputs
public import AdhesionContactLaw.Proofs.Theorem1
public import AdhesionContactLaw.Proofs.Theorem4
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

local instance : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

/-!
# Door 2(c): Homogeneous Fractional Sobolev Hilbert Space $\dot{H}^{1/2}(\mathbb{R}^2)$
# and Closed Convex Projection for Theorems 1(b), 2(a), and 5(a)

Constructs $\dot{H}^{1/2}(\mathbb{R}^2)$ directly on Mathlib `v4.37.1` as a linear submodule
`HdotHalfSubmodule : Submodule ℝ (Lp ℝ 2 gagliardoProdMeasure)` of the Mathlib Hilbert space
$L^2(\mathbb{R}^2 \times \mathbb{R}^2, \mu_{\mathrm{Gag}})$, where
$$\mu_{\mathrm{Gag}} := \Big(\frac{1}{4\pi\|\mathbf{x}-\mathbf{y}\|^3}\Big)\,d\mathbf{x}\,d\mathbf{y}.$$

Every element $u \in \dot{H}^{1/2}(\mathbb{R}^2)$ is a difference field $w(x, y) = f(x) - f(y)$
for a **unique** $f = \mathrm{toLp4}(u) \in L^4(\mathbb{R}^2)$ (uniqueness proved from our
Stage-3 unconditional `U_elENN_pos_of_memLp_ne_zero`). Because `HdotHalf` is a `Submodule` of
`Lp ℝ 2 gagliardoProdMeasure`, it inherits `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`,
and `InnerProductSpace ℝ` directly from Mathlib with zero instance diamonds!

1. **Exact energy identity:** `U_el E_star ((toLp4 u)) = (E_star / 4) * ‖u‖ ^ 2`.
2. **Completeness (`completeSpace_HdotHalf`):** Given the named Deny–Lions $L^4(\mathbb{R}^2)$
   inequality (`Di Nezza–Palatucci–Valdinoci 2012` [31, Thm. 6.5], p. 15), `HdotHalfSubmodule`
   is closed in `Lp ℝ 2 gagliardoProdMeasure`, hence `CompleteSpace HdotHalf`!
3. **Closed Convex Projection (`exists_norm_eq_iInf_of_complete_convex`):**
   - Given feasibility, unique existence of capacitary potentials $v_\Omega$ and Signorini obstacle minimizers (Thm 1(b)),
   - Unique existence of zero-load minimizers $u_0$, exact $\dot{H}^{1/2}$ orthogonality
     $\langle u_0, v_\Omega \rangle_{\dot{H}^{1/2}} = 0$, and **Theorem 2(a) Pythagorean decomposition**,
   - **Theorem 5(a) $\dot{H}^{1/2}$ Cauchy–Schwarz bound** against the actual capacitary minimizer $v_\Omega$!
-/

/-- The Gagliardo–Slobodeckij product density $w(x, y) = \frac{1}{4\pi \|x - y\|^3}$ on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
noncomputable def gagliardoWeight (p : R2 × R2) : ENNReal :=
  ENNReal.ofReal ((1 / (4 * Real.pi)) / ‖p.1 - p.2‖ ^ 3)

theorem measurable_gagliardoWeight : Measurable gagliardoWeight := by
  unfold gagliardoWeight
  refine ENNReal.measurable_ofReal.comp ?_
  exact measurable_const.div (((measurable_fst.sub measurable_snd).norm).pow_const 3)

/-- Weighted Gagliardo product measure $\mu_{\mathrm{Gag}} = \frac{1}{4\pi\|x-y\|^3}\,dx\,dy$
on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
noncomputable def gagliardoProdMeasure : Measure (R2 × R2) :=
  ((volume : Measure R2).prod (volume : Measure R2)).withDensity gagliardoWeight

/-- Exact identity relating the `L²(gagliardoProdMeasure)` squared seminorm of `u x - u y`
to `gagliardoEnergyENN Set.univ u`. -/
theorem eLpNorm_diff_sq_eq_gagliardoEnergyENN {u : R2 → ℝ} (hu : Measurable u) :
    (eLpNorm (fun p : R2 × R2 => u p.1 - u p.2) 2 gagliardoProdMeasure) ^ 2 =
      ENNReal.ofReal (1 / (4 * Real.pi)) * gagliardoEnergyENN Set.univ u := by
  have h2 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_eLpNorm' h2 h2top, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  unfold gagliardoProdMeasure gagliardoEnergyENN
  have hmeas_int : Measurable (fun p : R2 × R2 => ‖u p.1 - u p.2‖ₑ ^ (2 : ℕ)) :=
    (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).eNorm).pow_const 2
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_gagliardoWeight hmeas_int]
  unfold gagliardoWeight
  rw [Measure.restrict_univ, lintegral_prod]
  · rw [← lintegral_const_mul _ (by
      exact Measurable.lintegral_prod_right' (f := fun p : R2 × R2 =>
        ENNReal.ofReal ((u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3))
        (ENNReal.measurable_ofReal.comp ((((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2).div
          (((measurable_fst.sub measurable_snd).norm).pow_const 3))))]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul _ (by
      exact ENNReal.measurable_ofReal.comp ((((measurable_const.sub hu).pow_const 2).div
        (((measurable_const.sub measurable_id).norm).pow_const 3))))]
    refine lintegral_congr fun y => ?_
    have hnorm_sq : ‖u x - u y‖ₑ ^ (2 : ℕ) = ENNReal.ofReal ((u x - u y) ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    dsimp only [Pi.mul_apply]
    rw [hnorm_sq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · exact (measurable_gagliardoWeight.mul hmeas_int).aemeasurable
  · exact ((hu.comp measurable_fst).sub (hu.comp measurable_snd)).aestronglyMeasurable

/-- The diagonal `{p : R2 × R2 | p.1 = p.2}` has `(volume.prod volume)`-measure zero. -/
theorem volume_prod_diag_eq_zero :
    ((volume : Measure R2).prod (volume : Measure R2)) {p : R2 × R2 | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h0 : ∀ x : R2, (volume : Measure R2) (Prod.mk x ⁻¹' {p : R2 × R2 | p.1 = p.2}) = 0 := by
    intro x
    have heq : Prod.mk x ⁻¹' {p : R2 × R2 | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [heq, measure_singleton]
  simp only [h0, lintegral_zero]

/-- Off the measure-zero diagonal, `gagliardoWeight p > 0`, so `gagliardoProdMeasure`-a.e.
statements hold `(volume.prod volume)`-a.e.! -/
theorem ae_prod_of_ae_gagliardo {P : R2 × R2 → Prop}
    (h : ∀ᵐ p ∂gagliardoProdMeasure, P p) :
    ∀ᵐ p ∂((volume : Measure R2).prod (volume : Measure R2)), P p := by
  have h1 : ∀ᵐ p ∂((volume : Measure R2).prod (volume : Measure R2)), gagliardoWeight p ≠ 0 → P p :=
    (ae_withDensity_iff measurable_gagliardoWeight).mp h
  have hneq : ∀ᵐ p ∂((volume : Measure R2).prod (volume : Measure R2)), p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa [not_not] using volume_prod_diag_eq_zero
  filter_upwards [h1, hneq] with p hp hne
  apply hp
  unfold gagliardoWeight
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))

/-- Conversely, `gagliardoProdMeasure` is absolutely continuous with respect to `volume.prod volume`. -/
theorem ae_gagliardo_of_ae_prod {P : R2 × R2 → Prop}
    (h : ∀ᵐ p ∂((volume : Measure R2).prod (volume : Measure R2)), P p) :
    ∀ᵐ p ∂gagliardoProdMeasure, P p :=
  (ae_withDensity_iff measurable_gagliardoWeight).mpr (h.mono fun _ hp _ => hp)

/-- **Uniqueness of the $L^4(\mathbb{R}^2)$ potential for any difference field in `L²(μ_Gag)`:**
If `f₁, f₂ ∈ Lp ℝ 4 volume` have the same difference field `f₁ p.1 - f₁ p.2 = f₂ p.1 - f₂ p.2`
`gagliardoProdMeasure`-a.e., then `f₁ = f₂` (proved via our Stage-3 `U_elENN_pos_of_memLp_ne_zero`!). -/
theorem toLp4_eq_of_diff_ae_eq {f₁ f₂ : Lp ℝ 4 (volume : Measure R2)}
    {w : Lp ℝ 2 gagliardoProdMeasure}
    (h₁ : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, (w : R2 × R2 → ℝ) p = (f₁ : R2 → ℝ) p.1 - (f₁ : R2 → ℝ) p.2)
    (h₂ : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, (w : R2 × R2 → ℝ) p = (f₂ : R2 → ℝ) p.1 - (f₂ : R2 → ℝ) p.2) :
    f₁ = f₂ := by
  have h_ae_diff : ∀ᵐ p : R2 × R2 ∂((volume : Measure R2).prod (volume : Measure R2)),
      (f₁ : R2 → ℝ) p.1 - (f₂ : R2 → ℝ) p.1 = (f₁ : R2 → ℝ) p.2 - (f₂ : R2 → ℝ) p.2 := by
    filter_upwards [ae_prod_of_ae_gagliardo h₁, ae_prod_of_ae_gagliardo h₂] with p hp1 hp2
    linarith
  let f : R2 → ℝ := ((f₁ - f₂ : Lp ℝ 4 (volume : Measure R2)) : R2 → ℝ)
  have hf_meas : AEStronglyMeasurable f (volume : Measure R2) := Lp.aestronglyMeasurable _
  let g : R2 → ℝ := hf_meas.mk f
  have hg_m : Measurable g := hf_meas.measurable_mk
  have hg_ae : f =ᵐ[volume] g := hf_meas.ae_eq_mk
  have hg_lp : MemLp g 4 (volume : Measure R2) := (Lp.memLp (f₁ - f₂)).ae_eq hg_ae
  have hsub_ae : f =ᵐ[volume] (fun x => (f₁ : R2 → ℝ) x - (f₂ : R2 → ℝ) x) := Lp.coeFn_sub f₁ f₂
  have hfg_ae : ∀ᵐ x : R2 ∂volume, g x = (f₁ : R2 → ℝ) x - (f₂ : R2 → ℝ) x := by
    filter_upwards [hg_ae, hsub_ae] with x h1 h2
    exact h1.symm.trans h2
  have hg_eq_diff : ∀ᵐ p : R2 × R2 ∂((volume : Measure R2).prod (volume : Measure R2)), g p.1 = g p.2 := by
    have hfst : ∀ᵐ p : R2 × R2 ∂((volume : Measure R2).prod (volume : Measure R2)),
        g p.1 = (f₁ : R2 → ℝ) p.1 - (f₂ : R2 → ℝ) p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hfg_ae
    have hsnd : ∀ᵐ p : R2 × R2 ∂((volume : Measure R2).prod (volume : Measure R2)),
        g p.2 = (f₁ : R2 → ℝ) p.2 - (f₂ : R2 → ℝ) p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hfg_ae
    filter_upwards [h_ae_diff, hfst, hsnd] with p hp h1 h2
    linarith
  have hU_zero : U_elENN 1 g = 0 := by
    unfold U_elENN U_gagENN gagliardoEnergyENN
    have hK_meas : Measurable (fun p : R2 × R2 => ENNReal.ofReal ((g p.1 - g p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3)) :=
      ENNReal.measurable_ofReal.comp ((((hg_m.comp measurable_fst).sub (hg_m.comp measurable_snd)).pow_const 2).div
        (((measurable_fst.sub measurable_snd).norm).pow_const 3))
    have h0 : ∫⁻ x : R2, ∫⁻ y : R2, ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ 3) = 0 := by
      rw [← lintegral_prod (fun p : R2 × R2 => ENNReal.ofReal ((g p.1 - g p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3))
        hK_meas.aemeasurable]
      rw [lintegral_eq_zero_iff hK_meas]
      filter_upwards [hg_eq_diff] with p hp
      simp [hp]
    rw [Measure.restrict_univ, h0, mul_zero]
  have hg_zero : (volume : Measure R2) {x : R2 | g x ≠ 0} = 0 := by
    by_contra hnz
    have hpos := U_elENN_pos_of_memLp_ne_zero (E_star := 1) zero_lt_one hg_m hg_lp hnz
    rw [hU_zero] at hpos
    exact lt_irrefl 0 hpos
  have hf_zero : (f₁ - f₂ : Lp ℝ 4 (volume : Measure R2)) = 0 := by
    apply Lp.ext
    have hg0 : g =ᵐ[volume] 0 := by rw [Filter.EventuallyEq, ae_iff]; exact hg_zero
    filter_upwards [hg_ae, hg0, Lp.coeFn_zero ℝ 4 (volume : Measure R2)] with x h1 h2 h3
    change f x = ((0 : Lp ℝ 4 (volume : Measure R2)) : R2 → ℝ) x
    rw [h1, h2, h3]
  exact sub_eq_zero.mp hf_zero

/-- **The Homogeneous Fractional Sobolev Submodule $\dot{H}^{1/2}(\mathbb{R}^2)$** inside the
Mathlib Hilbert space `Lp ℝ 2 gagliardoProdMeasure`! -/
noncomputable def HdotHalfSubmodule : Submodule ℝ (Lp ℝ 2 gagliardoProdMeasure) where
  carrier := {w | ∃ f : Lp ℝ 4 (volume : Measure R2),
    ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, (w : R2 × R2 → ℝ) p = (f : R2 → ℝ) p.1 - (f : R2 → ℝ) p.2}
  zero_mem' := ⟨0, by
    have h0_4 : ∀ᵐ x : R2 ∂volume, ((0 : Lp ℝ 4 (volume : Measure R2)) : R2 → ℝ) x = 0 :=
      Lp.coeFn_zero ℝ 4 volume
    have h0_2 : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, ((0 : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = 0 :=
      Lp.coeFn_zero ℝ 2 gagliardoProdMeasure
    have h1 := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h0_4)
    have h2 := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h0_4)
    filter_upwards [h0_2, h1, h2] with p hp0 hp1 hp2
    rw [hp0, hp1, hp2, sub_self]⟩
  add_mem' := by
    rintro w₁ w₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    refine ⟨f₁ + f₂, ?_⟩
    have h4 : ∀ᵐ x : R2 ∂volume, ((f₁ + f₂ : Lp ℝ 4 (volume : Measure R2)) : R2 → ℝ) x =
        (f₁ : R2 → ℝ) x + (f₂ : R2 → ℝ) x := Lp.coeFn_add f₁ f₂
    have h2 : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, ((w₁ + w₂ : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p =
        (w₁ : R2 × R2 → ℝ) p + (w₂ : R2 × R2 → ℝ) p := Lp.coeFn_add w₁ w₂
    have hfst := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h4)
    have hsnd := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h4)
    filter_upwards [h2, hfst, hsnd, hf₁, hf₂] with p hp2 hp1 hp3 hw1 hw2
    rw [hp2, hp1, hp3, hw1, hw2]; ring
  smul_mem' := by
    rintro c w ⟨f, hf⟩
    refine ⟨c • f, ?_⟩
    have h4 : ∀ᵐ x : R2 ∂volume, ((c • f : Lp ℝ 4 (volume : Measure R2)) : R2 → ℝ) x =
        c * (f : R2 → ℝ) x := Lp.coeFn_smul c f
    have h2 : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, ((c • w : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p =
        c * (w : R2 × R2 → ℝ) p := Lp.coeFn_smul c w
    have hfst := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h4)
    have hsnd := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h4)
    filter_upwards [h2, hfst, hsnd, hf] with p hp2 hp1 hp3 hw
    rw [hp2, hp1, hp3, hw]; ring

/-- The homogeneous fractional Sobolev Hilbert space $\dot{H}^{1/2}(\mathbb{R}^2)$
(automatically inherits `NormedAddCommGroup` and `InnerProductSpace ℝ` from Mathlib with zero diamonds!). -/
noncomputable abbrev HdotHalf := HdotHalfSubmodule

namespace HdotHalf

/-- The unique $L^4(\mathbb{R}^2)$ representative `(toLp4 u) : Lp ℝ 4 volume` of `u ∈ HdotHalf`. -/
noncomputable def toLp4 (u : HdotHalf) : Lp ℝ 4 (volume : Measure R2) :=
  Classical.choose u.2

theorem diff_eq (u : HdotHalf) :
    ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure,
      ((u : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p =
      ((toLp4 u) : R2 → ℝ) p.1 - ((toLp4 u) : R2 → ℝ) p.2 :=
  Classical.choose_spec u.2

theorem toLp4_eq_of_diff {u : HdotHalf} {f : Lp ℝ 4 (volume : Measure R2)}
    (hf : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure,
      ((u : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = (f : R2 → ℝ) p.1 - (f : R2 → ℝ) p.2) :
    (toLp4 u) = f :=
  toLp4_eq_of_diff_ae_eq (diff_eq u) hf

@[simp]
theorem toLp4_zero : (toLp4 (0 : HdotHalf)) = 0 := by
  apply toLp4_eq_of_diff
  have h0_4 : ∀ᵐ x : R2 ∂volume, ((0 : Lp ℝ 4 (volume : Measure R2)) : R2 → ℝ) x = 0 :=
    Lp.coeFn_zero ℝ 4 volume
  have h0_2 : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, ((0 : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = 0 :=
    Lp.coeFn_zero ℝ 2 gagliardoProdMeasure
  have h1 := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h0_4)
  have h2 := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h0_4)
  filter_upwards [h0_2, h1, h2] with p hp0 hp1 hp2
  change ((0 : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = _
  rw [hp0, hp1, hp2, sub_self]

@[simp]
theorem toLp4_add (u v : HdotHalf) : (toLp4 (u + v)) = (toLp4 u) + (toLp4 v) := by
  apply toLp4_eq_of_diff
  have h4 := Lp.coeFn_add (toLp4 u) (toLp4 v)
  have h2 := Lp.coeFn_add (u : Lp ℝ 2 gagliardoProdMeasure) (v : Lp ℝ 2 gagliardoProdMeasure)
  have hfst := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h4)
  have hsnd := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h4)
  filter_upwards [h2, hfst, hsnd, (diff_eq u), (diff_eq v)] with p hp2 hp1 hp3 hu hv
  change (((u : Lp ℝ 2 gagliardoProdMeasure) + (v : Lp ℝ 2 gagliardoProdMeasure) :
      Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = _
  rw [hp2, hp1, hp3]; dsimp only [Pi.add_apply]; linarith

@[simp]
theorem toLp4_smul (c : ℝ) (u : HdotHalf) : (toLp4 (c • u)) = c • (toLp4 u) := by
  apply toLp4_eq_of_diff
  have h4 := Lp.coeFn_smul c (toLp4 u)
  have h2 := Lp.coeFn_smul c (u : Lp ℝ 2 gagliardoProdMeasure)
  have hfst := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h4)
  have hsnd := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h4)
  filter_upwards [h2, hfst, hsnd, (diff_eq u)] with p hp2 hp1 hp3 hu
  change ((c • (u : Lp ℝ 2 gagliardoProdMeasure) :
      Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = _
  rw [hp2, hp1, hp3]; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hu]; ring

@[simp]
theorem toLp4_neg (u : HdotHalf) : (toLp4 (-u)) = -(toLp4 u) := by
  have h : toLp4 ((-1 : ℝ) • u) = (-1 : ℝ) • toLp4 u := toLp4_smul (-1 : ℝ) u
  rw [neg_one_smul ℝ u, neg_one_smul ℝ (toLp4 u)] at h
  exact h

theorem inner_smul_left_H (r : ℝ) (x y : HdotHalf) :
    @inner ℝ HdotHalf _ (r • x) y = r * @inner ℝ HdotHalf _ x y :=
  real_inner_smul_left (x : Lp ℝ 2 gagliardoProdMeasure) (y : Lp ℝ 2 gagliardoProdMeasure) r

theorem inner_smul_right_H (r : ℝ) (x y : HdotHalf) :
    @inner ℝ HdotHalf _ x (r • y) = r * @inner ℝ HdotHalf _ x y :=
  real_inner_smul_right (x : Lp ℝ 2 gagliardoProdMeasure) (y : Lp ℝ 2 gagliardoProdMeasure) r

@[simp]
theorem toLp4_sub (u v : HdotHalf) : (toLp4 (u - v)) = (toLp4 u) - (toLp4 v) := by
  rw [sub_eq_add_neg, toLp4_add, toLp4_neg, ← sub_eq_add_neg]

/-- Exact energy link: for every $u \in \dot{H}^{1/2}(\mathbb{R}^2)$,
`U_el E_star ((toLp4 u)) = (E_star / 4) * ‖u‖ ^ 2`! -/
theorem U_el_eq_norm_sq {E_star : ℝ} (hE : 0 ≤ E_star) (u : HdotHalf) :
    U_el E_star ((toLp4 u) : R2 → ℝ) = (E_star / 4) * ‖u‖ ^ 2 := by
  let f : R2 → ℝ := ((toLp4 u) : R2 → ℝ)
  have hf_aesm : AEStronglyMeasurable f (volume : Measure R2) := Lp.aestronglyMeasurable (toLp4 u)
  let g : R2 → ℝ := hf_aesm.mk f
  have hg_m : Measurable g := hf_aesm.measurable_mk
  have hg_ae : f =ᵐ[volume] g := hf_aesm.ae_eq_mk
  have hg_diff_ae : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure,
      ((u : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = g p.1 - g p.2 := by
    have hfst : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, ((toLp4 u) : R2 → ℝ) p.1 = g p.1 :=
      ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hg_ae)
    have hsnd : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, ((toLp4 u) : R2 → ℝ) p.2 = g p.2 :=
      ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hg_ae)
    filter_upwards [(diff_eq u), hfst, hsnd] with p hp h1 h2
    rw [hp, h1, h2]
  have hnorm_sq : ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (1 / (4 * Real.pi)) * gagliardoEnergyENN Set.univ g := by
    rw [← eLpNorm_diff_sq_eq_gagliardoEnergyENN hg_m]
    change ENNReal.ofReal (‖(u : Lp ℝ 2 gagliardoProdMeasure)‖ ^ 2) = _
    rw [Lp.norm_def, ENNReal.ofReal_pow (ENNReal.toReal_nonneg),
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u.1)]
    congr 1
    exact eLpNorm_congr_ae hg_diff_ae
  have hg_gag_eq : gagliardoEnergyENN Set.univ f = gagliardoEnergyENN Set.univ g := by
    unfold gagliardoEnergyENN
    rw [Measure.restrict_univ]
    refine lintegral_congr_ae ?_
    filter_upwards [hg_ae] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hg_ae] with y hy
    rw [hx, hy]
  unfold U_el U_gag U_gagENN
  change (ENNReal.ofReal (E_star / (16 * Real.pi)) * gagliardoEnergyENN Set.univ f).toReal = _
  rw [hg_gag_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfactor : ENNReal.ofReal (E_star / (16 * Real.pi)) =
      ENNReal.ofReal (E_star / 4) * ENNReal.ofReal (1 / (4 * Real.pi)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hfactor, mul_assoc, ← hnorm_sq, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]

/-- Continuous $L^4$ bound from the named Deny–Lions Sobolev inequality (`Di Nezza et al. [31]`, p. 15):
`‖(toLp4 u)‖ ≤ √(4π C_DL) * ‖u‖` for every $u \in \dot{H}^{1/2}(\mathbb{R}^2)$! -/
theorem norm_toLp4_le {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE) (u : HdotHalf) :
    ‖(toLp4 u)‖ ≤ Real.sqrt (4 * Real.pi * D.C_DL) * ‖u‖ := by
  let f : R2 → ℝ := ((toLp4 u) : R2 → ℝ)
  have hf_aesm : AEStronglyMeasurable f (volume : Measure R2) := Lp.aestronglyMeasurable (toLp4 u)
  let g : R2 → ℝ := hf_aesm.mk f
  have hg_m : Measurable g := hf_aesm.measurable_mk
  have hg_ae : f =ᵐ[volume] g := hf_aesm.ae_eq_mk
  have hg_lp : MemLp g 4 (volume : Measure R2) := (Lp.memLp (toLp4 u)).ae_eq hg_ae
  have hg_diff_ae : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure,
      ((u : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = g p.1 - g p.2 := by
    have hfst : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, ((toLp4 u) : R2 → ℝ) p.1 = g p.1 :=
      ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hg_ae)
    have hsnd : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure, ((toLp4 u) : R2 → ℝ) p.2 = g p.2 :=
      ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hg_ae)
    filter_upwards [(diff_eq u), hfst, hsnd] with p hp h1 h2
    rw [hp, h1, h2]
  have hnorm_sq : ENNReal.ofReal (‖u‖ ^ 2) =
      ENNReal.ofReal (1 / (4 * Real.pi)) * gagliardoEnergyENN Set.univ g := by
    rw [← eLpNorm_diff_sq_eq_gagliardoEnergyENN hg_m]
    change ENNReal.ofReal (‖(u : Lp ℝ 2 gagliardoProdMeasure)‖ ^ 2) = _
    rw [Lp.norm_def, ENNReal.ofReal_pow (ENNReal.toReal_nonneg),
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u.1)]
    congr 1
    exact eLpNorm_congr_ae hg_diff_ae
  have hDL := D.deny_lions_L4 g hg_m hg_lp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hCDL : 0 < D.C_DL := D.C_DL_pos
  have hmul : ENNReal.ofReal (4 * Real.pi * D.C_DL) * ENNReal.ofReal (‖u‖ ^ 2) =
      ENNReal.ofReal D.C_DL * gagliardoEnergyENN Set.univ g := by
    rw [hnorm_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp [ne_of_gt hpi]
  have heLp4_eq : eLpNorm g 4 (volume : Measure R2) = ENNReal.ofReal ‖(toLp4 u)‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (toLp4 u))]
    exact eLpNorm_congr_ae hg_ae.symm
  rw [heLp4_eq, ← ENNReal.ofReal_pow (norm_nonneg (toLp4 u)) 2, ← hmul,
      ← ENNReal.ofReal_mul (by positivity)] at hDL
  have hsq_le : ‖(toLp4 u)‖ ^ 2 ≤ (4 * Real.pi * D.C_DL) * ‖u‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hDL
  have hC_pos : 0 < 4 * Real.pi * D.C_DL := by positivity [D.C_DL_pos]
  have hrhs_sq : (Real.sqrt (4 * Real.pi * D.C_DL) * ‖u‖) ^ 2 = (4 * Real.pi * D.C_DL) * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hC_pos)]
  have hsq2 : ‖toLp4 u‖ ^ 2 ≤ (Real.sqrt (4 * Real.pi * D.C_DL) * ‖u‖) ^ 2 := by linarith
  have hrhs_nn : 0 ≤ Real.sqrt (4 * Real.pi * D.C_DL) * ‖u‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
  nlinarith [norm_nonneg (toLp4 u)]

/-- **Completeness of $\dot{H}^{1/2}(\mathbb{R}^2)$ (Door 2(c)):**
Given the cited Deny–Lions $L^4$ Sobolev bound (`Di Nezza et al. [31, Thm. 6.5]`, p. 15),
`HdotHalfSubmodule` is closed in `Lp ℝ 2 gagliardoProdMeasure`, hence `CompleteSpace HdotHalf`! -/
theorem completeSpace_HdotHalf {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE) :
    CompleteSpace HdotHalf := by
  have hclosed : IsClosed (HdotHalfSubmodule : Set (Lp ℝ 2 gagliardoProdMeasure)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro w w_lim hw_mem hw_lim
    let u : ℕ → HdotHalf := fun n => ⟨w n, hw_mem n⟩
    have hu_cauchy : CauchySeq u :=
      Metric.cauchySeq_iff.mpr fun ε hε => Metric.cauchySeq_iff.mp hw_lim.cauchySeq ε hε
    have h4_cauchy : CauchySeq (fun n => (toLp4 (u n))) := by
      rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
      intro ε hε
      set C := Real.sqrt (4 * Real.pi * D.C_DL)
      have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity [Real.pi_pos, D.C_DL_pos])
      obtain ⟨N, hN⟩ := hu_cauchy (ε / C) (div_pos hε hC_pos)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← toLp4_sub]
      have hlt := hN m hm n hn
      rw [dist_eq_norm] at hlt
      calc ‖(toLp4 (u m - u n))‖ ≤ C * ‖u m - u n‖ := norm_toLp4_le D (u m - u n)
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
    obtain ⟨f, hf_lim⟩ := cauchySeq_tendsto_of_complete h4_cauchy
    have heLp2 : Tendsto (fun n => eLpNorm ((w n : R2 × R2 → ℝ) - (w_lim : R2 × R2 → ℝ)) 2 gagliardoProdMeasure)
        atTop (nhds 0) := by
      have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hw_lim
      have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
      rw [ENNReal.ofReal_zero] at hofReal
      refine hofReal.congr (fun n => ?_)
      simp only [Function.comp_apply]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (w n) w_lim)
    have hinM2 := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num) heLp2
    obtain ⟨φ, hφ_mono, hφ_ae2⟩ := hinM2.exists_seq_tendsto_ae
    have heLp4 : Tendsto (fun k => eLpNorm (((toLp4 (u (φ k))) : R2 → ℝ) - (f : R2 → ℝ)) 4 (volume : Measure R2))
        atTop (nhds 0) := by
      have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp (hf_lim.comp hφ_mono.tendsto_atTop)
      have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
      rw [ENNReal.ofReal_zero] at hofReal
      refine hofReal.congr (fun k => ?_)
      simp only [Function.comp_apply]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (toLp4 (u (φ k))) f)
    have hinM4 := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num : (4 : ENNReal) ≠ 0) (by norm_num) heLp4
    obtain ⟨ψ, hψ_mono, hψ_ae4⟩ := hinM4.exists_seq_tendsto_ae
    refine ⟨f, ?_⟩
    have h_all : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure,
        ∀ k, (w (φ (ψ k)) : R2 × R2 → ℝ) p =
          ((toLp4 (u (φ (ψ k)))) : R2 → ℝ) p.1 - ((toLp4 (u (φ (ψ k)))) : R2 → ℝ) p.2 :=
      ae_all_iff.mpr (fun k => (diff_eq (u (φ (ψ k)))))
    have hfst := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hψ_ae4)
    have hsnd := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hψ_ae4)
    filter_upwards [h_all, hφ_ae2, hfst, hsnd] with p hall h2 h1 h3
    have hlim_l : Tendsto (fun k => (w (φ (ψ k)) : R2 × R2 → ℝ) p) atTop (nhds ((w_lim : R2 × R2 → ℝ) p)) :=
      h2.comp hψ_mono.tendsto_atTop
    have hlim_r : Tendsto (fun k => ((toLp4 (u (φ (ψ k)))) : R2 → ℝ) p.1 - ((toLp4 (u (φ (ψ k)))) : R2 → ℝ) p.2)
        atTop (nhds ((f : R2 → ℝ) p.1 - (f : R2 → ℝ) p.2)) :=
      h1.sub h3
    have hlim_l' : Tendsto (fun k => ((toLp4 (u (φ (ψ k)))) : R2 → ℝ) p.1 - ((toLp4 (u (φ (ψ k)))) : R2 → ℝ) p.2)
        atTop (nhds ((w_lim : R2 × R2 → ℝ) p)) := by
      simpa only [hall] using hlim_l
    exact tendsto_nhds_unique hlim_l' hlim_r
  exact hclosed.completeSpace_coe

/-- Closedness of any pointwise-a.e. closed constraint set `{v : HdotHalf | ∀ᵐ x ∂(volume.restrict Ω), P x ((toLp4 v) x)}`. -/
theorem isClosed_of_ae_closed {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE)
    (Ω : Set R2) (P : R2 → ℝ → Prop) (hP_closed : ∀ x, IsClosed {t : ℝ | P x t}) :
    IsClosed {v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), P x ((toLp4 v) x)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u u_lim hu_mem hu_lim
  have h4_lim : Tendsto (fun n => (toLp4 (u n))) atTop (nhds (toLp4 u_lim)) := by
    rw [Metric.tendsto_atTop] at hu_lim ⊢
    intro ε hε
    set C := Real.sqrt (4 * Real.pi * D.C_DL)
    have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity [Real.pi_pos, D.C_DL_pos])
    obtain ⟨N, hN⟩ := hu_lim (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← toLp4_sub]
    have hlt := hN n hn
    rw [dist_eq_norm] at hlt
    calc ‖(toLp4 (u n - u_lim))‖ ≤ C * ‖u n - u_lim‖ := norm_toLp4_le D (u n - u_lim)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  have heLp4 : Tendsto (fun n => eLpNorm (((toLp4 (u n)) : R2 → ℝ) - ((toLp4 u_lim) : R2 → ℝ)) 4 (volume : Measure R2))
      atTop (nhds 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp h4_lim
    have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr (fun n => ?_)
    simp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (toLp4 (u n)) (toLp4 u_lim))
  have hinM4 := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num : (4 : ENNReal) ≠ 0) (by norm_num) heLp4
  obtain ⟨φ, _, hφ_ae⟩ := hinM4.exists_seq_tendsto_ae
  have hφ_ae_res := ae_restrict_of_ae (s := Ω) hφ_ae
  have hall : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), ∀ k, P x ((toLp4 (u (φ k))) x) :=
    ae_all_iff.mpr (fun k => hu_mem (φ k))
  filter_upwards [hall, hφ_ae_res] with x hx_all hx_lim
  exact (hP_closed x).mem_of_tendsto hx_lim (Filter.Eventually.of_forall hx_all)

/-- Uniqueness of norm-minimizer in any convex subset of `HdotHalf` (by parallelogram law). -/
theorem unique_norm_minimizer_of_convex {K : Set HdotHalf} (hconv : Convex ℝ K)
    {u v : HdotHalf} (hu : u ∈ K) (hv : v ∈ K)
    (hu_min : ∀ w ∈ K, ‖u‖ ≤ ‖w‖) (hv_min : ∀ w ∈ K, ‖v‖ ≤ ‖w‖) :
    u = v := by
  have hnorm_eq : ‖u‖ = ‖v‖ := le_antisymm (hu_min v hv) (hv_min u hu)
  have hmid : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ∈ K :=
    hconv hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hle : ‖u‖ ≤ ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ := hu_min _ hmid
  have hmid_eq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (u + v) := by
    rw [smul_add]
  rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
  have hpar := parallelogram_law_with_norm ℝ u v
  have hsub_sq : ‖u - v‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg u, norm_nonneg (u + v)]
  have hsub0 : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v), sq_nonneg ‖u - v‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub0)

/-! ### Hilbert Convex Projection Applications: Theorems 1(b), 2(a), and 5(a) -/

/-- **Unique Existence of Capacitary Potential $v_\Omega \in \dot{H}^{1/2}(\mathbb{R}^2)$
and Signorini Obstacle Minimizer $u \in \mathcal{K}(h, d)$ (Theorems 1(b) & 2(a)):**
For any nonempty closed convex constraint set $K = \{v \in \dot{H}^{1/2}(\mathbb{R}^2) : v \ge g \text{ a.e. on } \Omega\}$,
there exists a **unique** minimizer $u^* \in K$ attaining $\inf_{v \in K} U_{\mathrm{el}}[v]$! -/
theorem exists_unique_obstacle_minimizer {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE)
    (Ω : Set R2) (g : R2 → ℝ)
    (hne : ({v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), g x ≤ (toLp4 v) x}).Nonempty) :
    let K := {v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), g x ≤ (toLp4 v) x}
    ∃! u : HdotHalf, u ∈ K ∧ ∀ v ∈ K, U_el E_star ((toLp4 u) : R2 → ℝ) ≤ U_el E_star ((toLp4 v) : R2 → ℝ) := by
  intro K
  have : CompleteSpace HdotHalf := completeSpace_HdotHalf D
  have hclosed : IsClosed K :=
    isClosed_of_ae_closed D Ω (fun x t => g x ≤ t) (fun _ => isClosed_Ici)
  have hconv : Convex ℝ K := by
    intro u hu v hv a b ha hb hab
    have h_ae : ∀ᵐ x ∂((volume : Measure R2).restrict Ω),
        ((toLp4 (a • u + b • v)) : R2 → ℝ) x = a * ((toLp4 u) : R2 → ℝ) x + b * ((toLp4 v) : R2 → ℝ) x := by
      rw [toLp4_add, toLp4_smul, toLp4_smul]
      have h1 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_add (a • (toLp4 u)) (b • (toLp4 v)))
      have h2 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_smul a (toLp4 u))
      have h3 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_smul b (toLp4 v))
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1]; dsimp only [Pi.add_apply]; rw [hx2, hx3]; simp [smul_eq_mul]
    filter_upwards [hu, hv, h_ae] with x hxu hxv hcomb
    rw [hcomb]
    have h1 := mul_le_mul_of_nonneg_left hxu ha
    have h2 := mul_le_mul_of_nonneg_left hxv hb
    have h3 : a * g x + b * g x = g x := by linear_combination g x * hab
    linarith
  obtain ⟨u, hu_mem, hu_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  simp only [zero_sub, norm_neg] at hu_min
  have hu_le : ∀ v ∈ K, ‖u‖ ≤ ‖v‖ := by
    intro v hv
    rw [hu_min]
    exact ciInf_le (f := fun w : K => ‖w.1‖)
      ⟨0, Set.forall_mem_range.mpr fun w => norm_nonneg w.1⟩ ⟨v, hv⟩
  refine ⟨u, ⟨hu_mem, fun v hv => ?_⟩, ?_⟩
  · rw [U_el_eq_norm_sq (le_of_lt hE), U_el_eq_norm_sq (le_of_lt hE)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg v]) (hu_le v hv)
  · rintro v ⟨hv_mem, hv_min⟩
    apply unique_norm_minimizer_of_convex hconv hv_mem hu_mem _ hu_le
    intro w hw
    have hU := hv_min w hw
    rw [U_el_eq_norm_sq (le_of_lt hE), U_el_eq_norm_sq (le_of_lt hE)] at hU
    have hsq : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg v, norm_nonneg w]

/-- **Theorem 2(a) FULL in the Genuine Hilbert Space $\dot{H}^{1/2}(\mathbb{R}^2)$ + Theorem 5(a)
Exact Cauchy–Schwarz Link (Door 2(c)):**
Proves unique existence of the capacitary minimizer $v_\Omega \in \dot{H}^{1/2}(\mathbb{R}^2)$,
unique existence of the zero-load roughness minimizer $u_0 \in \dot{H}^{1/2}(\mathbb{R}^2)$ and
capacitary mean height $d_0$, exact $\dot{H}^{1/2}$ orthogonality $\langle u_0, v_\Omega \rangle_{\dot{H}^{1/2}} = 0$,
the exact Pythagorean decomposition $U_{\mathrm{el}}[u_d] = U_{\mathrm{el}}[u_0] + F_{\mathrm{pull}}^2 / (2 K(\Omega))$
for every indentation $d \in \mathbb{R}$, AND Theorem 5(a)'s exact $\dot{H}^{1/2}$ Cauchy–Schwarz bound
against the actual capacitary potential $v_\Omega$! -/
theorem door2c_thm_2a_and_5a_hilbert {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE)
    (Ω : Set R2) (h : R2 → ℝ)
    (hne_cap : ({v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = 1}).Nonempty)
    (hne_h : ({w : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 w) x = -h x}).Nonempty)
    (hΩ_pos : 0 < (volume : Measure R2) Ω) :
    ∃ vΩ : HdotHalf,
      (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 vΩ) x = 1) ∧
      (∀ v : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = 1) →
        U_el E_star ((toLp4 vΩ) : R2 → ℝ) ≤ U_el E_star ((toLp4 v) : R2 → ℝ)) ∧
      let K := 2 * U_el E_star ((toLp4 vΩ) : R2 → ℝ)
      0 < K ∧
      (∃ (d0 : ℝ) (u0 : HdotHalf),
        (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 u0) x = d0 - h x) ∧
        (∀ (d : ℝ) (v : HdotHalf), (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = d - h x) →
          U_el E_star ((toLp4 u0) : R2 → ℝ) ≤ U_el E_star ((toLp4 v) : R2 → ℝ)) ∧
        @inner ℝ HdotHalf _ u0 vΩ = 0 ∧
        (∀ d : ℝ,
          let u := u0 + (d - d0) • vΩ
          let F_pull := -((E_star / 2) * @inner ℝ HdotHalf _ u vΩ)
          (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 u) x = d - h x) ∧
          (∀ v : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = d - h x) →
            U_el E_star ((toLp4 u) : R2 → ℝ) ≤ U_el E_star ((toLp4 v) : R2 → ℝ)) ∧
          d = d0 - F_pull / K ∧
          U_el E_star ((toLp4 u) : R2 → ℝ) = U_el E_star ((toLp4 u0) : R2 → ℝ) + F_pull ^ 2 / (2 * K))) ∧
      (∀ u : HdotHalf,
        |(E_star / 2) * @inner ℝ HdotHalf _ u vΩ| ≤
          Real.sqrt (2 * K * U_el E_star ((toLp4 u) : R2 → ℝ))) := by
  have : CompleteSpace HdotHalf := completeSpace_HdotHalf D
  have hdir_closed : ∀ g : R2 → ℝ,
      IsClosed {v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = g x} :=
    fun g => isClosed_of_ae_closed D Ω (fun x t => t = g x) (fun _ => isClosed_singleton)
  have hdir_conv : ∀ g : R2 → ℝ,
      Convex ℝ {v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = g x} := by
    intro g u hu v hv a b _ _ hab
    have h_ae : ∀ᵐ x ∂((volume : Measure R2).restrict Ω),
        ((toLp4 (a • u + b • v)) : R2 → ℝ) x = a * ((toLp4 u) : R2 → ℝ) x + b * ((toLp4 v) : R2 → ℝ) x := by
      rw [toLp4_add, toLp4_smul, toLp4_smul]
      have h1 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_add (a • (toLp4 u)) (b • (toLp4 v)))
      have h2 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_smul a (toLp4 u))
      have h3 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_smul b (toLp4 v))
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1]; dsimp only [Pi.add_apply]; rw [hx2, hx3]; simp [smul_eq_mul]
    filter_upwards [hu, hv, h_ae] with x hxu hxv hcomb
    rw [hcomb, hxu, hxv]; linear_combination g x * hab
  obtain ⟨vΩ, hvΩ_mem, hvΩ_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne_cap (hdir_closed (fun _ => 1)).isComplete
      (hdir_conv (fun _ => 1)) 0
  simp only [zero_sub, norm_neg] at hvΩ_min
  have hvΩ_le : ∀ v : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = 1) → ‖vΩ‖ ≤ ‖v‖ := by
    intro v hv
    rw [hvΩ_min]
    exact ciInf_le (f := fun w : {v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = 1} => ‖w.1‖)
      ⟨0, Set.forall_mem_range.mpr fun w => norm_nonneg w.1⟩ ⟨v, hv⟩
  have hvΩ_ne : vΩ ≠ 0 := by
    intro h0
    have h0_ae : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), ((toLp4 vΩ) : R2 → ℝ) x = 0 := by
      rw [h0, toLp4_zero]; exact ae_restrict_of_ae (Lp.coeFn_zero ℝ 4 (volume : Measure R2))
    have hcontra : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), False := by
      filter_upwards [hvΩ_mem, h0_ae] with x h1 h2
      linarith
    have hvol0 : (volume : Measure R2) Ω = 0 := by
      have := ae_iff.mp hcontra
      simpa [Measure.restrict_apply_univ] using this
    exact (ne_of_gt hΩ_pos) hvol0
  have hvΩ_norm_pos : 0 < ‖vΩ‖ := norm_pos_iff.mpr hvΩ_ne
  set K := 2 * U_el E_star ((toLp4 vΩ) : R2 → ℝ)
  have hK_eq : K = (E_star / 2) * ‖vΩ‖ ^ 2 := by
    dsimp only [K]; rw [U_el_eq_norm_sq (le_of_lt hE) vΩ]; ring
  have hK_pos : 0 < K := by rw [hK_eq]; positivity
  have h_orth_of_min : ∀ (g : R2 → ℝ) (u : HdotHalf),
      (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 u) x = g x) →
      (∀ v : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = g x) → ‖u‖ ≤ ‖v‖) →
      ∀ z : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 z) x = 0) →
      @inner ℝ HdotHalf _ u z = 0 := by
    intro g u hu hu_min z hz
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * @inner ℝ HdotHalf _ u z + t ^ 2 * ‖z‖ ^ 2 := by
      intro t
      have hmem : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 (u + t • z)) x = g x := by
        rw [toLp4_add, toLp4_smul]
        have h1 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_add (toLp4 u) (t • (toLp4 z)))
        have h2 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_smul t (toLp4 z))
        filter_upwards [hu, hz, h1, h2] with x hxu hxz hx1 hx2
        rw [hx1]; dsimp only [Pi.add_apply]; rw [hx2]; simp [smul_eq_mul, hxu, hxz]
      have hle := hu_min (u + t • z) hmem
      have hsq : ‖u‖ ^ 2 ≤ ‖u + t • z‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg (u + t • z)]) hle
      rw [norm_add_sq_real u (t • z), norm_smul, inner_smul_right_H, mul_pow, Real.norm_eq_abs, sq_abs] at hsq
      linarith
    by_contra hne0
    set t0 := -(@inner ℝ HdotHalf _ u z) / (‖z‖ ^ 2 + 1)
    have hq := hquad t0
    have hden : 0 < ‖z‖ ^ 2 + 1 := by positivity
    have hval : 2 * t0 * @inner ℝ HdotHalf _ u z + t0 ^ 2 * ‖z‖ ^ 2 =
        -(@inner ℝ HdotHalf _ u z) ^ 2 * (‖z‖ ^ 2 + 2) / (‖z‖ ^ 2 + 1) ^ 2 := by
      dsimp only [t0]; field_simp [ne_of_gt hden]; ring
    rw [hval] at hq
    have hneg : -(@inner ℝ HdotHalf _ u z) ^ 2 * (‖z‖ ^ 2 + 2) / (‖z‖ ^ 2 + 1) ^ 2 < 0 := by
      have hsq_pos : 0 < (@inner ℝ HdotHalf _ u z) ^ 2 := sq_pos_of_ne_zero hne0
      have hnum : -(@inner ℝ HdotHalf _ u z) ^ 2 * (‖z‖ ^ 2 + 2) < 0 := by nlinarith [sq_nonneg ‖z‖]
      exact div_neg_of_neg_of_pos hnum (by positivity)
    linarith
  obtain ⟨w0, hw0_mem, hw0_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne_h (hdir_closed (fun x => -h x)).isComplete
      (hdir_conv (fun x => -h x)) 0
  simp only [zero_sub, norm_neg] at hw0_min
  have hw0_le : ∀ v : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = -h x) → ‖w0‖ ≤ ‖v‖ := by
    intro v hv
    rw [hw0_min]
    exact ciInf_le (f := fun w : {v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = -h x} => ‖w.1‖)
      ⟨0, Set.forall_mem_range.mpr fun w => norm_nonneg w.1⟩ ⟨v, hv⟩
  set d0 : ℝ := -(@inner ℝ HdotHalf _ w0 vΩ) / ‖vΩ‖ ^ 2
  set u0 : HdotHalf := w0 + d0 • vΩ
  have hu0_orth : @inner ℝ HdotHalf _ u0 vΩ = 0 := by
    dsimp only [u0, d0]
    rw [inner_add_left, inner_smul_left_H, real_inner_self_eq_norm_sq]
    have hne : ‖vΩ‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hvΩ_norm_pos)
    field_simp [hne]; ring
  have hu0_mem : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 u0) x = d0 - h x := by
    dsimp only [u0]
    rw [toLp4_add, toLp4_smul]
    have h1 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_add (toLp4 w0) (d0 • (toLp4 vΩ)))
    have h2 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_smul d0 (toLp4 vΩ))
    filter_upwards [hw0_mem, hvΩ_mem, h1, h2] with x hxw hxv hx1 hx2
    rw [hx1]; dsimp only [Pi.add_apply]; rw [hx2]; simp [smul_eq_mul, hxw, hxv]; ring
  have hvΩ_orth_zero : ∀ z : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 z) x = 0) →
      @inner ℝ HdotHalf _ vΩ z = 0 :=
    h_orth_of_min (fun _ => 1) vΩ hvΩ_mem hvΩ_le
  have hw0_orth_zero : ∀ z : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 z) x = 0) →
      @inner ℝ HdotHalf _ w0 z = 0 :=
    h_orth_of_min (fun x => -h x) w0 hw0_mem hw0_le
  have hu0_orth_zero : ∀ z : HdotHalf, (∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 z) x = 0) →
      @inner ℝ HdotHalf _ u0 z = 0 := by
    intro z hz
    dsimp only [u0]
    rw [inner_add_left, inner_smul_left_H, hw0_orth_zero z hz, hvΩ_orth_zero z hz]
    ring
  refine ⟨vΩ, hvΩ_mem, fun v hv => ?_, hK_pos, ?_, ?_⟩
  · rw [U_el_eq_norm_sq (le_of_lt hE), U_el_eq_norm_sq (le_of_lt hE)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sq_le_sq' (by linarith [norm_nonneg vΩ, norm_nonneg v]) (hvΩ_le v hv)
  · refine ⟨d0, u0, hu0_mem, ?_, hu0_orth, ?_⟩
    · intro d v hv
      let u := u0 + (d - d0) • vΩ
      let z := v - u
      have hu_mem : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 u) x = d - h x := by
        dsimp only [u]; rw [toLp4_add, toLp4_smul]
        have h1 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_add (toLp4 u0) ((d - d0) • (toLp4 vΩ)))
        have h2 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_smul (d - d0) (toLp4 vΩ))
        filter_upwards [hu0_mem, hvΩ_mem, h1, h2] with x hxu hxv hx1 hx2
        rw [hx1]; dsimp only [Pi.add_apply]; rw [hx2]; simp [smul_eq_mul, hxu, hxv]
      have hz0 : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 z) x = 0 := by
        dsimp only [z]; rw [toLp4_sub]
        have h1 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_sub (toLp4 v) (toLp4 u))
        filter_upwards [hv, hu_mem, h1] with x hxv hxu hx1
        rw [hx1]; dsimp only [Pi.sub_apply]; linarith
      have huv : v = u + z := by simp [z]
      have huz : @inner ℝ HdotHalf _ u z = 0 := by
        dsimp only [u]
        rw [inner_add_left, inner_smul_left_H, hu0_orth_zero z hz0, hvΩ_orth_zero z hz0]; ring
      rw [U_el_eq_norm_sq (le_of_lt hE), U_el_eq_norm_sq (le_of_lt hE)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [huv, norm_add_sq_real u z, huz]
      have hu_sq : ‖u‖ ^ 2 = ‖u0‖ ^ 2 + (d - d0) ^ 2 * ‖vΩ‖ ^ 2 := by
        dsimp only [u]
        rw [norm_add_sq_real u0 ((d - d0) • vΩ), norm_smul, inner_smul_right_H, hu0_orth, mul_pow,
            Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [sq_nonneg ‖z‖, sq_nonneg (d - d0), sq_nonneg ‖vΩ‖]
    · intro d u F_pull
      have hu_mem : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 u) x = d - h x := by
        dsimp only [u]; rw [toLp4_add, toLp4_smul]
        have h1 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_add (toLp4 u0) ((d - d0) • (toLp4 vΩ)))
        have h2 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_smul (d - d0) (toLp4 vΩ))
        filter_upwards [hu0_mem, hvΩ_mem, h1, h2] with x hxu hxv hx1 hx2
        rw [hx1]; dsimp only [Pi.add_apply]; rw [hx2]; simp [smul_eq_mul, hxu, hxv]
      have hF_eq : F_pull = -((d - d0) * K) := by
        dsimp only [F_pull, u]
        rw [inner_add_left, inner_smul_left_H, hu0_orth, real_inner_self_eq_norm_sq, hK_eq]
        ring
      have hd_eq : d = d0 - F_pull / K := by
        rw [hF_eq]; field_simp [ne_of_gt hK_pos]; ring
      refine ⟨hu_mem, ?_, hd_eq, ?_⟩
      · intro v hv
        let z := v - u
        have hz0 : ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 z) x = 0 := by
          dsimp only [z]; rw [toLp4_sub]
          have h1 := ae_restrict_of_ae (s := Ω) (Lp.coeFn_sub (toLp4 v) (toLp4 u))
          filter_upwards [hv, hu_mem, h1] with x hxv hxu hx1
          rw [hx1]; dsimp only [Pi.sub_apply]; linarith
        have huv : v = u + z := by simp [z]
        have huz : @inner ℝ HdotHalf _ u z = 0 := by
          dsimp only [u]
          rw [inner_add_left, inner_smul_left_H, hu0_orth_zero z hz0, hvΩ_orth_zero z hz0]; ring
        rw [U_el_eq_norm_sq (le_of_lt hE), U_el_eq_norm_sq (le_of_lt hE)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [huv, norm_add_sq_real u z, huz]
        nlinarith [sq_nonneg ‖z‖]
      · rw [U_el_eq_norm_sq (le_of_lt hE) u, U_el_eq_norm_sq (le_of_lt hE) u0,
            show 2 * U_el E_star ((toLp4 vΩ) : R2 → ℝ) = K from rfl]
        have hu_sq : ‖u‖ ^ 2 = ‖u0‖ ^ 2 + (d - d0) ^ 2 * ‖vΩ‖ ^ 2 := by
          dsimp only [u]
          rw [norm_add_sq_real u0 ((d - d0) • vΩ), norm_smul, inner_smul_right_H, hu0_orth, mul_pow,
              Real.norm_eq_abs, sq_abs]
          ring
        rw [hu_sq, hF_eq, hK_eq]
        have hne : E_star * ‖vΩ‖ ^ 2 ≠ 0 := by positivity
        field_simp [hne]; ring
  · intro u
    have hcs : |@inner ℝ HdotHalf _ u vΩ| ≤ ‖u‖ * ‖vΩ‖ := abs_real_inner_le_norm u vΩ
    rw [abs_mul, abs_of_pos (by positivity : 0 < E_star / 2),
        U_el_eq_norm_sq (le_of_lt hE) u,
        show 2 * U_el E_star ((toLp4 vΩ) : R2 → ℝ) = K from rfl, hK_eq]
    have hrad : 2 * (E_star / 2 * ‖vΩ‖ ^ 2) * (E_star / 4 * ‖u‖ ^ 2) =
        ((E_star / 2) * ‖u‖ * ‖vΩ‖) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (by positivity [norm_nonneg u, norm_nonneg vΩ])]
    have hmul := mul_le_mul_of_nonneg_left hcs (show 0 ≤ E_star / 2 by positivity)
    linarith

/-- **Theorem 1(b) FULL — Unique $\dot{H}^{1/2}(\mathbb{R}^2)$ Signorini Obstacle Minimizer,
Variational Inequality (Compressive Reaction Positivity), Exact $\lambda$-Scaling, and
Unconditional $\alpha$-Homogeneous Signorini Power Law $U_{\mathrm{el}} = \frac{\alpha}{2\alpha+1} F d$:**
1. **Unique Signorini obstacle minimizer** $u^* \in \mathcal{K}(h, d) = \{v \in \dot{H}^{1/2}(\mathbb{R}^2) :
   v \ge d - h \text{ a.e.}\}$ via Hilbert convex projection (`exists_unique_obstacle_minimizer`).
2. **Exact Signorini variational inequality:** $\langle u^*, v - u^* \rangle_{\dot{H}^{1/2}} \ge 0$ for every
   $v \in \mathcal{K}(h, d)$, and hence compressive reaction positivity $\langle u^*, z \rangle_{\dot{H}^{1/2}} \ge 0$
   for every nonnegative test displacement $z \in \dot{H}^{1/2}(\mathbb{R}^2)$ ($z \ge 0$ a.e.)!
3. **Exact $\lambda$-scaling** `E_signorini E* d h lam = lam * E_signorini E* d h 1`.
4. **Unconditional $\alpha$-homogeneous Signorini power law & exact virial law (ZERO external PDE inputs!):**
   For any positively $\alpha$-homogeneous indenter $h(c\mathbf{x}) = c^\alpha h(\mathbf{x})$ ($\alpha > 0$)
   and every $d > 0$,
   $$E_{\mathrm{Sig}}(d) = d^{(2\alpha+1)/\alpha}\,E_{\mathrm{Sig}}(1), \qquad
     F(d) = \frac{d}{dd} E_{\mathrm{Sig}}(d) = \frac{2\alpha+1}{\alpha}\,d^{(\alpha+1)/\alpha}\,E_{\mathrm{Sig}}(1),
     \qquad E_{\mathrm{Sig}}(d) = \frac{\alpha}{2\alpha+1}\,F(d)\,d!$$ -/
theorem door2c_thm_1b_signorini_complete {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE) :
    -- (1) Unique Signorini minimizer & exact variational inequality in HdotHalf
    (∀ (h : R2 → ℝ) (d : ℝ),
      let K_obs := {v : HdotHalf | ∀ᵐ x ∂(volume : Measure R2), d - h x ≤ (toLp4 v) x}
      K_obs.Nonempty →
      ∃! u_star : HdotHalf, u_star ∈ K_obs ∧
        (∀ v ∈ K_obs, U_el E_star ((toLp4 u_star) : R2 → ℝ) ≤ U_el E_star ((toLp4 v) : R2 → ℝ)) ∧
        (∀ v ∈ K_obs, 0 ≤ @inner ℝ HdotHalf _ u_star (v - u_star)) ∧
        (∀ z : HdotHalf, (∀ᵐ x ∂(volume : Measure R2), 0 ≤ (toLp4 z) x) →
          0 ≤ @inner ℝ HdotHalf _ u_star z)) ∧
    -- (2) Exact λ-homogeneity of variational Signorini energy
    (∀ (d : ℝ) (h : R2 → ℝ) (lam : ℝ), 0 < lam →
      E_signorini E_star d h lam = lam * E_signorini E_star d h 1) ∧
    -- (3) Unconditional α-homogeneous Signorini power law & exact U_el = (α / (2α+1)) F d!
    (∀ (α : ℝ) (h : R2 → ℝ), 0 < α →
      (∀ (c : ℝ), 0 < c → ∀ x : R2, h (c • x) = c ^ α * h x) →
      ∀ d : ℝ, 0 < d →
        E_signorini E_star d h 1 = d ^ ((2 * α + 1) / α) * E_signorini E_star 1 h 1 ∧
        let F_d := ((2 * α + 1) / α) * d ^ ((α + 1) / α) * E_signorini E_star 1 h 1
        HasDerivAt (fun d' : ℝ => E_signorini E_star d' h 1) F_d d ∧
        E_signorini E_star d h 1 = (α / (2 * α + 1)) * F_d * d) := by
  refine ⟨?_, fun d h lam hlam => E_signorini_scaling E_star d h hlam, ?_⟩
  · intro h d K_obs hne
    have hK_eq : K_obs = {v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Set.univ),
        (fun x => d - h x) x ≤ (toLp4 v) x} := by
      ext v; simp [K_obs]
    have hne' : ({v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Set.univ),
        (fun x => d - h x) x ≤ (toLp4 v) x}).Nonempty := by rwa [← hK_eq]
    obtain ⟨u_star, ⟨hu_mem', hu_min'⟩, hu_uniq'⟩ :=
      exists_unique_obstacle_minimizer D Set.univ (fun x => d - h x) hne'
    have hu_mem : u_star ∈ K_obs := by rwa [hK_eq]
    have hu_min : ∀ v ∈ K_obs, U_el E_star ((toLp4 u_star) : R2 → ℝ) ≤ U_el E_star ((toLp4 v) : R2 → ℝ) :=
      fun v hv => hu_min' v (by rwa [← hK_eq])
    -- Variational inequality: for any v ∈ K_obs and t ∈ (0, 1), u_star + t • (v - u_star) ∈ K_obs!
    have hvi : ∀ v ∈ K_obs, 0 ≤ @inner ℝ HdotHalf _ u_star (v - u_star) := by
      intro v hv
      have hquad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          0 ≤ 2 * t * @inner ℝ HdotHalf _ u_star (v - u_star) + t ^ 2 * ‖v - u_star‖ ^ 2 := by
        intro t ht0 ht1
        have hmem_t : u_star + t • (v - u_star) ∈ K_obs := by
          have hrew : u_star + t • (v - u_star) = (1 - t) • u_star + t • v := by
            module
          rw [hrew]
          show ∀ᵐ x ∂(volume : Measure R2), d - h x ≤ (toLp4 ((1 - t) • u_star + t • v)) x
          rw [toLp4_add, toLp4_smul, toLp4_smul]
          have h1 := Lp.coeFn_add ((1 - t) • (toLp4 u_star)) (t • (toLp4 v))
          have h2 := Lp.coeFn_smul (1 - t) (toLp4 u_star)
          have h3 := Lp.coeFn_smul t (toLp4 v)
          filter_upwards [hu_mem, hv, h1, h2, h3] with x hxu hxv hx1 hx2 hx3
          rw [hx1]; dsimp only [Pi.add_apply]; rw [hx2, hx3]; simp only [Pi.smul_apply, smul_eq_mul]
          have h1' := mul_le_mul_of_nonneg_left hxu (show 0 ≤ 1 - t by linarith)
          have h2' := mul_le_mul_of_nonneg_left hxv ht0
          linarith
        have hU := hu_min _ hmem_t
        rw [U_el_eq_norm_sq (le_of_lt hE), U_el_eq_norm_sq (le_of_lt hE)] at hU
        have hsq : ‖u_star‖ ^ 2 ≤ ‖u_star + t • (v - u_star)‖ ^ 2 := by nlinarith
        rw [norm_add_sq_real u_star (t • (v - u_star)), norm_smul, inner_smul_right_H,
            mul_pow, Real.norm_of_nonneg ht0] at hsq
        linarith
      by_contra hneg
      push Not at hneg
      set t0 := min (1 : ℝ) (-(@inner ℝ HdotHalf _ u_star (v - u_star)) / (‖v - u_star‖ ^ 2 + 1))
      have ht0_pos : 0 < t0 := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
      have ht0_le1 : t0 ≤ 1 := min_le_left _ _
      have ht0_le2 : t0 ≤ -(@inner ℝ HdotHalf _ u_star (v - u_star)) / (‖v - u_star‖ ^ 2 + 1) := min_le_right _ _
      have hq := hquad t0 (le_of_lt ht0_pos) ht0_le1
      have hmul := mul_le_mul_of_nonneg_right ht0_le2 (show 0 ≤ ‖v - u_star‖ ^ 2 + 1 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      have h1 : t0 * ‖v - u_star‖ ^ 2 < -(@inner ℝ HdotHalf _ u_star (v - u_star)) := by nlinarith
      have h2 : t0 * (2 * @inner ℝ HdotHalf _ u_star (v - u_star) + t0 * ‖v - u_star‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg ht0_pos (by linarith)
      nlinarith
    have hcomp : ∀ z : HdotHalf, (∀ᵐ x ∂(volume : Measure R2), 0 ≤ (toLp4 z) x) →
        0 ≤ @inner ℝ HdotHalf _ u_star z := by
      intro z hz
      have hmem : u_star + z ∈ K_obs := by
        show ∀ᵐ x ∂(volume : Measure R2), d - h x ≤ (toLp4 (u_star + z)) x
        rw [toLp4_add]
        have h1 := Lp.coeFn_add (toLp4 u_star) (toLp4 z)
        filter_upwards [hu_mem, hz, h1] with x hxu hxz hx1
        rw [hx1]; dsimp only [Pi.add_apply]; linarith
      simpa using hvi (u_star + z) hmem
    refine ⟨u_star, ⟨hu_mem, hu_min, hvi, hcomp⟩, ?_⟩
    rintro v ⟨hv_mem, hv_min, _, _⟩
    exact hu_uniq' v ⟨by rwa [← hK_eq], fun w hw => hv_min w (by rwa [hK_eq])⟩
  · -- Part (3): Unconditional α-homogeneous Signorini power law E_signorini d = d^((2α+1)/α) * E_signorini 1!
    intro α h hα hhom
    have hpow_enn : ∀ d : ℝ, 0 < d →
        E_signoriniENN E_star d h 1 = ENNReal.ofReal (d ^ ((2 * α + 1) / α)) * E_signoriniENN E_star 1 h 1 := by
      intro d hd
      set c : ℝ := d ^ (1 / α)
      have hc : 0 < c := Real.rpow_pos_of_pos hd _
      have hc_α : c ^ α = d := by
        dsimp only [c]; rw [← Real.rpow_mul (le_of_lt hd), one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
      have hfac_eq : d ^ ((2 * α + 1) / α) = d ^ 2 * c := by
        dsimp only [c]
        have hsplit : (2 * α + 1) / α = (2 : ℝ) + 1 / α := by field_simp [ne_of_gt hα]
        rw [hsplit, Real.rpow_add hd, Real.rpow_two]
      -- Scaling U_elENN under v ↦ (fun x => a * v (b • x)) for a > 0, b > 0!
      have hU_scale_ab : ∀ (a b : ℝ), 0 < a → 0 < b → ∀ v : R2 → ℝ,
          U_elENN E_star (fun x => a * v (b • x)) =
            ENNReal.ofReal (a ^ 2 * b⁻¹) * U_elENN E_star v := by
        intro a b ha hb v
        have h1 : U_elENN E_star (fun x => a * v (b • x)) =
            ENNReal.ofReal (a ^ 2) * U_elENN E_star (dilate b v) := by
          unfold U_elENN U_gagENN gagliardoEnergyENN dilate
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (a ^ 2)), mul_assoc]
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg a)]
          congr 1; ring
        rw [h1, U_elENN_dilate E_star v hb, ← mul_assoc,
            ← ENNReal.ofReal_mul (sq_nonneg a)]
      -- Helper: MemLp under v ↦ (fun x => a * v (b • x))
      have hmemLp_ab : ∀ (a b : ℝ), 0 < a → 0 < b → ∀ v : R2 → ℝ,
          Measurable v → MemLp v 4 volume → MemLp (fun x => a * v (b • x)) 4 volume := by
        intro a b _ hb v hv_m hv
        have hdil : MemLp (dilate b v) 4 volume := memLp_dilate hb hv_m hv
        simpa [dilate] using hdil.const_mul a
      unfold E_signoriniENN
      refine le_antisymm ?_ ?_
      · -- LHS ≤ RHS: show (d^p)⁻¹ * LHS ≤ RHS, then multiply by d^p!
        have hpos_fac : 0 < d ^ ((2 * α + 1) / α) := Real.rpow_pos_of_pos hd _
        have hinv_le : ENNReal.ofReal ((d ^ ((2 * α + 1) / α))⁻¹) *
            (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
              (_ : ∀ x : R2, d - h ((1 : ℝ)⁻¹ • x) ≤ v x), U_elENN E_star v) ≤
            (⨅ (w : R2 → ℝ) (_ : Measurable w) (_ : MemLp w 4 volume)
              (_ : ∀ x : R2, 1 - h ((1 : ℝ)⁻¹ • x) ≤ w x), U_elENN E_star w) := by
          refine le_iInf fun w => le_iInf fun hw_m => le_iInf fun hw_lp => le_iInf fun hw_obs => ?_
          let u : R2 → ℝ := fun x => d * w (c⁻¹ • x)
          have hu_m : Measurable u := measurable_const.mul (hw_m.comp (measurable_const_smul c⁻¹))
          have hu_lp : MemLp u 4 volume := hmemLp_ab d c⁻¹ hd (inv_pos.mpr hc) w hw_m hw_lp
          have hu_obs : ∀ x : R2, d - h ((1 : ℝ)⁻¹ • x) ≤ u x := by
            intro x
            simp only [inv_one, one_smul, u]
            have hx := hw_obs (c⁻¹ • x)
            simp only [inv_one, one_smul] at hx
            have hh_eq : h (c⁻¹ • x) = d⁻¹ * h x := by
              have h1 := hhom c hc (c⁻¹ • x)
              rw [smul_inv_smul₀ (ne_of_gt hc), hc_α] at h1
              rw [h1]; field_simp [ne_of_gt hd]
            have hmul := mul_le_mul_of_nonneg_left hx (le_of_lt hd)
            rw [hh_eq] at hmul
            have hrew : d * (1 - d⁻¹ * h x) = d - h x := by field_simp [ne_of_gt hd]
            linarith
          have hle : (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
              (_ : ∀ x : R2, d - h ((1 : ℝ)⁻¹ • x) ≤ v x), U_elENN E_star v) ≤ U_elENN E_star u :=
            iInf_le_of_le u (iInf_le_of_le hu_m (iInf_le_of_le hu_lp (iInf_le _ hu_obs)))
          have hmul_le := mul_le_mul' (le_refl (ENNReal.ofReal ((d ^ ((2 * α + 1) / α))⁻¹))) hle
          rw [hU_scale_ab d c⁻¹ hd (inv_pos.mpr hc) w, inv_inv, ← hfac_eq, ← mul_assoc,
              ← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hpos_fac)),
              inv_mul_cancel₀ (ne_of_gt hpos_fac), ENNReal.ofReal_one, one_mul] at hmul_le
          exact hmul_le
        have hmul_back := mul_le_mul' (le_refl (ENNReal.ofReal (d ^ ((2 * α + 1) / α)))) hinv_le
        rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hpos_fac),
            mul_inv_cancel₀ (ne_of_gt hpos_fac), ENNReal.ofReal_one, one_mul] at hmul_back
        exact hmul_back
      · -- RHS ≤ LHS: pull back any u ∈ Adm(d) to w(y) = d⁻¹ * u(c • y) ∈ Adm(1)!
        refine le_iInf fun u => le_iInf fun hu_m => le_iInf fun hu_lp => le_iInf fun hu_obs => ?_
        let w : R2 → ℝ := fun y => d⁻¹ * u (c • y)
        have hw_m : Measurable w := measurable_const.mul (hu_m.comp (measurable_const_smul c))
        have hw_lp : MemLp w 4 volume := hmemLp_ab d⁻¹ c (inv_pos.mpr hd) hc u hu_m hu_lp
        have hw_obs : ∀ y : R2, 1 - h ((1 : ℝ)⁻¹ • y) ≤ w y := by
          intro y
          simp only [inv_one, one_smul, w]
          have hy := hu_obs (c • y)
          simp only [inv_one, one_smul] at hy
          have hh_eq : h (c • y) = d * h y := by rw [hhom c hc y, hc_α]
          rw [hh_eq] at hy
          have hmul := mul_le_mul_of_nonneg_left hy (le_of_lt (inv_pos.mpr hd))
          have hrew : d⁻¹ * (d - d * h y) = 1 - h y := by field_simp [ne_of_gt hd]
          linarith
        have hle : (⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
            (_ : ∀ y : R2, 1 - h ((1 : ℝ)⁻¹ • y) ≤ v y), U_elENN E_star v) ≤ U_elENN E_star w :=
          iInf_le_of_le w (iInf_le_of_le hw_m (iInf_le_of_le hw_lp (iInf_le _ hw_obs)))
        have hmul_le := mul_le_mul' (le_refl (ENNReal.ofReal (d ^ ((2 * α + 1) / α)))) hle
        rw [hU_scale_ab d⁻¹ c (inv_pos.mpr hd) hc u, ← mul_assoc,
            ← ENNReal.ofReal_mul (le_of_lt (Real.rpow_pos_of_pos hd _))] at hmul_le
        have hprod1 : d ^ ((2 * α + 1) / α) * ((d⁻¹) ^ 2 * c⁻¹) = 1 := by
          rw [hfac_eq]; field_simp [ne_of_gt hd, ne_of_gt hc]
        rw [hprod1, ENNReal.ofReal_one, one_mul] at hmul_le
        exact hmul_le
    have hpow_real : ∀ d : ℝ, 0 < d →
        E_signorini E_star d h 1 = d ^ ((2 * α + 1) / α) * E_signorini E_star 1 h 1 := by
      intro d hd
      unfold E_signorini
      rw [hpow_enn d hd, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (le_of_lt (Real.rpow_pos_of_pos hd _))]
    intro d hd
    have hval := hpow_real d hd
    refine ⟨hval, ?_, ?_⟩
    · have hder : HasDerivAt (fun d' : ℝ => d' ^ ((2 * α + 1) / α) * E_signorini E_star 1 h 1)
          (((2 * α + 1) / α) * d ^ ((2 * α + 1) / α - 1) * E_signorini E_star 1 h 1) d :=
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hd))).mul_const (E_signorini E_star 1 h 1)
      have hexp : (2 * α + 1) / α - 1 = (α + 1) / α := by field_simp [ne_of_gt hα]; ring
      rw [hexp] at hder
      apply hder.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hd] with d' hd'
      exact hpow_real d' hd'
    · rw [hval]
      have hpow_add : d ^ ((α + 1) / α) * d = d ^ ((2 * α + 1) / α) := by
        conv_lhs => arg 2; rw [← Real.rpow_one d]
        rw [← Real.rpow_add hd]
        congr 1; field_simp [ne_of_gt hα]; ring
      have h2a : 2 * α + 1 ≠ 0 := by positivity
      have hane : α ≠ 0 := ne_of_gt hα
      calc d ^ ((2 * α + 1) / α) * E_signorini E_star 1 h 1
          = (α / (2 * α + 1)) * (((2 * α + 1) / α) * (d ^ ((α + 1) / α) * d) * E_signorini E_star 1 h 1) := by
              rw [hpow_add]; field_simp [h2a, hane]
        _ = (α / (2 * α + 1)) * (((2 * α + 1) / α) * d ^ ((α + 1) / α) * E_signorini E_star 1 h 1) * d := by ring

/-! ### Pure Real-Space Bridges (`R2 → ℝ` + `U_el` + `B_el`) for `RegistryChallenge.lean` -/

/-- Any measurable $f \in L^4(\mathbb{R}^2)$ with finite Gagliardo energy induces an element
`ofFunc` of `HdotHalf` whose `toLp4` agrees a.e. with `f`. -/
theorem exists_HdotHalf_of_func {f : R2 → ℝ} (hf_m : Measurable f) (hf_lp : MemLp f 4 volume)
    (hf_gag : gagliardoEnergyENN Set.univ f < ⊤) :
    ∃ u : HdotHalf, ((toLp4 u) : R2 → ℝ) =ᵐ[volume] f := by
  have hdiff_m : Measurable (fun p : R2 × R2 => f p.1 - f p.2) :=
    (hf_m.comp measurable_fst).sub (hf_m.comp measurable_snd)
  have hnorm_lt : eLpNorm (fun p : R2 × R2 => f p.1 - f p.2) 2 gagliardoProdMeasure < ⊤ := by
    have hsq := eLpNorm_diff_sq_eq_gagliardoEnergyENN hf_m
    have hrhs_lt : ENNReal.ofReal (1 / (4 * Real.pi)) * gagliardoEnergyENN Set.univ f < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_gag
    rw [← hsq] at hrhs_lt
    by_contra hge
    have htop : eLpNorm (fun p : R2 × R2 => f p.1 - f p.2) 2 gagliardoProdMeasure = ⊤ :=
      top_le_iff.mp (not_lt.mp hge)
    rw [htop] at hrhs_lt
    simp at hrhs_lt
  have hmem2 : MemLp (fun p : R2 × R2 => f p.1 - f p.2) 2 gagliardoProdMeasure := by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ENNReal) ≤ 2)]
    exact hnorm_lt
  let w : Lp ℝ 2 gagliardoProdMeasure := hmem2.toLp (fun p => f p.1 - f p.2)
  let f4 : Lp ℝ 4 (volume : Measure R2) := hf_lp.toLp f
  have hf4_ae : (f4 : R2 → ℝ) =ᵐ[volume] f := hf_lp.coeFn_toLp
  have hw_ae : (w : R2 × R2 → ℝ) =ᵐ[gagliardoProdMeasure] (fun p => f p.1 - f p.2) := hmem2.coeFn_toLp
  have hdiff_f4 : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure,
      (w : R2 × R2 → ℝ) p = (f4 : R2 → ℝ) p.1 - (f4 : R2 → ℝ) p.2 := by
    have h1 := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hf4_ae)
    have h2 := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hf4_ae)
    filter_upwards [hw_ae, h1, h2] with p hwp h1p h2p
    rw [hwp, h1p, h2p]
  let u : HdotHalf := ⟨w, ⟨f4, hdiff_f4⟩⟩
  have hto : toLp4 u = f4 := toLp4_eq_of_diff hdiff_f4
  exact ⟨u, by rw [hto]; exact hf4_ae⟩

/-- Measurable $L^4$ representative of `u : HdotHalf` with finite Gagliardo energy. -/
noncomputable def reprFunc (u : HdotHalf) : R2 → ℝ :=
  (Lp.aestronglyMeasurable (toLp4 u)).mk ((toLp4 u) : R2 → ℝ)

theorem reprFunc_measurable (u : HdotHalf) : Measurable (reprFunc u) :=
  (Lp.aestronglyMeasurable (toLp4 u)).measurable_mk

theorem reprFunc_ae_eq (u : HdotHalf) : reprFunc u =ᵐ[volume] ((toLp4 u) : R2 → ℝ) :=
  (Lp.aestronglyMeasurable (toLp4 u)).ae_eq_mk.symm

theorem reprFunc_memLp (u : HdotHalf) : MemLp (reprFunc u) 4 volume :=
  (Lp.memLp (toLp4 u)).ae_eq (reprFunc_ae_eq u).symm

theorem gagliardo_integrable_of_ae_toLp4 {u : HdotHalf} {f : R2 → ℝ}
    (hf_m : Measurable f) (hf_ae : f =ᵐ[volume] ((toLp4 u) : R2 → ℝ)) :
    Integrable (fun p : R2 × R2 => (f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) := by
  have hmeas : Measurable (fun p : R2 × R2 => (f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) :=
    (((hf_m.comp measurable_fst).sub (hf_m.comp measurable_snd)).pow_const 2).div
      (((measurable_fst.sub measurable_snd).norm).pow_const 3)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity)]
  rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
  suffices hgag_lt : gagliardoEnergyENN Set.univ f < ⊤ by
    simpa [gagliardoEnergyENN] using hgag_lt
  have hdiff_ae : ∀ᵐ p : R2 × R2 ∂gagliardoProdMeasure,
      ((u : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) p = f p.1 - f p.2 := by
    have h1 := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hf_ae)
    have h2 := ae_gagliardo_of_ae_prod (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hf_ae)
    filter_upwards [(diff_eq u), h1, h2] with p hp h1p h2p
    rw [hp, ← h1p, ← h2p]
  have hnorm_sq : (eLpNorm (fun p : R2 × R2 => f p.1 - f p.2) 2 gagliardoProdMeasure) ^ 2 =
      ENNReal.ofReal (1 / (4 * Real.pi)) * gagliardoEnergyENN Set.univ f :=
    eLpNorm_diff_sq_eq_gagliardoEnergyENN hf_m
  have hfin : (eLpNorm (fun p : R2 × R2 => f p.1 - f p.2) 2 gagliardoProdMeasure) ^ 2 < ⊤ := by
    have hdiff_eq : (fun p : R2 × R2 => f p.1 - f p.2) =ᵐ[gagliardoProdMeasure]
        ((u : Lp ℝ 2 gagliardoProdMeasure) : R2 × R2 → ℝ) :=
      hdiff_ae.mono fun p hp => hp.symm
    rw [eLpNorm_congr_ae hdiff_eq]
    exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top u.1)
  rw [hnorm_sq] at hfin
  by_contra hge
  have htop : gagliardoEnergyENN Set.univ f = ⊤ := top_le_iff.mp (not_lt.mp hge)
  rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (4 * Real.pi))))] at hfin
  exact lt_irrefl ⊤ hfin

theorem gagliardoEnergyENN_lt_top_of_ae_toLp4 {u : HdotHalf} {f : R2 → ℝ}
    (hf_m : Measurable f) (hf_ae : f =ᵐ[volume] ((toLp4 u) : R2 → ℝ)) :
    gagliardoEnergyENN Set.univ f < ⊤ := by
  have hint := gagliardo_integrable_of_ae_toLp4 hf_m hf_ae
  have hmeas : Measurable (fun p : R2 × R2 => (f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) :=
    (((hf_m.comp measurable_fst).sub (hf_m.comp measurable_snd)).pow_const 2).div
      (((measurable_fst.sub measurable_snd).norm).pow_const 3)
  have hfin := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity)).mp hint.2
  rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable] at hfin
  simpa [gagliardoEnergyENN] using hfin

theorem U_el_eq_of_ae_toLp4 {E_star : ℝ} (hE : 0 ≤ E_star) {u : HdotHalf} {f : R2 → ℝ}
    (hf_ae : f =ᵐ[volume] ((toLp4 u) : R2 → ℝ)) :
    U_el E_star f = (E_star / 4) * ‖u‖ ^ 2 := by
  rw [← U_el_eq_norm_sq hE u]
  unfold U_el U_gag U_gagENN gagliardoEnergyENN
  simp only [Measure.restrict_univ]
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [hf_ae] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hf_ae] with y hy
  rw [hx, hy]

/-- Exact link between `Core.lean`'s real-space bilinear form `B_el` and `HdotHalf`'s Hilbert inner product! -/
theorem B_el_eq_inner_of_ae_toLp4 {E_star : ℝ} (hE : 0 < E_star) {u v : HdotHalf} {f g : R2 → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_ae : f =ᵐ[volume] ((toLp4 u) : R2 → ℝ)) (hg_ae : g =ᵐ[volume] ((toLp4 v) : R2 → ℝ)) :
    B_el E_star f g = (E_star / 2) * @inner ℝ HdotHalf _ u v := by
  have hf_int := gagliardo_integrable_of_ae_toLp4 hf_m hf_ae
  have hg_int := gagliardo_integrable_of_ae_toLp4 hg_m hg_ae
  have hcross_m : Measurable (fun p : R2 × R2 => ((f p.1 - f p.2) * (g p.1 - g p.2)) / ‖p.1 - p.2‖ ^ 3) :=
    (((hf_m.comp measurable_fst).sub (hf_m.comp measurable_snd)).mul
      ((hg_m.comp measurable_fst).sub (hg_m.comp measurable_snd))).div
      (((measurable_fst.sub measurable_snd).norm).pow_const 3)
  have hcross_int : Integrable (fun p : R2 × R2 => ((f p.1 - f p.2) * (g p.1 - g p.2)) / ‖p.1 - p.2‖ ^ 3)
      (volume.prod volume) := by
    refine ((hf_int.add hg_int).const_mul (1 / 2 : ℝ)).mono' hcross_m.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    dsimp only [Pi.add_apply]
    rw [← add_div, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (pow_nonneg (norm_nonneg _) 3)
    have hsq : 0 ≤ (|f p.1 - f p.2| - |g p.1 - g p.2|) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs, sq_abs] at hsq
    rw [abs_mul]; linarith
  have hU_bochner : ∀ (w : R2 → ℝ), Measurable w →
      Integrable (fun p : R2 × R2 => (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) (volume.prod volume) →
      U_el E_star w = (E_star / (16 * Real.pi)) *
        ∫ p : R2 × R2, (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume) := by
    intro w hw_m hw_int
    unfold U_el U_gag U_gagENN gagliardoEnergyENN
    simp only [Measure.restrict_univ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    have hpm : Measurable (fun p : R2 × R2 => ENNReal.ofReal ((w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3)) :=
      ((((hw_m.comp measurable_fst).sub (hw_m.comp measurable_snd)).pow_const 2).div
        (((measurable_fst.sub measurable_snd).norm).pow_const 3)).ennreal_ofReal
    rw [← lintegral_prod _ hpm.aemeasurable]
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => by positivity)
      hw_int.aestronglyMeasurable).symm
  have hfg_ae : (fun x => f x + g x) =ᵐ[volume] ((toLp4 (u + v)) : R2 → ℝ) := by
    rw [toLp4_add]
    filter_upwards [hf_ae, hg_ae, Lp.coeFn_add (toLp4 u) (toLp4 v)] with x hx hy hadd
    rw [hadd]; dsimp only [Pi.add_apply]; rw [hx, hy]
  have hfg_int := gagliardo_integrable_of_ae_toLp4 (hf_m.add hg_m) hfg_ae
  have hU_sum_eq : U_el E_star (fun x => f x + g x) =
      U_el E_star f + B_el E_star f g + U_el E_star g := by
    rw [hU_bochner (fun x => f x + g x) (hf_m.add hg_m) hfg_int,
        hU_bochner f hf_m hf_int, hU_bochner g hg_m hg_int]
    unfold B_el
    rw [← integral_prod _ hcross_int]
    have hpt : (fun p : R2 × R2 => ((f p.1 + g p.1) - (f p.2 + g p.2)) ^ 2 / ‖p.1 - p.2‖ ^ 3) =
        fun p : R2 × R2 =>
          ((f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
            2 * (((f p.1 - f p.2) * (g p.1 - g p.2)) / ‖p.1 - p.2‖ ^ 3)) +
            (g p.1 - g p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 := by
      ext p; ring
    have hadd1 : Integrable (fun p : R2 × R2 =>
        (f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
          2 * (((f p.1 - f p.2) * (g p.1 - g p.2)) / ‖p.1 - p.2‖ ^ 3)) (volume.prod volume) :=
      hf_int.add (hcross_int.const_mul 2)
    have hsplit1 : ∫ p : R2 × R2,
        (((f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
          2 * (((f p.1 - f p.2) * (g p.1 - g p.2)) / ‖p.1 - p.2‖ ^ 3)) +
          (g p.1 - g p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3) ∂(volume.prod volume) =
        (∫ p : R2 × R2,
          ((f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
            2 * (((f p.1 - f p.2) * (g p.1 - g p.2)) / ‖p.1 - p.2‖ ^ 3)) ∂(volume.prod volume)) +
        ∫ p : R2 × R2, (g p.1 - g p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume) :=
      integral_add hadd1 hg_int
    have hsplit2 : ∫ p : R2 × R2,
        ((f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 +
          2 * (((f p.1 - f p.2) * (g p.1 - g p.2)) / ‖p.1 - p.2‖ ^ 3)) ∂(volume.prod volume) =
        (∫ p : R2 × R2, (f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 ∂(volume.prod volume)) +
        ∫ p : R2 × R2, 2 * (((f p.1 - f p.2) * (g p.1 - g p.2)) / ‖p.1 - p.2‖ ^ 3) ∂(volume.prod volume) :=
      integral_add hf_int (hcross_int.const_mul 2)
    rw [hpt, hsplit1, hsplit2, integral_const_mul]
    ring
  rw [U_el_eq_of_ae_toLp4 (le_of_lt hE) hfg_ae, U_el_eq_of_ae_toLp4 (le_of_lt hE) hf_ae,
      U_el_eq_of_ae_toLp4 (le_of_lt hE) hg_ae, norm_add_sq_real u v] at hU_sum_eq
  linarith

/-- **Pure Real-Space Theorem 1(b) Projection and Scaling (Zero `HdotHalf` Wrapper in Statement!):**
Stated strictly in terms of `Core.lean` (`R2 → ℝ`, `Measurable`, `MemLp · 4 volume`,
`gagliardoEnergyENN`, `U_el`, `B_el`, `E_signorini`) and proved from `door2c_thm_1b_signorini_complete`! -/
theorem door2c_thm_1b_signorini_real {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE) :
    -- (1) Unique Signorini minimizer (up to a.e. equality) & exact variational inequality in real space
    (∀ (h : R2 → ℝ) (d : ℝ),
      (∃ v0 : R2 → ℝ, Measurable v0 ∧ MemLp v0 4 volume ∧ gagliardoEnergyENN Set.univ v0 < ⊤ ∧
        ∀ᵐ x ∂volume, d - h x ≤ v0 x) →
      ∃ u_star : R2 → ℝ,
        Measurable u_star ∧ MemLp u_star 4 volume ∧ gagliardoEnergyENN Set.univ u_star < ⊤ ∧
        (∀ᵐ x ∂volume, d - h x ≤ u_star x) ∧
        (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
          (∀ᵐ x ∂volume, d - h x ≤ v x) →
          U_el E_star u_star ≤ U_el E_star v ∧
          0 ≤ B_el E_star u_star (fun x => v x - u_star x) ∧
          (U_el E_star v ≤ U_el E_star u_star → v =ᵐ[volume] u_star)) ∧
        (∀ z : R2 → ℝ, Measurable z → MemLp z 4 volume → gagliardoEnergyENN Set.univ z < ⊤ →
          (∀ᵐ x ∂volume, 0 ≤ z x) → 0 ≤ B_el E_star u_star z)) ∧
    -- (2) Exact λ-homogeneity of variational Signorini energy
    (∀ (d : ℝ) (h : R2 → ℝ) (lam : ℝ), 0 < lam →
      E_signorini E_star d h lam = lam * E_signorini E_star d h 1) ∧
    -- (3) Unconditional α-homogeneous Signorini power law & exact U_el = (α / (2α+1)) F d!
    (∀ (α : ℝ) (h : R2 → ℝ), 0 < α →
      (∀ (c : ℝ), 0 < c → ∀ x : R2, h (c • x) = c ^ α * h x) →
      ∀ d : ℝ, 0 < d →
        E_signorini E_star d h 1 = d ^ ((2 * α + 1) / α) * E_signorini E_star 1 h 1 ∧
        let F_d := ((2 * α + 1) / α) * d ^ ((α + 1) / α) * E_signorini E_star 1 h 1
        HasDerivAt (fun d' : ℝ => E_signorini E_star d' h 1) F_d d ∧
        E_signorini E_star d h 1 = (α / (2 * α + 1)) * F_d * d) := by
  have hfull := door2c_thm_1b_signorini_complete D
  refine ⟨?_, hfull.2.1, hfull.2.2⟩
  intro h d ⟨v0, hv0_m, hv0_lp, hv0_gag, hv0_obs⟩
  obtain ⟨u0, hu0_ae⟩ := exists_HdotHalf_of_func hv0_m hv0_lp hv0_gag
  have hne : ({v : HdotHalf | ∀ᵐ x ∂(volume : Measure R2), d - h x ≤ (toLp4 v) x}).Nonempty :=
    ⟨u0, by filter_upwards [hv0_obs, hu0_ae] with x h1 h2; linarith⟩
  obtain ⟨uH, ⟨huH_mem, huH_min, huH_vi, huH_comp⟩, huH_uniq⟩ := hfull.1 h d hne
  let u_star : R2 → ℝ := reprFunc uH
  have hu_ae : u_star =ᵐ[volume] ((toLp4 uH) : R2 → ℝ) := reprFunc_ae_eq uH
  have hu_m : Measurable u_star := reprFunc_measurable uH
  have hu_lp : MemLp u_star 4 volume := reprFunc_memLp uH
  have hu_gag : gagliardoEnergyENN Set.univ u_star < ⊤ := gagliardoEnergyENN_lt_top_of_ae_toLp4 hu_m hu_ae
  refine ⟨u_star, hu_m, hu_lp, hu_gag, ?_, ?_, ?_⟩
  · filter_upwards [huH_mem, hu_ae] with x h1 h2; linarith
  · intro v hv_m hv_lp hv_gag hv_obs
    obtain ⟨vH, hvH_ae⟩ := exists_HdotHalf_of_func hv_m hv_lp hv_gag
    have hvH_mem : ∀ᵐ x ∂(volume : Measure R2), d - h x ≤ (toLp4 vH) x := by
      filter_upwards [hv_obs, hvH_ae] with x h1 h2; linarith
    have hU_le : U_el E_star u_star ≤ U_el E_star v := by
      rw [U_el_eq_of_ae_toLp4 (le_of_lt hE) hu_ae, U_el_eq_of_ae_toLp4 (le_of_lt hE) hvH_ae.symm]
      have h1 := huH_min vH hvH_mem
      rwa [U_el_eq_norm_sq (le_of_lt hE) uH, U_el_eq_norm_sq (le_of_lt hE) vH] at h1
    have hdiff_ae : (fun x => v x - u_star x) =ᵐ[volume] ((toLp4 (vH - uH)) : R2 → ℝ) := by
      rw [toLp4_sub]
      filter_upwards [hvH_ae, hu_ae, Lp.coeFn_sub (toLp4 vH) (toLp4 uH)] with x h1 h2 h3
      rw [h3]; dsimp only [Pi.sub_apply]; linarith
    have hB_ge : 0 ≤ B_el E_star u_star (fun x => v x - u_star x) := by
      rw [B_el_eq_inner_of_ae_toLp4 hE hu_m (show Measurable (fun x => v x - u_star x) from hv_m.sub hu_m) hu_ae hdiff_ae]
      exact mul_nonneg (by positivity) (huH_vi vH hvH_mem)
    refine ⟨hU_le, hB_ge, ?_⟩
    intro hU_ge
    have hvH_min : ∀ w ∈ {v : HdotHalf | ∀ᵐ x ∂(volume : Measure R2), d - h x ≤ (toLp4 v) x},
        U_el E_star ((toLp4 vH) : R2 → ℝ) ≤ U_el E_star ((toLp4 w) : R2 → ℝ) := by
      intro w hw
      have h1 := huH_min w hw
      have h2 : U_el E_star ((toLp4 vH) : R2 → ℝ) ≤ U_el E_star ((toLp4 uH) : R2 → ℝ) := by
        rw [U_el_eq_norm_sq (le_of_lt hE) vH, U_el_eq_norm_sq (le_of_lt hE) uH]
        rw [U_el_eq_of_ae_toLp4 (le_of_lt hE) hvH_ae.symm, U_el_eq_of_ae_toLp4 (le_of_lt hE) hu_ae] at hU_ge
        exact hU_ge
      linarith
    have hv_eq : vH = uH := by
      -- Uniqueness via parallelogram law in HdotHalf!
      have heq_norm : ‖vH‖ = ‖uH‖ := by
        have h1 : U_el E_star ((toLp4 uH) : R2 → ℝ) ≤ U_el E_star ((toLp4 vH) : R2 → ℝ) := huH_min vH hvH_mem
        have h2 : U_el E_star ((toLp4 vH) : R2 → ℝ) ≤ U_el E_star ((toLp4 uH) : R2 → ℝ) := hvH_min uH huH_mem
        rw [U_el_eq_norm_sq (le_of_lt hE) uH, U_el_eq_norm_sq (le_of_lt hE) vH] at h1 h2
        have hsq : ‖vH‖ ^ 2 = ‖uH‖ ^ 2 := by nlinarith
        nlinarith [norm_nonneg vH, norm_nonneg uH]
      have hconv : Convex ℝ {v : HdotHalf | ∀ᵐ x ∂(volume : Measure R2), d - h x ≤ (toLp4 v) x} := by
        intro a ha b hb s t hs ht hst
        show ∀ᵐ x ∂(volume : Measure R2), d - h x ≤ (toLp4 (s • a + t • b)) x
        rw [toLp4_add, toLp4_smul, toLp4_smul]
        filter_upwards [ha, hb, Lp.coeFn_add (s • (toLp4 a)) (t • (toLp4 b)),
            Lp.coeFn_smul s (toLp4 a), Lp.coeFn_smul t (toLp4 b)] with x hxa hxb hx1 hx2 hx3
        rw [hx1]; dsimp only [Pi.add_apply]; rw [hx2, hx3]; simp only [Pi.smul_apply, smul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left hxa hs
        have h2 := mul_le_mul_of_nonneg_left hxb ht
        have h3 : s * (d - h x) + t * (d - h x) = d - h x := by linear_combination (d - h x) * hst
        linarith
      refine unique_norm_minimizer_of_convex hconv hvH_mem huH_mem ?_ ?_
      · intro w hw
        have h1 := hvH_min w hw
        rw [U_el_eq_norm_sq (le_of_lt hE) vH, U_el_eq_norm_sq (le_of_lt hE) w] at h1
        have hsq : ‖vH‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
        nlinarith [norm_nonneg vH, norm_nonneg w]
      · intro w hw
        have h1 := huH_min w hw
        rw [U_el_eq_norm_sq (le_of_lt hE) uH, U_el_eq_norm_sq (le_of_lt hE) w] at h1
        have hsq : ‖uH‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
        nlinarith [norm_nonneg uH, norm_nonneg w]
    filter_upwards [hvH_ae, hu_ae] with x h1 h2
    rw [← h1, hv_eq, ← h2]
  · intro z hz_m hz_lp hz_gag hz_nn
    obtain ⟨zH, hzH_ae⟩ := exists_HdotHalf_of_func hz_m hz_lp hz_gag
    have hzH_nn : ∀ᵐ x ∂(volume : Measure R2), 0 ≤ (toLp4 zH) x := by
      filter_upwards [hz_nn, hzH_ae] with x h1 h2; linarith
    rw [B_el_eq_inner_of_ae_toLp4 hE hu_m hz_m hu_ae hzH_ae.symm]
    exact mul_nonneg (by positivity) (huH_comp zH hzH_nn)

/-- **Pure Real-Space Theorem 2(a) & Theorem 5(a) Hilbert Link (Zero `HdotHalf` Wrapper in Statement!):**
Stated strictly in terms of `Core.lean` (`R2 → ℝ`, `Measurable`, `MemLp · 4 volume`,
`gagliardoEnergyENN`, `U_el`, `B_el`) and proved from `door2c_thm_2a_and_5a_hilbert`! -/
theorem door2c_thm_2a_and_5a_real {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE)
    (Ω : Set R2) (h : R2 → ℝ)
    (hne_cap : ∃ v : R2 → ℝ, Measurable v ∧ MemLp v 4 volume ∧ gagliardoEnergyENN Set.univ v < ⊤ ∧
      ∀ᵐ x ∂(volume.restrict Ω), v x = 1)
    (hne_h : ∃ w : R2 → ℝ, Measurable w ∧ MemLp w 4 volume ∧ gagliardoEnergyENN Set.univ w < ⊤ ∧
      ∀ᵐ x ∂(volume.restrict Ω), w x = -h x)
    (hΩ_pos : 0 < (volume : Measure R2) Ω) :
    ∃ vΩ : R2 → ℝ,
      Measurable vΩ ∧ MemLp vΩ 4 volume ∧ gagliardoEnergyENN Set.univ vΩ < ⊤ ∧
      (∀ᵐ x ∂(volume.restrict Ω), vΩ x = 1) ∧
      (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
        (∀ᵐ x ∂(volume.restrict Ω), v x = 1) → U_el E_star vΩ ≤ U_el E_star v) ∧
      let K := 2 * U_el E_star vΩ
      0 < K ∧
      (∃ (d0 : ℝ) (u0 : R2 → ℝ),
        Measurable u0 ∧ MemLp u0 4 volume ∧ gagliardoEnergyENN Set.univ u0 < ⊤ ∧
        (∀ᵐ x ∂(volume.restrict Ω), u0 x = d0 - h x) ∧
        (∀ (d : ℝ) (v : R2 → ℝ), Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
          (∀ᵐ x ∂(volume.restrict Ω), v x = d - h x) → U_el E_star u0 ≤ U_el E_star v) ∧
        B_el E_star u0 vΩ = 0 ∧
        (∀ d : ℝ,
          let u : R2 → ℝ := fun x => u0 x + (d - d0) * vΩ x
          let F_pull := -B_el E_star u vΩ
          (∀ᵐ x ∂(volume.restrict Ω), u x = d - h x) ∧
          (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
            (∀ᵐ x ∂(volume.restrict Ω), v x = d - h x) → U_el E_star u ≤ U_el E_star v) ∧
          d = d0 - F_pull / K ∧
          U_el E_star u = U_el E_star u0 + F_pull ^ 2 / (2 * K))) ∧
      (∀ u : R2 → ℝ, Measurable u → MemLp u 4 volume → gagliardoEnergyENN Set.univ u < ⊤ →
        |B_el E_star u vΩ| ≤ Real.sqrt (2 * K * U_el E_star u)) := by
  obtain ⟨v0, hv0_m, hv0_lp, hv0_gag, hv0_eq⟩ := hne_cap
  obtain ⟨w0, hw0_m, hw0_lp, hw0_gag, hw0_eq⟩ := hne_h
  obtain ⟨v0H, hv0H_ae⟩ := exists_HdotHalf_of_func hv0_m hv0_lp hv0_gag
  obtain ⟨w0H, hw0H_ae⟩ := exists_HdotHalf_of_func hw0_m hw0_lp hw0_gag
  have hne_capH : ({v : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 v) x = 1}).Nonempty :=
    ⟨v0H, by filter_upwards [hv0_eq, ae_restrict_of_ae hv0H_ae] with x h1 h2; rw [h2, h1]⟩
  have hne_hH : ({w : HdotHalf | ∀ᵐ x ∂((volume : Measure R2).restrict Ω), (toLp4 w) x = -h x}).Nonempty :=
    ⟨w0H, by filter_upwards [hw0_eq, ae_restrict_of_ae hw0H_ae] with x h1 h2; rw [h2, h1]⟩
  obtain ⟨vH, hvH_eq, hvH_min, hK_posH, ⟨d0, u0H, hu0H_eq, hu0H_min, hu0H_orth, hpythH⟩, hcsH⟩ :=
    door2c_thm_2a_and_5a_hilbert D Ω h hne_capH hne_hH hΩ_pos
  let vΩ : R2 → ℝ := reprFunc vH
  have hv_ae : vΩ =ᵐ[volume] ((toLp4 vH) : R2 → ℝ) := reprFunc_ae_eq vH
  have hv_m : Measurable vΩ := reprFunc_measurable vH
  have hv_lp : MemLp vΩ 4 volume := reprFunc_memLp vH
  have hv_gag : gagliardoEnergyENN Set.univ vΩ < ⊤ := gagliardoEnergyENN_lt_top_of_ae_toLp4 hv_m hv_ae
  have hUv_eq : U_el E_star vΩ = U_el E_star ((toLp4 vH) : R2 → ℝ) := by
    rw [U_el_eq_of_ae_toLp4 (le_of_lt hE) hv_ae, U_el_eq_norm_sq (le_of_lt hE) vH]
  refine ⟨vΩ, hv_m, hv_lp, hv_gag, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hvH_eq, ae_restrict_of_ae hv_ae] with x h1 h2; rw [h2, h1]
  · intro v hvm hvlp hvgag hveq
    obtain ⟨wH, hwH_ae⟩ := exists_HdotHalf_of_func hvm hvlp hvgag
    have hwH_eq : ∀ᵐ x ∂(volume.restrict Ω), (toLp4 wH) x = 1 := by
      filter_upwards [hveq, ae_restrict_of_ae hwH_ae] with x h1 h2; rw [h2, h1]
    rw [hUv_eq, U_el_eq_of_ae_toLp4 (le_of_lt hE) hwH_ae.symm, ← U_el_eq_norm_sq (le_of_lt hE) wH]
    exact hvH_min wH hwH_eq
  · rw [hUv_eq]; exact hK_posH
  · let u0 : R2 → ℝ := reprFunc u0H
    have hu0_ae : u0 =ᵐ[volume] ((toLp4 u0H) : R2 → ℝ) := reprFunc_ae_eq u0H
    have hu0_m : Measurable u0 := reprFunc_measurable u0H
    have hu0_lp : MemLp u0 4 volume := reprFunc_memLp u0H
    have hu0_gag : gagliardoEnergyENN Set.univ u0 < ⊤ := gagliardoEnergyENN_lt_top_of_ae_toLp4 hu0_m hu0_ae
    have hUu0_eq : U_el E_star u0 = U_el E_star ((toLp4 u0H) : R2 → ℝ) := by
      rw [U_el_eq_of_ae_toLp4 (le_of_lt hE) hu0_ae, U_el_eq_norm_sq (le_of_lt hE) u0H]
    refine ⟨d0, u0, hu0_m, hu0_lp, hu0_gag, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hu0H_eq, ae_restrict_of_ae hu0_ae] with x h1 h2; rw [h2, h1]
    · intro d v hvm hvlp hvgag hveq
      obtain ⟨wH, hwH_ae⟩ := exists_HdotHalf_of_func hvm hvlp hvgag
      have hwH_eq : ∀ᵐ x ∂(volume.restrict Ω), (toLp4 wH) x = d - h x := by
        filter_upwards [hveq, ae_restrict_of_ae hwH_ae] with x h1 h2; rw [h2, h1]
      rw [hUu0_eq, U_el_eq_of_ae_toLp4 (le_of_lt hE) hwH_ae.symm, ← U_el_eq_norm_sq (le_of_lt hE) wH]
      exact hu0H_min d wH hwH_eq
    · rw [B_el_eq_inner_of_ae_toLp4 hE hu0_m hv_m hu0_ae hv_ae, hu0H_orth, mul_zero]
    · intro d u F_pull
      let uH : HdotHalf := u0H + (d - d0) • vH
      have hu_m : Measurable u := hu0_m.add (measurable_const.mul hv_m)
      have hu_ae : u =ᵐ[volume] ((toLp4 uH) : R2 → ℝ) := by
        dsimp only [u, uH]; rw [toLp4_add, toLp4_smul]
        filter_upwards [hu0_ae, hv_ae, Lp.coeFn_add (toLp4 u0H) ((d - d0) • (toLp4 vH)),
            Lp.coeFn_smul (d - d0) (toLp4 vH)] with x h1 h2 h3 h4
        rw [h3]; dsimp only [Pi.add_apply]; rw [h4]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h1, h2]
      have hUu_eq : U_el E_star u = U_el E_star ((toLp4 uH) : R2 → ℝ) := by
        rw [U_el_eq_of_ae_toLp4 (le_of_lt hE) hu_ae, U_el_eq_norm_sq (le_of_lt hE) uH]
      have hF_eq : F_pull = -((E_star / 2) * @inner ℝ HdotHalf _ uH vH) := by
        dsimp only [F_pull]; rw [B_el_eq_inner_of_ae_toLp4 hE hu_m hv_m hu_ae hv_ae]
      obtain ⟨huH_eq, huH_min, hd_eq, hpyth_eq⟩ := hpythH d
      refine ⟨?_, ?_, ?_, ?_⟩
      · filter_upwards [huH_eq, ae_restrict_of_ae hu_ae] with x h1 h2; rw [h2, h1]
      · intro v hvm hvlp hvgag hveq
        obtain ⟨wH, hwH_ae⟩ := exists_HdotHalf_of_func hvm hvlp hvgag
        have hwH_eq : ∀ᵐ x ∂(volume.restrict Ω), (toLp4 wH) x = d - h x := by
          filter_upwards [hveq, ae_restrict_of_ae hwH_ae] with x h1 h2; rw [h2, h1]
        rw [hUu_eq, U_el_eq_of_ae_toLp4 (le_of_lt hE) hwH_ae.symm, ← U_el_eq_norm_sq (le_of_lt hE) wH]
        exact huH_min wH hwH_eq
      · rw [hUv_eq, hF_eq]; exact hd_eq
      · rw [hUu_eq, hUu0_eq, hUv_eq, hF_eq]; exact hpyth_eq
  · intro u hum hulp hugag
    obtain ⟨uH, huH_ae⟩ := exists_HdotHalf_of_func hum hulp hugag
    rw [B_el_eq_inner_of_ae_toLp4 hE hum hv_m huH_ae.symm hv_ae,
        hUv_eq, U_el_eq_of_ae_toLp4 (le_of_lt hE) huH_ae.symm, ← U_el_eq_norm_sq (le_of_lt hE) uH]
    exact hcsH uH

end HdotHalf

end AdhesionContactLaw
