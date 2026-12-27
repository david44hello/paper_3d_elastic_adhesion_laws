-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.QuasiTrace
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

noncomputable def lastShell (δ l : ℝ) := ⌊Real.logb 2 (δ/(2*l))⌋₊

theorem shell_radius_iff {δ l : ℝ} (hl : 0 < l) (hlδ : 2*l ≤ δ) (k : ℕ) :
    k ≤ lastShell δ l ↔ 2*l ≤ dyadicRadius δ k := by
  have hp : 0 < δ := by linarith
  have hlog := Real.logb_nonneg (by norm_num : (1:ℝ)<2)
    ((one_le_div (by positivity : 0 < 2*l)).mpr hlδ)
  rw [lastShell,Nat.le_floor_iff hlog,Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
    Real.rpow_natCast,le_div_iff₀ (by positivity),dyadicRadius,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]

theorem cutoff_growth {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (lastShell δ) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  have hpos : 0 < dyadicRadius δ k / 2 := by unfold dyadicRadius; positivity
  filter_upwards [Ioo_mem_nhdsGT hpos,Ioo_mem_nhdsGT (half_pos hδ)] with l h1 h2
  exact (shell_radius_iff h1.1 (by linarith [h2.2] : 2*l ≤ δ) k).mpr (by linarith [h1.2])

/-- The closed-shell version of the printed assumption. -/
def shellBound (Ω : Set R2) (h : R2 → ℝ) (c H δ l : ℝ) : Prop :=
  ∀ x ∈ densityCore Ω δ, ∀ k : ℕ, 2*l ≤ dyadicRadius δ k →
    let A := {y ∈ Ω | dyadicRadius δ (k+1) ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ dyadicRadius δ k}
    ENNReal.ofReal (c * dyadicRadius δ k ^ (2*H)) * volume A ≤
      ∫⁻ y in A, ENNReal.ofReal ((h x-h y)^2)

theorem shell_ae (Ω : Set R2) (x : R2) (δ : ℝ) (k : ℕ) :
    dyadicAnnulus x δ k ∩ Ω =ᵐ[volume]
      {y ∈ Ω | dyadicRadius δ (k+1) ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ dyadicRadius δ k} := by
  have hex : ∀ᵐ y ∂volume, y ∉ Metric.sphere x (dyadicRadius δ k) :=
    ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h)
      (Measure.addHaar_sphere volume x (dyadicRadius δ k)))
  filter_upwards [hex] with y hy
  rw [Metric.mem_sphere,dist_comm,dist_eq_norm] at hy
  simp only [dyadicAnnulus,mem_inter_iff,Set.mem_sdiff,Metric.mem_ball,dist_comm y x,
    dist_eq_norm,not_lt]
  exact ⟨fun h => ⟨h.2,h.1.2,h.1.1.le⟩,fun h => ⟨⟨lt_of_le_of_ne h.2.2 hy,h.2.1⟩,h.1⟩⟩

theorem necessary_trace {Ω : Set R2} (hm : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    {E w : ℝ} (hE : 0 < E) (hw : 0 ≤ w) {h : R2 → ℝ}
    (had : quasiRough E Ω h ≤ ENNReal.ofReal w * volume Ω) :
    MemLp h 2 (volume.restrict Ω) ∧
      gagliardoEnergyENN Ω h ≤ ENNReal.ofReal (16*Real.pi*w/E)*volume Ω := by
  obtain ⟨h₁,h₂⟩ := rough_chain E hm h
  have hb := h₂.trans had
  exact ⟨memLp_two_of_finite_trace hfin (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)),
    theorem_4b_necessary_H12 hE hw (h₁.trans hb)⟩

theorem finite_shells {Ω : Set R2} (hm : MeasurableSet Ω)
    {E c H δ l : ℝ} (hE : 0 < E) (hc : 0 ≤ c) (hl : 0 < l) (hlδ : 2*l ≤ δ)
    {h : R2 → ℝ} (hs : shellBound Ω h c H δ l) :
    ENNReal.ofReal (E*c/64 * ∑ k ∈ Finset.range (lastShell δ l+1),
      dyadicRadius δ k ^ (2*H-1)) * volume (densityCore Ω δ) ≤ quasiRough E Ω h := by
  obtain ⟨h₁,h₂⟩ := rough_chain E hm h
  refine le_trans (theorem_4b_dyadic_lower_bound hE hc (by linarith : 0 < δ)
    (lastShell δ l) hm ?_) (h₁.trans h₂)
  intro x hx k hk
  have he := shell_ae Ω x δ k
  rw [measure_congr he,Measure.restrict_congr_set he]
  exact hs x hx k ((shell_radius_iff hl hlδ k).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

theorem expected_shells {Ω : Set R2} (hm : MeasurableSet Ω)
    {E c H δ l : ℝ} (hE : 0 < E) (hc : 0 ≤ c) (hH : 0 < H) (hl : 0 < l) (hlδ : 2*l ≤ δ)
    {W : Type*} [MeasurableSpace W] (P : Measure W) [SigmaFinite P]
    {h : W → R2 → ℝ} (hmeas : Measurable (Function.uncurry h))
    (hs : ∀ x y : R2, l ≤ ‖x-y‖ → ‖x-y‖ ≤ δ →
      ENNReal.ofReal (c * ‖x-y‖^(2*H)) ≤ ∫⁻ ω, ENNReal.ofReal ((h ω x - h ω y)^2) ∂P) :
    ENNReal.ofReal (E*(c*2^(-(2*H)))/64 * ∑ k ∈ Finset.range (lastShell δ l+1),
      dyadicRadius δ k ^ (2*H-1)) * volume (densityCore Ω δ) ≤ ∫⁻ ω, quasiRough E Ω (h ω) ∂P := by
  have hr := (shell_radius_iff hl hlδ (lastShell δ l)).mp le_rfl
  have hmin : l ≤ dyadicRadius δ (lastShell δ l+1) := by
    rw [dyadicRadius,pow_succ,mul_inv_rev]
    unfold dyadicRadius at hr
    linarith
  refine le_trans (theorem_4b_stationary_tonelli P hE hc hH (by linarith : 0 < δ)
    (lastShell δ l) hm hmeas (fun x y hxy => hs x y (hmin.trans hxy))) ?_
  apply lintegral_mono
  intro ω
  obtain ⟨h₁,h₂⟩ := rough_chain E hm (h ω)
  exact h₁.trans h₂

end AdhesionContactLaw
