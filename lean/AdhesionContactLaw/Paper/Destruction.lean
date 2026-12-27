-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.DyadicCutoff

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

/-- The intrinsic floor and the effective-work bound hold even if the
quasi-everywhere trace has no finite-energy extension. -/
theorem quasi_floor {Ω : Set R2} (hm : MeasurableSet Ω) (E : ℝ) (h : R2 → ℝ) :
    U_gagENN E Ω h ≤ quasiRough E Ω h ∧
    (0 < volume Ω → volume Ω < ⊤ → ∀ w : ℝ,
      (w : EReal) - ↑(quasiRough E Ω h / volume Ω) ≤
      (w : EReal) - ↑(U_gagENN E Ω h / volume Ω)) := by
  obtain ⟨ha,hb⟩ := rough_chain E hm h
  have he := (theorem_4a_gagliardo_floor E Ω h).1.trans (ha.trans hb)
  exact ⟨he,fun _ _ _ => EReal.sub_le_sub le_rfl
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENNReal.div_le_div_right he _))⟩

noncomputable def shellCost (E c H δ l : ℝ) (Ω : Set R2) : ENNReal :=
  ENNReal.ofReal (E*c/64 * ∑ k ∈ Finset.range (lastShell δ l+1),
    dyadicRadius δ k ^ (2*H-1)) * volume (densityCore Ω δ) / volume Ω

theorem cost_diverges {Ω : Set R2} (hf : volume Ω < ⊤)
    {E c H δ : ℝ} (hE : 0 < E) (hc : 0 < c) (hH : H ≤ 1/2) (hδ : 0 < δ)
    (hp : 0 < volume (densityCore Ω δ)) :
    Tendsto (fun l => shellCost E c H δ l Ω) (𝓝[>] 0) (𝓝 ⊤) := by
  have hsum := (theorem_4b_dyadic_sum_diverges hδ hH).comp (cutoff_growth hδ)
  have hsc := ENNReal.tendsto_ofReal_atTop.comp
    (hsum.const_mul_atTop (by positivity : 0 < E*c/64))
  have hm := ENNReal.Tendsto.mul_const (b := volume (densityCore Ω δ)) hsc (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.top_mul hp.ne'] at hm
  have hd := ENNReal.Tendsto.div_const (b := volume Ω) hm (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.top_div,ite_eq_right hf.ne] at hd
  exact hd

/-- Theorem 4(b)(i). No boundedness of the patch and no increment
assumption are needed for the necessary condition. -/
theorem thm_4b_necessary {Ω : Set R2} (hm : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {E w : ℝ} (hE : 0 < E) (hw : 0 ≤ w) {h : R2 → ℝ}
    (had : quasiRough E Ω h ≤ ENNReal.ofReal w * volume Ω) :
    MemLp h 2 (volume.restrict Ω) ∧
    gagliardoEnergyENN Ω h ≤ ENNReal.ofReal (16*Real.pi*w/E)*volume Ω :=
  necessary_trace hm hf hE hw had

/-- Theorem 4(b)(ii). Heights may change with the cutoff l. Each
hypothesis is restricted to the shells with outer radius at least 2l.
Closed shells are used, and their boundary circles are null. -/
theorem thm_4b_destruction {Ω : Set R2} (hm : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {E c H : ℝ}
    (hE : 0 < E) (hc : 0 < c) (hH : H ≤ 1/2) :
    Tendsto (fun δ => volume (densityCore Ω δ)) (𝓝[>] (0:ℝ)) (𝓝 (volume Ω)) ∧
    (∃ δ : ℝ, 0 < δ ∧ 0 < volume (densityCore Ω δ)) ∧
    ∀ δ : ℝ, 0 < δ → 0 < volume (densityCore Ω δ) →
      (∀ l : ℝ, 0 < l → 2*l ≤ δ → ∀ h : R2 → ℝ, shellBound Ω h c H δ l →
        shellCost E c H δ l Ω ≤ quasiRough E Ω h / volume Ω) ∧
      (∀ l : ℝ, let K := lastShell δ l
                let S := ∑ k ∈ Finset.range (K+1), dyadicRadius δ k ^ (2*H-1)
                (H = 1/2 → S = (K+1 : ℝ)) ∧
                (H < 1/2 → S = δ^(2*H-1) *
                  ((2:ℝ)^((1-2*H)*(K+1:ℝ))-1) / ((2:ℝ)^(1-2*H)-1))) ∧
      ∀ h : ℝ → R2 → ℝ, (∀ᶠ l in 𝓝[>] 0, shellBound Ω (h l) c H δ l) →
        Tendsto (fun l => quasiRough E Ω (h l) / volume Ω) (𝓝[>] 0) (𝓝 ⊤) := by
  refine ⟨tendsto_volume_densityCore hm,exists_pos_volume_densityCore hm hp,?_⟩
  intro δ hδ hcore
  refine ⟨fun _ hl hlδ _ hs => ENNReal.div_le_div_right
    (finite_shells hm hE hc.le hl hlδ hs) _,fun _ => theorem_4b_dyadic_sum_closed_form hδ _,?_⟩
  intro h hsh
  apply tendsto_nhds_top_mono (cost_diverges hf hE hc hH hδ hcore)
  filter_upwards [hsh,Ioo_mem_nhdsGT (half_pos hδ)] with l hs hl
  exact ENNReal.div_le_div_right (finite_shells hm hE hc.le hl.1 (by linarith [hl.2]) hs) _

/-- Theorem 4(b)(iii). Joint measurability and the increment estimate
suffice for the lower integral, with no Gaussian or independence input.
The expectation uses a single fixed deterministic patch. -/
theorem thm_4b_random {Ω : Set R2} (hm : MeasurableSet Ω)
    {E c H δ l : ℝ} (hE : 0 < E) (hc : 0 < c) (hH : 0 < H) (hl : 0 < l) (hlδ : 2*l ≤ δ)
    {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    {h : W → R2 → ℝ} (hmeas : Measurable (Function.uncurry h))
    (hs : ∀ x y : R2, l ≤ ‖x-y‖ → ‖x-y‖ ≤ δ →
      ENNReal.ofReal (c * ‖x-y‖^(2*H)) ≤ ∫⁻ ω, ENNReal.ofReal ((h ω x - h ω y)^2) ∂P) :
    shellCost E (c*2^(-(2*H))) H δ l Ω ≤
      (∫⁻ ω, quasiRough E Ω (h ω) ∂P) / volume Ω :=
  ENNReal.div_le_div_right (expected_shells hm hE hc.le hH hl hlδ P hmeas hs) _

end AdhesionContactLaw.Paper
