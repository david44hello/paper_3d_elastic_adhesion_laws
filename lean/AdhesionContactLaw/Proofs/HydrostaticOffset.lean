-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
@[expose] public section

open MeasureTheory Filter Topology Set
namespace AdhesionContactLaw

/-- Subtract a multiple of a fixed bump from a test function to make its
mean zero. The only locally integrable functions annihilating those
variations are constants almost everywhere. -/
theorem constant_of_test_zero_mean {f : R2 → ℝ} (hl : LocallyIntegrable f volume)
    (h : ∀ g : R2 → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) g → HasCompactSupport g →
      (∫ x, g x) = 0 → (∫ x, g x * f x) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, f x = c := by
  let b : ContDiffBump (0 : R2) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ (↑(⊤ : ℕ∞)) (b : R2 → ℝ) := b.contDiff
  have ib := hb.continuous.integrable_of_hasCompactSupport (μ := volume) b.hasCompactSupport
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have bi : 0 < ∫ x, b x := integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    hb.continuous ib (fun _ => b.nonneg) (by simp [hb0])
  let c := (∫ x, b x * f x) / (∫ x, b x)
  refine ⟨c, ae_eq_of_integral_contDiff_smul_eq hl (locallyIntegrable_const c) ?_⟩
  intro g hg hgc
  let a := (∫ x, g x) / (∫ x, b x)
  have ha : HasCompactSupport (fun x => a * b x) :=
    b.hasCompactSupport.comp_left (g := fun t : ℝ => a * t) (by simp)
  have ht := h (fun x => g x - a * b x) (hg.sub (contDiff_const.mul hb)) (hgc.sub ha) (by
    rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport hgc) (ib.const_mul a),
      integral_const_mul, div_mul_cancel₀ _ bi.ne', sub_self])
  have hfg : Integrable (fun x => g x * f x) volume :=
    hl.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
  have hfb : Integrable (fun x => b x * f x) volume :=
    hl.integrable_smul_left_of_hasCompactSupport hb.continuous b.hasCompactSupport
  simp_rw [sub_mul, mul_assoc a] at ht
  rw [integral_sub hfg (hfb.const_mul a), integral_const_mul] at ht
  simp only [smul_eq_mul]
  rw [integral_mul_const, sub_eq_zero.mp ht]
  unfold a c; ring

/-- The incompressibility offset is constant by stationarity. The two
far-field limits then eliminate it, without pointwise regularity of p. -/
theorem hydrostatic_offset_of_stationarity {p g : R2 → ℝ}
    (hl : LocallyIntegrable (fun x => p x + g x) volume)
    (h : ∀ η : R2 → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
      (∫ x, η x) = 0 → (∫ x, η x * (p x + g x)) = 0)
    (hp : Tendsto p (cocompact R2) (𝓝 0)) (hg : Tendsto g (cocompact R2) (𝓝 0)) :
    ∀ᵐ x ∂volume, p x = -g x := by
  obtain ⟨c, hc⟩ := constant_of_test_zero_mean hl h
  have hz : c = 0 := by
    by_contra hh
    have ht : Tendsto (fun x => p x + g x) (cocompact R2) (𝓝 0) := by simpa using hp.add hg
    obtain ⟨K, hK, hs⟩ := mem_cocompact.mp (ht.eventually (eventually_ne_nhds (Ne.symm hh)))
    have hnull : volume Kᶜ = 0 := measure_mono_null hs (ae_iff.mp hc)
    have hu : (volume : Measure R2) univ < ⊤ := by
      rw [← union_compl_self K]
      exact lt_of_le_of_lt (measure_union_le K Kᶜ) (by rw [hnull, add_zero]; exact hK.measure_lt_top)
    simp at hu
  filter_upwards [hc] with x hx
  exact eq_neg_of_add_eq_zero_left (hx.trans hz)

end AdhesionContactLaw
