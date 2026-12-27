-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.ThinVariation

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

theorem tendsto_unit_ratio :
    Tendsto (fun x : ℝ => x/(x+1)) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have he : Tendsto (fun x : ℝ => 1-(x+1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp
  ring

theorem tendsto_topFactor : Tendsto topFactor atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (x+1)/x) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using tendsto_unit_ratio.inv₀ one_ne_zero
  have h1 := ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_unit_ratio.pow 2)).sqrt
  have h2 := (h.pow 2).mul (tendsto_const_nhds (x := (1:ℝ)) |>.add (h1.const_mul (Real.pi/2)))
  unfold topFactor
  simpa using h2

theorem logWidth_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logWidth (1/(x+1)) x := by
  have h := (((hasDerivAt_id' x).add_const 1).const_mul 32).log (by positivity)
  unfold logWidth
  convert h using 1
  field_simp

theorem logWidth_pos {x : ℝ} (hx : 0 < x) : 0 < logWidth x :=
  Real.log_pos (by linarith)

theorem band_diff {x : ℝ} (hx : 0 < x) (c : ℝ) : DifferentiableAt ℝ (band c) x :=
  ((differentiableAt_const _).mul (differentiableAt_id.add_const c)).mul
    (differentiable_invCost zero_lt_one hx)

private lemma lower_shift {k X : ℝ} (hX : 0 < X)
    (hl : ∀ x ≥ X, k ≤ x/(x+1))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    MonotoneOn (fun x => scaled 0 u v x - k*logWidth x) (Ici X) := by
  have hd : DifferentiableOn ℝ (fun x => scaled 0 u v x - k*logWidth x) (Ici X) := by
    intro x hx
    have hp := hX.trans_le hx
    exact ((translated_deriv hu huv hp 0).sub ((logWidth_deriv hp).const_mul k)).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuousOn (hd.mono interior_subset)
  intro x hx
  have hx' : X ≤ x := interior_subset hx
  have hp := hX.trans_le hx'
  have h := (hl x hx').trans (translated_bounds hu huv hv hp).1
  change 0 ≤ deriv (scaled 0 u v - fun y => k*logWidth y) x
  rw [(((translated_deriv hu huv hp 0).differentiableAt.hasDerivAt).sub
    ((logWidth_deriv hp).const_mul k)).deriv, sub_nonneg, ← mul_div_assoc, mul_one,
    div_le_iff₀ (by positivity : 0 < x+1), mul_comm _ (x+1)]
  exact h

private lemma upper_shift {k X : ℝ} (hX : 0 < X)
    (hl : ∀ x ≥ X, topFactor x ≤ k)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    AntitoneOn (fun x => scaled 1 u v x - k*logWidth x) (Ici X) := by
  have hd : DifferentiableOn ℝ (fun x => scaled 1 u v x - k*logWidth x) (Ici X) := by
    intro x hx
    have hp := hX.trans_le hx
    exact ((translated_deriv hu huv hp 1).sub ((logWidth_deriv hp).const_mul k)).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuousOn (hd.mono interior_subset)
  intro x hx
  have hx' : X ≤ x := interior_subset hx
  have hp := hX.trans_le hx'
  have h := (translated_bounds hu huv hv hp).2.trans (hl x hx')
  change deriv (scaled 1 u v - fun y => k*logWidth y) x ≤ 0
  rw [(((translated_deriv hu huv hp 1).differentiableAt.hasDerivAt).sub
    ((logWidth_deriv hp).const_mul k)).deriv, sub_nonpos, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity : 0 < x+1), mul_comm _ (x+1)]
  exact h

theorem band_lower {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    ∃ X : ℝ, 0 < X ∧ MonotoneOn (fun x => band 0 x - k*logWidth x) (Ici X) := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (tendsto_unit_ratio.eventually (Ioi_mem_nhds hk1)))
  have hp := (hX X le_rfl).1
  refine ⟨X, hp, ?_⟩
  intro x hx y hy hxy
  have hx0 := hp.trans_le hx
  have hy0 := hp.trans_le hy
  have h := transfer (c := 0) le_rfl hx0 hy0 (mul_pos hk (logWidth_pos hy0)).le
    (mul_pos hk (logWidth_pos hx0)).le (by
      intro u v hu huv hv
      have hi := lower_shift hp (fun z hz => le_of_lt (hX z hz).2) hu huv hv hx hy hxy
      linarith)
  linarith

theorem band_upper {k : ℝ} (hk : 1 < k) :
    ∃ X : ℝ, 0 < X ∧ AntitoneOn (fun x => band 1 x - k*logWidth x) (Ici X) := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (tendsto_topFactor.eventually (Iio_mem_nhds hk)))
  have hp := (hX X le_rfl).1
  have hk0 := zero_lt_one.trans hk
  refine ⟨X, hp, ?_⟩
  intro x hx y hy hxy
  have hx0 := hp.trans_le hx
  have hy0 := hp.trans_le hy
  have h := transfer (c := 1) zero_le_one hy0 hx0 (mul_pos hk0 (logWidth_pos hx0)).le
    (mul_pos hk0 (logWidth_pos hy0)).le (by
      intro u v hu huv hv
      have hi := upper_shift hp (fun z hz => le_of_lt (hX z hz).2) hu huv hv hx hy hxy
      linarith)
  linarith

end AdhesionContactLaw.Radial
