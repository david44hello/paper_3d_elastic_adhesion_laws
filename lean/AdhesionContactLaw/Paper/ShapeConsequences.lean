-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Paper.ShapeBounds

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

/-- Every nonnegative displacement at onset agrees with the constructed
one. All three inequalities in the printed equivalence hold there. -/
theorem annulus_onset {E b a w d : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a)
    (hw : 0 < w) (hd : 0 ≤ d)
    (hon : max (d^2*outerRate E b a) (d^2*innerRate E b a) = w) :
    let F := K_ring E b a * d
    let Gout := d^2*outerRate E b a
    let Gin := d^2*innerRate E b a
    let B := F_EB w (K_ring E b a) (Real.pi*(a^2-b^2))
    d = √(w/outerRate E b a) ∧ Gout = w ∧ Gin < Gout ∧
    B < F ∧ F < √(4*w*K_ring E b a*(Real.pi*a^2)) ∧
    (B < F ↔ Gin < Gout) ∧ (Gin < Gout ↔ 0 < deriv (K_tilde_ring E) (b/a)) := by
  intro F Gout Gin B
  obtain ⟨hi,ho,hpos,hlt⟩ := Radial.rates_eq hE hb hba
  have hr := hpos.trans hlt
  rw [max_eq_left (mul_le_mul_of_nonneg_left hlt.le (sq_nonneg d))] at hon
  have hde : d = √(w/outerRate E b a) := by
    rw [← hon,mul_div_cancel_right₀ _ hr.ne',Real.sqrt_sq hd]
  have hd' : 0 < d := hde.symm ▸ Real.sqrt_pos.mpr (div_pos hw hr)
  have hg : Gin < Gout := mul_lt_mul_of_pos_left hlt (by positivity)
  have ha := hb.trans hba
  have hρ := div_pos hb ha
  have hρ1 := (div_lt_one ha).mpr hba
  have ht := thm_2c_variational_annulus hE
  have hp := (ht.2.2.2.2.1 _ hρ hρ1).2.2
  have hforce := (ht.2.2.2.2.2.1 b a hb hba).2.2.2.2 w hw
  have hf : B < F ∧ F < √(4*w*K_ring E b a*(Real.pi*a^2)) := by
    unfold F
    rw [hde,ho]
    exact ⟨hforce.2.1,hforce.2.2.1⟩
  exact ⟨hde,hon,hg,hf.1,hf.2,iff_of_true hf.1 hg,iff_of_true hg hp⟩

/-- A local minimum over both semiaxes restricts to a fixed-aspect
scale minimum. The potential is the full surface infimum minus area work. -/
theorem two_axis_minimum {E w r1 r2 a g d : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (hw : 0 < w) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1)
    (hm : IsLocalMin (fun z : ℝ × ℝ =>
      patchPotential E w (closedEllipse z.1 z.2) (ellipsoidProfile r1 r2) d) (a,g*a)) :
    deriv (ellipsePotential E w r1 r2 a g d) 1 = 0 ∧
    Real.pi*E*a/ellipticK (1-g^2) * (a^2/6*(r1⁻¹+g^2*r2⁻¹)-d) ≤ B2_ellipsoid w r1 r2 g := by
  let path := fun t : ℝ => (t*a,g*(t*a))
  have he : (a,g*a) = path 1 := by simp [path]
  rw [he] at hm
  apply (ellipse_models hE hw hr1 hr2 ha hg hg1 d).1
  apply (hm.comp_continuous (by unfold path; fun_prop : ContinuousAt path 1)).congr
  filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
  exact Galin.patch_scale D hE ha hg hg1 w r1 r2 d ht

end AdhesionContactLaw.Paper
