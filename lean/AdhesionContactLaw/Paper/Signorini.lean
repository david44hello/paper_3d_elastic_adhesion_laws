-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.PressureVariation

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- The pressure of a contact solution annihilates polar exceptions.
Every finite-energy quasi-continuous competitor therefore obeys
the supporting inequality, even for a singular pressure. -/
theorem ContactPressure.minimum {E d : ℝ} (hE : 0 < E) {h u : R2 → ℝ}
    {p : Measure R2} [IsFiniteMeasure p] (P : ContactPressure E d h u p)
    (hh : Continuous h) {v : R2 → ℝ} (hv : FiniteField v) (hq : HalfQuasiContinuous v)
    (ho : outerHalfCap {x | v x < d-h x} = 0) : U_el E u ≤ U_el E v := by
  have hz := P.ignores_polar (measurableSet_lt hv.1 (measurable_const.sub hh.measurable)) ho
  have hle : u ≤ᵐ[p] v := by
    filter_upwards [P.contact,show ∀ᵐ x ∂p, ¬ v x < d-h x from ae_iff.mpr (by
      simpa only [not_not,Pi.sub_apply] using hz)] with x hx hnv
    exact hx.le.trans (le_of_not_gt hnv)
  apply ENNReal.toReal_mono (Galin.finite_elastic hv E)
  apply Galin.energy_ge_of_pairing hE P.field hv
  obtain ⟨hi,hb⟩ := P.weak v hv hq
  obtain ⟨hi',hb'⟩ := P.weak u P.field P.quasi
  rw [hb,hb']
  exact integral_mono_ae hi' hi hle

theorem homogeneous_compare {E α a b : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {h u v : R2 → ℝ} (hh : Continuous h) (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α*h x)
    {p q : Measure R2} [IsFiniteMeasure p] (P : ContactPressure E a h u p)
    (Q : ContactPressure E b h v q) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (ha : a = c*b) (hs : c*t^α = 1) :
    U_el E u ≤ c^2 * (t⁻¹ * U_el E v) := by
  let w := dilate t v
  have hw : FiniteField w := (dilation_motion ht).finite Q.field
  have hqw : HalfQuasiContinuous w := (dilation_motion ht).quasi D Q.quasi
  have hcv : FiniteField (fun x => c*w x) := by
    have he : (fun x => w x + (c-1)*w x) = (fun x => c*w x) := by funext x; ring
    rw [← he]
    exact hw.shift hw _
  have hqc : HalfQuasiContinuous (fun x => c*w x) := by
    intro ε hε
    obtain ⟨O,ho,hsmall,hcont⟩ := hqw ε hε
    exact ⟨O,ho,hsmall,continuousOn_const.mul hcont⟩
  have heq : {x | c*w x < a-h x} = (fun x => t • x) ⁻¹' {x | v x < b-h x} := by
    ext x
    change c*v (t • x) < a-h x ↔ v (t • x) < b-h (t • x)
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hc,mul_sub,hom t ht x,← mul_assoc,hs,one_mul]
    rw [ha]
  have hmin := P.minimum hE hh hcv hqc (heq.symm ▸ (dilation_motion ht).polar D Q.obstacle)
  refine hmin.trans_eq ?_
  have hval := hw.expand hE hw (c-1)
  rw [show (fun x => w x + (c-1)*w x) = (fun x => c*w x) by funext x; ring,
    Galin.B_self hE hw] at hval
  rw [hval,← U_el_dilate E v ht]
  unfold w
  ring

namespace Paper

theorem thm_1b_signorini_pressure {E d : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {h u : R2 → ℝ} (hh : Continuous h)
    (hd : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hg : Continuous (fun x => fderiv ℝ h x x))
    {p : Measure R2} [IsFiniteMeasure p] (P : ContactPressure E d h u p) :
    U_el E u = (∫ x, fderiv ℝ h x x ∂p) ∧
    (∫ x, 2*fderiv ℝ h x x + h x ∂p) = p.real univ*d ∧
    (ContDiff ℝ 1 h → ∀ z : R2, (∫ x, fderiv ℝ h x z ∂p) = 0) ∧
    (∀ α : ℝ, 0 < α → (∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α*h x) →
      U_el E u = α/(2*α+1) * p.real univ * d) := by
  have hw := P.work hE
  have hi := P.compact_integral hh
  have hr := P.radial_work D hh hd hg
  rw [integral_sub (integrable_const d) hi,integral_const,smul_eq_mul] at hw
  refine ⟨hr,?_,P.horizontal D,?_⟩
  · rw [integral_add ((P.compact_integral hg).const_mul 2) hi,integral_const_mul]
    linarith
  · intro α hα hom
    have he (x : R2) : fderiv ℝ h x x = α*h x := by
      have hvar := ContactPressure.radial_deriv zero_lt_one x hd
      simp only [one_smul,div_one] at hvar
      have htrial := (Real.hasDerivAt_rpow_const (x := 1) (p := α) (Or.inl one_ne_zero)).mul_const (h x)
      simp only [Real.one_rpow,mul_one] at htrial
      exact hvar.unique (htrial.congr_of_eventuallyEq
        ((eventually_gt_nhds zero_lt_one).mono fun t ht => hom t ht x))
    simp_rw [he,integral_const_mul] at hr
    field_simp
    linear_combination α * (-hw) + hr

theorem thm_1b_force_scaling {E α d : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {h u v : R2 → ℝ} (hh : Continuous h) (hd : 0 < d) (hα : 0 < α)
    (hdiff : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hg : Continuous (fun x => fderiv ℝ h x x))
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α*h x)
    {p q : Measure R2} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (P : ContactPressure E d h u p) (Q : ContactPressure E 1 h v q) :
    U_el E u = d^(2+1/α) * U_el E v ∧ p.real univ = d^(1+1/α) * q.real univ := by
  let t := d^(1/α)
  have ht : 0 < t := by unfold t; positivity
  have hpow : t^α = d := by
    unfold t
    rw [← Real.rpow_mul hd.le,div_mul_cancel₀ _ hα.ne', Real.rpow_one]
  have ht' : d * (t⁻¹)^α = 1 := by
    rw [Real.inv_rpow ht.le,hpow,mul_inv_cancel₀ hd.ne']
  have h₁ := homogeneous_compare D hh hom P Q hd (inv_pos.mpr ht) (mul_one d).symm ht'
  have h₂ := homogeneous_compare D hh hom Q P (inv_pos.mpr hd) ht (inv_mul_cancel₀ hd.ne').symm
    (by rw [hpow,inv_mul_cancel₀ hd.ne'])
  rw [inv_inv] at h₁
  have he : U_el E u = d^2 * (t * U_el E v) := by
    apply le_antisymm h₁
    field_simp at h₂ ⊢
    linarith
  refine ⟨?_,?_⟩
  · rw [Real.rpow_add hd,Real.rpow_two,he,mul_assoc]
  · rw [(thm_1b_signorini_pressure D hh hdiff hg P).2.2.2 α hα hom,
      (thm_1b_signorini_pressure D hh hdiff hg Q).2.2.2 α hα hom] at he
    rw [Real.rpow_add hd,Real.rpow_one]
    change _ = d*t*q.real univ
    field_simp at he
    linarith

/-- **Strict positivity of elastic energy and contact load for Signorini contact**
whenever $h(0) = 0$ and $d > 0$ (no non-degeneracy assumption on $p$ needed). -/
theorem thm_1b_strict_pos {E d : ℝ} (hE : 0 < E) (hd : 0 < d)
    {h u : R2 → ℝ} (hh : Continuous h) (hh0 : h 0 = 0)
    {p : Measure R2} [IsFiniteMeasure p] (P : ContactPressure E d h u p) :
    0 < U_el E u ∧ 0 < p.real univ := by
  have hU_pos : 0 < U_el E u := by
    by_contra hle
    have hU0 : U_el E u = 0 := le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
    have hUENN0 : U_elENN E u = 0 := by
      have hfin : U_elENN E u ≠ ⊤ := Galin.finite_elastic P.field E
      exact (ENNReal.toReal_eq_zero_iff _).mp hU0 |>.resolve_right hfin
    have hu_ae0 : ∀ᵐ x : R2 ∂volume, u x = 0 := by
      rw [ae_iff]
      by_contra hnz
      have hpos := U_elENN_pos_of_memLp_ne_zero hE P.field.1 P.field.2.1 hnz
      rw [hUENN0] at hpos
      exact lt_irrefl 0 hpos
    -- On a small ball B(0, δ), d - h x > 0 so u x = 0 implies u x < d - h x
    have hnhds : ∀ᶠ x in 𝓝 (0 : R2), h x < d :=
      (hh.tendsto 0).eventually (Iio_mem_nhds (by rwa [hh0]))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hsub : Metric.ball (0 : R2) δ ⊆ {x | u x ≠ 0} ∪ {x | u x < d - h x} := by
      intro x hx
      by_cases hux : u x = 0
      · right
        have hlt : h x < d := hball (Metric.mem_ball.mp hx)
        simp only [Set.mem_ofPred_eq, hux]
        linarith
      · exact Or.inl hux
    have hvol_zero : volume (Metric.ball (0 : R2) δ) = 0 := by
      have hvol_sub : volume (Metric.ball (0 : R2) δ) ≤ volume ({x | u x ≠ 0} ∪ {x | u x < d - h x}) :=
        measure_mono hsub
      have hvol_union := measure_union_le (μ := (volume : Measure R2)) {x | u x ≠ 0} {x | u x < d - h x}
      have hvol1 : volume {x | u x ≠ 0} = 0 := ae_iff.mp hu_ae0
      have hvol2 : volume {x | u x < d - h x} = 0 := volume_zero_of_polar P.obstacle
      rw [hvol1, hvol2, add_zero] at hvol_union
      exact le_antisymm (hvol_sub.trans hvol_union) bot_le
    rw [volume_ball_R2 _ hδ.le] at hvol_zero
    have hpos : (0 : ENNReal) < ENNReal.ofReal (Real.pi * δ ^ 2) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact hpos.ne hvol_zero.symm
  have hp_pos : 0 < p.real univ := by
    by_contra hle
    have hp0 : p.real univ = 0 := le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
    have hpm0 : p univ = 0 := (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (measure_ne_top p univ)
    have hp_zero : p = 0 := Measure.measure_univ_eq_zero.mp hpm0
    have hw := P.work hE
    rw [hp_zero, integral_zero_measure] at hw
    linarith
  exact ⟨hU_pos, hp_pos⟩

/-- **Theorem 1(b) without pre-fixing `(x · ∇h)(0) = 0` (discharges P5):**
Takes ANY continuous function `g : R2 → ℝ` agreeing with `fderiv ℝ h x x` on `x ≠ 0`,
proves `g 0 = 0` via the radial Mean Value Theorem (`radial_ext_zero_eq_zero`),
and derives all identities of Theorem 1(b), plus strict positivity `0 < U_el E u ∧ 0 < p.real univ`
and exact homogeneous force scaling `F(d) = d^(1 + 1/α) F(1)`. -/
theorem thm_1b_signorini_complete {E d : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {h g u : R2 → ℝ} (hh : Continuous h)
    (hd : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hg : Continuous g) (hge : ∀ x : R2, x ≠ 0 → g x = fderiv ℝ h x x)
    {p : Measure R2} [IsFiniteMeasure p] (P : ContactPressure E d h u p) :
    g 0 = 0 ∧
    U_el E u = (∫ x, g x ∂p) ∧
    (∫ x, 2 * g x + h x ∂p) = p.real univ * d ∧
    (ContDiff ℝ 1 h → ∀ z : R2, (∫ x, fderiv ℝ h x z ∂p) = 0) ∧
    (∀ α : ℝ, 0 < α → (∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α * h x) →
      U_el E u = α / (2 * α + 1) * p.real univ * d ∧
      (0 < d → 0 < U_el E u ∧ 0 < p.real univ) ∧
      (∀ (v : R2 → ℝ) (q : Measure R2) [IsFiniteMeasure q],
        0 < d → ContactPressure E 1 h v q →
        U_el E u = d ^ (2 + 1 / α) * U_el E v ∧
        p.real univ = d ^ (1 + 1 / α) * q.real univ)) := by
  obtain ⟨hg0, hgeq⟩ := ContactPressure.radial_ext_zero_eq_zero hh hd hg hge
  have hg_cont' : Continuous (fun x => fderiv ℝ h x x) := by
    have : (fun x => fderiv ℝ h x x) = g := funext fun x => (hgeq x).symm
    rwa [this]
  obtain ⟨h1, h2, h3, h4⟩ := thm_1b_signorini_pressure D hh hd hg_cont' P
  refine ⟨hg0, ?_, ?_, h3, ?_⟩
  · simpa only [hgeq] using h1
  · simpa only [hgeq] using h2
  · intro α hα hom
    have hh0 : h 0 = 0 := by
      have h2_eq := hom 2 (by norm_num) 0
      rw [smul_zero] at h2_eq
      have hpow_ne : (2 : ℝ) ^ α ≠ 1 := ne_of_gt (Real.one_lt_rpow (by norm_num) hα)
      have : ((2 : ℝ) ^ α - 1) * h 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hpow_ne)
    exact ⟨h4 α hα hom, fun hd_pos => thm_1b_strict_pos hE hd_pos hh hh0 P,
      fun v q _ hd_pos Q => thm_1b_force_scaling D hh hd_pos hα hd hg_cont' hom P Q⟩

end Paper
end AdhesionContactLaw
