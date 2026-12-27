-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.RadialDerivative
public import AdhesionContactLaw.Proofs.AnnulusRims

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Radial

/-! The inner rim has strictly positive rate. At fixed outer radius one,
a small fraction of the lowest quantiles can be placed deeper in the
hole. Interaction with the rest declines linearly with this fraction.
The replacement charge costs only the square of the fraction. -/

private lemma K_strict {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1) :
    ellipticK p < ellipticK q := by
  have hc {m : ℝ} (h₀ : 0 ≤ m) (h₁ : m < 1) :
      Continuous (fun θ : ℝ => (√(1-m*sin θ^2))⁻¹) :=
    (Continuous.sqrt (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
      (fun θ => (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos h₀ h₁ θ)).ne')
  have hq0 := hp.trans hpq.le
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) (hc hp (hpq.trans hq)).continuousOn (hc hq0 hq).continuousOn
  · intro θ _
    exact inv_anti₀ (Real.sqrt_pos.mpr (one_sub_m_sin_sq_pos hq0 hq θ))
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (sin θ)]))
  · refine ⟨Real.pi/2, ⟨by positivity, le_rfl⟩, ?_⟩
    simp only [Real.sin_pi_div_two,one_pow,mul_one]
    rw [← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by linarith : 0 < 1-q))
      (Real.sqrt_lt_sqrt (by linarith) (by linarith : 1-q < 1-p))

private lemma K_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1) :
    ellipticK p ≤ ellipticK q := by
  rcases hpq.eq_or_lt with e|h
  · rw [e]
  exact (K_strict hp h hq).le

private noncomputable def spare (b : ℝ) :=
  (2 / Real.pi^2) * (ellipticK (b^2) - ellipticK (b^2/4))

private lemma spare_pos {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : 0 < spare b := by
  exact mul_pos (by positivity) (sub_pos.mpr
    (K_strict (by positivity) (by nlinarith) (by nlinarith)))

private lemma interaction_gap {b x y z : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hx : x ∈ Icc (b^2/4) (b^2/2)) (hy : b ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    G_axiENN x z + ENNReal.ofReal (spare b) ≤ G_axiENN y z := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hxz : x < z := by nlinarith [hx.2]
  have hz0 := hx0.trans hxz
  rcases hyz.eq_or_lt with e|hlt
  · subst y; simp [G_axiENN]
  have h1 : x^2/z^2 ≤ b^2/4 := by
    rw [← div_pow, show b^2/4 = (b/2)^2 by ring]
    have h : x/z ≤ b/2 := (div_le_iff₀ hz0).mpr (by nlinarith [hx.2])
    gcongr
  have h2 : b^2 ≤ y^2/z^2 := by
    rw [← div_pow]
    have h : b ≤ y/z := (le_div_iff₀ hz0).mpr (by nlinarith)
    gcongr
  have h3 : y^2/z^2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  rw [kernelENN_eq hx0 hxz, kernelENN_eq (hb.trans_le hy) hlt,
    ← ENNReal.ofReal_add (kernel_pos hx0 hxz).le (spare_pos hb hb1).le]
  apply ENNReal.ofReal_le_ofReal
  have hkx := K_mono (by positivity) h1 (by nlinarith)
  have hky := K_mono (by positivity) h2 h3
  have hc : 2 / Real.pi^2 ≤ 2 / (Real.pi^2*z) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
  have hgap : 0 < ellipticK (b^2) - ellipticK (b^2/4) :=
    sub_pos.mpr (K_strict (by positivity) (by nlinarith) (by nlinarith))
  unfold G_axi spare
  linarith [mul_le_mul_of_nonneg_right hc hgap.le,
    mul_le_mul_of_nonneg_left hkx (by positivity : 0 ≤ 2/(Real.pi^2*z)),
    mul_le_mul_of_nonneg_left hky (by positivity : 0 ≤ 2/(Real.pi^2*z))]

private noncomputable def cross (μ ν : Measure ℝ) :=
  ∫⁻ z, ∫⁻ x, G_axiENN x z ∂μ ∂ν

private theorem energy_sum (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ringEnergyENN (μ+ν) =
      ringEnergyENN μ + ringEnergyENN ν + (cross μ ν + cross μ ν) := by
  have hc : (∫⁻ x, ∫⁻ z, G_axiENN x z ∂ν ∂μ) = cross μ ν :=
    lintegral_lintegral_swap measurable_G_axiENN.aemeasurable
  have hc' : (∫⁻ z, ∫⁻ x, G_axiENN z x ∂μ ∂ν) = cross μ ν := by
    unfold cross
    exact lintegral_congr fun z => lintegral_congr fun x => kernelENN_symm z x
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Measurable (fun x => ∫⁻ z, G_axiENN x z ∂μ) :=
    measurable_G_axiENN.lintegral_prod_right'
  unfold ringEnergyENN
  simp_rw [lintegral_add_measure]
  rw [lintegral_add_left (hi μ),lintegral_add_left (hi μ), hc, hc']
  ac_rfl

private theorem energy_scale (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ENNReal) :
    ringEnergyENN (c • ν) = c*(c*ringEnergyENN ν) := by
  unfold ringEnergyENN
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  have hm : Measurable (fun x => ∫⁻ z, G_axiENN x z ∂ν) :=
    measurable_G_axiENN.lintegral_prod_right'
  rw [lintegral_const_mul c hm]

private lemma cross_gain {L H N : Measure ℝ} {b k : ℝ} [IsFiniteMeasure N]
    (hb : 0 < b) (hb1 : b < 1)
    (hm : L univ = N univ)
    (hl : ∀ᵐ y ∂L, y ∈ Icc b k) (hh : ∀ᵐ z ∂H, z ∈ Icc k 1)
    (hn : ∀ᵐ x ∂N, x ∈ Icc (b^2/4) (b^2/2)) :
    cross N H + ENNReal.ofReal (spare b) * N univ * H univ ≤ cross L H := by
  have hmz : Measurable (fun z => ∫⁻ x, G_axiENN x z ∂N) :=
    measurable_G_axiENN.lintegral_prod_left'
  unfold cross
  rw [← lintegral_const (μ := H) (ENNReal.ofReal (spare b)*N univ),
    ← lintegral_add_left hmz]
  refine lintegral_mono_ae ?_
  filter_upwards [hh] with z hz
  have hmz' : Measurable (fun x => G_axiENN x z) :=
    measurable_G_axiENN.comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_const (μ := N) (ENNReal.ofReal (spare b)), ← lintegral_add_left hmz']
  let V := ∫⁻ x, G_axiENN x z + ENNReal.ofReal (spare b) ∂N
  have h : ∀ᵐ y ∂L, V ≤ G_axiENN y z * N univ := by
    filter_upwards [hl] with y hy
    rw [← lintegral_const (μ := N)]
    refine lintegral_mono_ae ?_
    filter_upwards [hn] with x hx
    exact interaction_gap hb hb1 hx hy.1 (hy.2.trans hz.1) hz.2
  have hi := lintegral_mono_ae h
  have hg : Measurable (fun y => G_axiENN y z) := hmz'
  rw [lintegral_const, lintegral_mul_const _ hg, hm] at hi
  by_cases hzN : N univ = 0
  · have hN : N = 0 := Measure.measure_univ_eq_zero.mp hzN
    simp [hN]
  exact (ENNReal.mul_le_mul_iff_left hzN (measure_ne_top N _)).mp hi

private lemma split_charge {q : ℝ → ℝ} (hq : Monotone q) {δ b : ℝ}
    (hd : 0 < δ) (hd1 : δ < 1) (hs : ∀ t, q t ∈ Icc b 1) :
    ∃ L H : Measure ℝ, IsFiniteMeasure L ∧ IsFiniteMeasure H ∧
      uniform.map q = L + H ∧ L univ = ENNReal.ofReal δ ∧ H univ = ENNReal.ofReal (1-δ) ∧
      (∀ᵐ y ∂L, y ∈ Icc b (q δ)) ∧ (∀ᵐ z ∂H, z ∈ Icc (q δ) 1) := by
  let L := (volume.restrict (Ioc 0 δ)).map q
  let H := (volume.restrict (Ioc δ 1)).map q
  have hL : L univ = ENNReal.ofReal δ := by
    simp [L, Measure.map_apply hq.measurable MeasurableSet.univ, Real.volume_Ioc]
  have hH : H univ = ENNReal.ofReal (1-δ) := by
    simp [H, Measure.map_apply hq.measurable MeasurableSet.univ, Real.volume_Ioc]
  refine ⟨L,H,⟨hL ▸ ENNReal.ofReal_lt_top⟩,⟨hH ▸ ENNReal.ofReal_lt_top⟩,?_,hL,hH,?_,?_⟩
  · have hdj : Disjoint (Ioc (0:ℝ) δ) (Ioc δ 1) :=
      Set.disjoint_left.mpr (fun _ hx hy => hy.1.not_ge hx.2)
    unfold uniform L H
    rw [← Ioc_union_Ioc_eq_Ioc hd.le hd1.le, Measure.restrict_union hdj measurableSet_Ioc,
      Measure.map_add _ _ hq.measurable]
  · unfold L
    rw [ae_map_iff (p := fun y => y ∈ Icc b (q δ)) hq.measurable.aemeasurable measurableSet_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ⟨(hs t).1, hq ht.2⟩
  · unfold H
    rw [ae_map_iff (p := fun y => y ∈ Icc (q δ) 1) hq.measurable.aemeasurable measurableSet_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ⟨hq ht.1.le, (hs t).2⟩

private theorem moved_charge {b δ : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hd : 0 < δ) (hd1 : δ < 1)
    {q : ℝ → ℝ} (hq : Monotone q) (hs : ∀ t, q t ∈ Icc b 1)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (b^2/4) (b^2/2))
    (hc : ENNReal.ofReal δ * (ENNReal.ofReal δ * ringEnergyENN ν) ≤
      ENNReal.ofReal (spare b * δ * (1-δ))) :
    K_ringInvENN (b^2/4) 1 + ENNReal.ofReal (spare b * δ * (1-δ)) ≤
      ringEnergyENN (uniform.map q) := by
  obtain ⟨L,H,hL,hH,hdecomp,hl,hh,hyl,hzh⟩ := split_charge hq hd hd1 hs
  let N := ENNReal.ofReal δ • ν
  have hNm : N univ = ENNReal.ofReal δ := by simp [N]
  have hN : IsFiniteMeasure N := ⟨by rw [hNm]; exact ENNReal.ofReal_lt_top⟩
  have hν' : ∀ᵐ x ∂N, x ∈ Icc (b^2/4) (b^2/2) := by
    rw [ae_iff, show N = ENNReal.ofReal δ • ν by rfl, smul_apply, smul_eq_mul,
      ae_iff.mp hν, mul_zero]
  let G := ENNReal.ofReal (spare b * δ * (1-δ))
  have hx : cross N H + G ≤ cross L H := by
    have h := cross_gain hb hb1 (hl.trans hNm.symm) hyl hzh hν'
    rw [hNm, hh, ← ENNReal.ofReal_mul (spare_pos hb hb1).le,
      ← ENNReal.ofReal_mul (mul_pos (spare_pos hb hb1) hd).le] at h
    exact h
  have hself : ringEnergyENN N ≤ G := by
    unfold N
    rw [energy_scale]
    exact hc
  have hprob : IsProbabilityMeasure (N+H) := by
    constructor
    rw [add_apply, hNm, hh, ← ENNReal.ofReal_add hd.le (sub_nonneg.mpr hd1.le),
      add_sub_cancel, ENNReal.ofReal_one]
  have hsupp : (N+H) (Icc (b^2/4) 1)ᶜ = 0 := by
    have hN' : ∀ᵐ x ∂N, x ∈ Icc (b^2/4) 1 :=
      hν'.mono fun _ hx => ⟨hx.1, by nlinarith [hx.2]⟩
    have hH' : ∀ᵐ x ∂H, x ∈ Icc (b^2/4) 1 :=
      hzh.mono fun _ hx => ⟨by nlinarith [hx.1,(hs δ).1],hx.2⟩
    rw [add_apply, show N (Icc (b^2/4) 1)ᶜ = 0 from ae_iff.mp hN',
      show H (Icc (b^2/4) 1)ᶜ = 0 from ae_iff.mp hH', zero_add]
  have hv : K_ringInvENN (b^2/4) 1 ≤ ringEnergyENN (N+H) :=
    iInf_le_of_le _ (iInf_le_of_le hprob (iInf_le _ hsupp))
  rw [hdecomp]
  refine (add_le_add hv le_rfl).trans ?_
  rw [energy_sum, energy_sum]
  calc
    _ ≤ G + ringEnergyENN H + (cross N H + cross N H) + G :=
      add_le_add (add_le_add (add_le_add hself le_rfl) le_rfl) le_rfl
    _ = 0 + ringEnergyENN H + ((cross N H + G) + (cross N H + G)) := by rw [zero_add]; ac_rfl
    _ ≤ _ := add_le_add (add_le_add bot_le le_rfl) (add_le_add hx hx)

theorem strict_cost {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    invCost (b^2/4) 1 < invCost b 1 := by
  have hlow : 0 < b^2/4 := by positivity
  have hmiddle : b^2/4 < b^2/2 := by nlinarith
  obtain ⟨p,hp,hps,he⟩ := near_optimal hlow hmiddle zero_lt_one
  let ν := uniform.map p
  have hprob : IsProbabilityMeasure ν :=
    ⟨by unfold ν; rw [Measure.map_apply hp.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hs : ∀ᵐ x ∂ν, x ∈ Icc (b^2/4) (b^2/2) := by
    refine (ae_map_iff (p := fun x => x ∈ Icc (b^2/4) (b^2/2))
      hp.measurable.aemeasurable measurableSet_Icc).mpr (Eventually.of_forall hps)
  let C := invCost (b^2/4) (b^2/2) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hS := spare_pos hb hb1
  let δ := min (1/2) (spare b/(2*C))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd2 : δ ≤ 1/2 := min_le_left _ _
  have hd1 : δ < 1 := by linarith
  have hδ : δ*(2*C) ≤ spare b := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (min_le_right _ _)
  let gain := spare b * δ * (1-δ)
  have hg : 0 < gain := mul_pos (mul_pos hS hd) (sub_pos.mpr hd1)
  have hcost : ENNReal.ofReal δ * (ENNReal.ofReal δ * ringEnergyENN ν) ≤ ENNReal.ofReal gain := by
    have h1 : δ*C ≤ spare b * (1-δ) := by nlinarith
    have h2 : δ*(δ*C) ≤ gain := by unfold gain; nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
    refine (mul_le_mul_right (mul_le_mul_right he _) _).trans ?_
    rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul hd.le]
    exact ENNReal.ofReal_le_ofReal h2
  obtain ⟨q,hq,hqs,hqE⟩ := near_optimal hb hb1 (half_pos hg)
  have h := (moved_charge hb hb1 hd hd1 hq hqs hs hcost).trans hqE
  have hJ : 0 < invCost b 1 := K_ringInvENN_toReal_pos hb hb1
  have ht := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [ENNReal.toReal_add (K_ringInvENN_lt_top hlow (by nlinarith)).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hg.le] at ht
  change invCost (b^2/4) 1 + gain ≤ invCost b 1 + gain/2 at ht
  linarith

/-- The (unnormalized) stiffness strictly decreases to first order when
the inner radius increases at fixed outer radius. -/
theorem kappa_deriv_neg {E b : ℝ} (hE : 0 < E) (hb : 0 < b) (hb1 : b < 1) :
    deriv (fun r => K_ring E r 1) b < 0 := by
  let J := fun x => invCost x 1
  let κ := fun x => K_ring E x 1
  have hJ : 0 < J b := K_ringInvENN_toReal_pos hb hb1
  have hk : 0 < κ b := div_pos hE hJ
  have hdiff : DifferentiableAt ℝ κ b := differentiable_kappa E hb hb1
  have heq : J = fun x => E / κ x := by
    funext x
    change J x = E / (E / J x)
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hE.ne']
  have hdiffJ : DifferentiableAt ℝ J b := by
    rw [heq]
    exact (differentiableAt_const _).div hdiff hk.ne'
  have hleft : b^2/4 ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by nlinarith⟩
  have hlt : b^2/4 < b := by nlinarith
  have hpos : 0 < deriv J b := by
    refine lt_of_lt_of_le ?_ (invCost_unit_convex.slope_le_deriv hleft ⟨hb,hb1⟩ hlt hdiffJ)
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr (strict_cost hb hb1)) (sub_pos.mpr hlt)
  have hd : HasDerivAt κ (-(deriv J b) / (J b)^2 * E) b := by
    have h := (hdiffJ.hasDerivAt.inv hJ.ne').mul_const E
    convert h using 1
    ext x
    change E / J x = (J x)⁻¹ * E
    ring
  change deriv κ b < 0
  rw [hd.deriv]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (sq_pos_of_pos hJ)) hE

/-- Strict upper companion to the strict excess over the equal-area force. -/
theorem projection_bound {E b a w : ℝ} (hE : 0 < E) (hb : 0 < b) (hba : b < a) (hw : 0 < w) :
    let κ := fun r => K_ring E r 1
    let ρ := b/a
    let Gin := -deriv κ ρ / (4*Real.pi*b)
    let Gout := (κ ρ - ρ * deriv κ ρ) / (4*Real.pi*a)
    0 < Gin ∧ K_ring E b a * √(w/Gout) <
      √(4*w*K_ring E b a*(Real.pi*a^2)) := by
  intro κ ρ Gin Gout
  have ha := hb.trans hba
  have hρ := div_pos hb ha
  have hρ1 := (div_lt_one ha).mpr hba
  have hi : 0 < Gin := div_pos (neg_pos.mpr (kappa_deriv_neg hE hρ hρ1)) (by positivity)
  obtain ⟨_,_,_,hlt,hon⟩ := annulus_rim_response hE hb hba (differentiable_kappa E hρ hρ1)
  have ho : 0 < Gout := hi.trans hlt
  have hK : 0 < K_ring E b a := div_pos hE (K_ringInvENN_toReal_pos hb hba)
  have hpos : 0 < K_ring E b a * √(w/Gout) := by positivity
  refine ⟨hi, ?_⟩
  have heq := (hon w hw).2.2
  rw [heq] at hpos ⊢
  exact Real.sqrt_lt_sqrt (Real.sqrt_pos.mp hpos).le
    (mul_lt_mul_of_pos_left (sub_lt_self _ (mul_pos (by positivity) (div_pos hi ho))) (by positivity))

end AdhesionContactLaw.Radial
