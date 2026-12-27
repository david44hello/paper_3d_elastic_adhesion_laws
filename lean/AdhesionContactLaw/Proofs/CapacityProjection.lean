-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.HdotHalf

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.HdotHalf

/-! Capacity uses an almost-everywhere obstacle in this library. Finiteness of
the infimum supplies a feasible point. Projection then gives an actual
minimizer. For two positive capacities it suffices to prove that the
minimizers overlap. This avoids any pointwise Green function representation. -/

private def Covers (Ω : Set R2) (u : HdotHalf) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, 1 ≤ toLp4 u x

private def Least (Ω : Set R2) (u : HdotHalf) : Prop :=
  Covers Ω u ∧ ∀ v : HdotHalf, Covers Ω v → ‖u‖ ^ 2 ≤ ‖v‖ ^ 2

private lemma finite_seminorm {E : ℝ} (hE : 0 < E) {f : R2 → ℝ}
    (hfin : U_elENN E f ≠ ⊤) : gagliardoEnergyENN univ f < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro h
  exact hfin (ENNReal.mul_eq_top.mpr
    (Or.inl ⟨(ENNReal.ofReal_pos.mpr (show 0 < E / (16 * Real.pi) by positivity)).ne', h⟩))

private lemma covers_of_eq {Ω : Set R2} {v : HdotHalf} {f : R2 → ℝ}
    (heq : (toLp4 v : R2 → ℝ) =ᵐ[volume] f)
    (hf : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ f x) : Covers Ω v := by
  unfold Covers
  filter_upwards [ae_restrict_of_ae heq, hf] with x hx hy
  exact hx.symm ▸ hy

private theorem project_capacity {E : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {Ω : Set R2} (hfin : K_varENN E Ω ≠ ⊤) :
    ∃ u : HdotHalf, Least Ω u ∧ 2 * U_elENN E (reprFunc u) = K_varENN E Ω := by
  have hfeas : ∃ v : HdotHalf, Covers Ω v := by
    have hinf : (⨅ (f : R2 → ℝ) (_ : Measurable f) (_ : MemLp f 4 volume)
        (_ : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ f x), U_elENN E f) < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro h
      exact hfin (ENNReal.mul_eq_top.mpr (Or.inl ⟨by norm_num, h⟩))
    simp only [iInf_lt_iff] at hinf
    obtain ⟨f,hfm,hfl,hge,hf⟩ := hinf
    obtain ⟨v,hv⟩ := exists_HdotHalf_of_func hfm hfl (finite_seminorm hE hf.ne)
    exact ⟨v, covers_of_eq hv hge⟩
  obtain ⟨u, ⟨hu, hmin⟩, _⟩ := exists_unique_obstacle_minimizer D Ω (fun _ => 1) hfeas
  have hleast : Least Ω u := by
    refine ⟨hu, fun v hv => ?_⟩
    have hh := hmin v hv
    rw [U_el_eq_norm_sq hE.le, U_el_eq_norm_sq hE.le] at hh
    exact le_of_mul_le_mul_left hh (by positivity)
  have hge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ reprFunc u x := by
    filter_upwards [ae_restrict_of_ae (reprFunc_ae_eq u), hu] with x hx hx'
    rw [hx]
    exact hx'
  have hfinu : U_elENN E (reprFunc u) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gagliardoEnergyENN_lt_top_of_ae_toLp4 (reprFunc_measurable u) (reprFunc_ae_eq u)).ne
  refine ⟨u, hleast, ?_⟩
  unfold K_varENN
  congr 1
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun hfm => le_iInf fun hfl => le_iInf fun hfge => ?_
    by_cases ht : U_elENN E f = ⊤
    · exact ht.symm ▸ le_top
    obtain ⟨v,hv⟩ := exists_HdotHalf_of_func hfm hfl (finite_seminorm hE ht)
    apply (ENNReal.toReal_le_toReal hfinu ht).mp
    change U_el E (reprFunc u) ≤ U_el E f
    rw [U_el_eq_of_ae_toLp4 hE.le (reprFunc_ae_eq u), U_el_eq_of_ae_toLp4 hE.le hv.symm]
    exact mul_le_mul_of_nonneg_left (hleast.2 v (covers_of_eq hv hfge)) (by positivity)
  · exact iInf_le_of_le (reprFunc u) (iInf_le_of_le (reprFunc_measurable u)
      (iInf_le_of_le (reprFunc_memLp u) (iInf_le _ hge)))

private theorem variation_nonnegative {Ω : Set R2} {u v : HdotHalf} (hu : Least Ω u)
    (hv : ∀ᵐ x ∂volume, 0 ≤ toLp4 v x) : 0 ≤ inner ℝ u v := by
  by_contra! h
  let t := -(inner ℝ u v) / (‖v‖ ^ 2 + 1)
  have ht : 0 < t := div_pos (neg_pos.mpr h) (by positivity)
  have hcov : Covers Ω (u + t • v) := by
    unfold Covers
    rw [toLp4_add, toLp4_smul]
    filter_upwards [hu.1, ae_restrict_of_ae hv,
      ae_restrict_of_ae (Lp.coeFn_add (toLp4 u) (t • toLp4 v)),
      ae_restrict_of_ae (Lp.coeFn_smul t (toLp4 v))] with x hx hy hsum hsmul
    rw [hsum, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
    exact hx.trans (le_add_of_nonneg_right (mul_nonneg ht.le hy))
  have hh := hu.2 _ hcov
  rw [norm_add_sq_real, norm_smul, inner_smul_right_H, mul_pow, Real.norm_of_nonneg ht.le] at hh
  have heq : t * (‖v‖ ^ 2 + 1) = -(inner ℝ u v) := div_mul_cancel₀ _ (by positivity)
  have hneg : t * (2 * inner ℝ u v + t * ‖v‖ ^ 2) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith)
  linarith

private lemma disjoint_coords {a b : ℝ} (h : min a b = 0) :
    0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at h
    subst a
    simp [hab]
  · rw [min_eq_right hba] at h
    subst b
    simp [hba]

private lemma nonzero_field {E : ℝ} {Ω : Set R2} {u : HdotHalf}
    (hp : 0 < K_varENN E Ω)
    (he : 2 * U_elENN E (reprFunc u) = K_varENN E Ω) :
    ¬ (∀ᵐ x ∂volume, toLp4 u x = 0) := by
  intro h
  have hz : ∀ᵐ x ∂volume, reprFunc u x = 0 := by
    filter_upwards [reprFunc_ae_eq u, h] with x hx h0
    exact hx.trans h0
  have hzero : gagliardoEnergyENN univ (reprFunc u) = 0 := by
    simp only [gagliardoEnergyENN, Measure.restrict_univ]
    refine le_antisymm ?_ bot_le
    rw [← lintegral_zero (μ := (volume : Measure R2))]
    refine lintegral_mono_ae ?_
    filter_upwards [hz] with x hx
    change (∫⁻ y, ENNReal.ofReal ((reprFunc u x - reprFunc u y) ^ 2 / ‖x-y‖ ^ 3)) ≤ 0
    rw [← lintegral_zero (μ := (volume : Measure R2))]
    refine lintegral_mono_ae ?_
    filter_upwards [hz] with y hy
    simp [hx,hy]
  rw [← he, U_elENN, U_gagENN, hzero, mul_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/-- If two minimizing fields had zero minimum almost everywhere, they would be
nonnegative and disjoint. Their difference fields have nonpositive pointwise
product, but minimality forces a nonnegative scalar product. Equality would
make the cross product vanish almost everywhere, excluding two nonzero fields. -/
private theorem overlap {Ω : Set R2} {u v : HdotHalf} (hu : Least Ω u)
    (hnu : ¬ (∀ᵐ x ∂volume, toLp4 u x = 0)) (hnv : ¬ (∀ᵐ x ∂volume, toLp4 v x = 0)) :
    volume {x : R2 | min (reprFunc u x) (reprFunc v x) ≠ 0} ≠ 0 := by
  intro h
  have hz : ∀ᵐ x ∂volume, min (reprFunc u x) (reprFunc v x) = 0 := ae_iff.mpr h
  have hf : ∀ᵐ x ∂volume, 0 ≤ toLp4 u x ∧ 0 ≤ toLp4 v x ∧ toLp4 u x * toLp4 v x = 0 := by
    filter_upwards [hz, reprFunc_ae_eq u, reprFunc_ae_eq v] with x hx hu' hv'
    exact disjoint_coords (by rwa [← hu', ← hv'])
  have hinner := variation_nonnegative (v := v) hu (hf.mono fun _ hx => hx.2.1)
  let f := fun p : R2 × R2 => inner ℝ (u.val p) (v.val p)
  have hint : Integrable f gagliardoProdMeasure := L2.integrable_inner u.val v.val
  have hid : ∀ᵐ p ∂gagliardoProdMeasure,
      -f p = toLp4 u p.1 * toLp4 v p.2 + toLp4 u p.2 * toLp4 v p.1 ∧ 0 ≤ -f p := by
    filter_upwards [diff_eq u, diff_eq v,
      ae_gagliardo_of_ae_prod (Measure.quasiMeasurePreserving_fst.ae hf),
      ae_gagliardo_of_ae_prod (Measure.quasiMeasurePreserving_snd.ae hf)] with p hp hq h1 h2
    have heq : -f p = toLp4 u p.1 * toLp4 v p.2 + toLp4 u p.2 * toLp4 v p.1 := by
      unfold f
      simp only [hp, hq, RCLike.inner_apply, conj_trivial]
      linear_combination -h1.2.2 - h2.2.2
    exact ⟨heq, heq.symm ▸ add_nonneg (mul_nonneg h1.1 h2.2.1) (mul_nonneg h2.1 h1.2.1)⟩
  have hnn : 0 ≤ᵐ[gagliardoProdMeasure] (fun p => -f p) := hid.mono fun _ hp => hp.2
  have hint0 : (∫ p, -f p ∂gagliardoProdMeasure) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnn)
    rw [integral_neg, neg_nonpos]
    exact (L2.inner_def (𝕜 := ℝ) u.val v.val) ▸ hinner
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint.neg).mp hint0
  have hcross : ∀ᵐ p ∂gagliardoProdMeasure, toLp4 u p.1 * toLp4 v p.2 = 0 := by
    filter_upwards [hid, hae,
      ae_gagliardo_of_ae_prod (Measure.quasiMeasurePreserving_fst.ae hf),
      ae_gagliardo_of_ae_prod (Measure.quasiMeasurePreserving_snd.ae hf)] with p hp hp0 h1 h2
    change -f p = 0 at hp0
    exact le_antisymm (by linarith [hp.1, mul_nonneg h2.1 h1.2.1]) (mul_nonneg h1.1 h2.2.1)
  apply hnu
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_prod_of_ae_gagliardo hcross)] with x hx
  by_contra hne
  apply hnv
  filter_upwards [hx] with y hy
  exact (mul_eq_zero.mp hy).resolve_left hne

/-- Finite capacity suffices for attainment of the almost-everywhere obstacle. -/
theorem capacity_attained {E : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {Ω : Set R2} (hfin : K_varENN E Ω ≠ ⊤) :
    ∃ v : R2 → ℝ, Measurable v ∧ MemLp v 4 volume ∧
      (∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x) ∧ 2 * U_elENN E v = K_varENN E Ω := by
  obtain ⟨u, hu, he⟩ := project_capacity D hfin
  refine ⟨reprFunc u, reprFunc_measurable u, reprFunc_memLp u, ?_, he⟩
  filter_upwards [ae_restrict_of_ae (reprFunc_ae_eq u), hu.1] with x hx hy
  rw [hx]
  exact hy

theorem strict_capacity_union {E : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {N : ℕ} (A : Fin N → Set R2) (i j : Fin N) (hne : i ≠ j)
    (hi : 0 < K_varENN E (A i)) (hj : 0 < K_varENN E (A j))
    (hfin : ∀ k, K_varENN E (A k) ≠ ⊤) :
    K_varENN E (⋃ k, A k) < ∑ k, K_varENN E (A k) := by
  obtain ⟨u, hu, he⟩ := project_capacity D (hfin i)
  obtain ⟨v, hv, he'⟩ := project_capacity D (hfin j)
  have ho := overlap hu (nonzero_field hi he) (nonzero_field hj he')
  have hg {Ω : Set R2} {z : HdotHalf} (hz : Least Ω z) :
      ∀ᵐ x ∂volume.restrict Ω, 1 ≤ reprFunc z x := by
    filter_upwards [ae_restrict_of_ae (reprFunc_ae_eq z), hz.1] with x hx hy
    rw [hx]
    exact hy
  have hf (z : HdotHalf) : U_elENN E (reprFunc z) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gagliardoEnergyENN_lt_top_of_ae_toLp4 (reprFunc_measurable z) (reprFunc_ae_eq z)).ne
  exact theorem_4c_N_island_strict_subadditivity hE A i j hne
    (reprFunc_measurable u) (reprFunc_measurable v) (reprFunc_memLp u) (reprFunc_memLp v)
    (hg hu) (hg hv) he.symm he'.symm (hf u) (hf v) hfin ho

end AdhesionContactLaw.HdotHalf
