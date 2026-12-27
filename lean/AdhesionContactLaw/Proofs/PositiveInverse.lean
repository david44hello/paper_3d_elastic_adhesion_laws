-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.WeakTest
public import AdhesionContactLaw.Proofs.AnisoGreenAndSlab
@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw

/-- A convolution solver for nonnegative dual loads. Only bounded
indicator loads are needed for strict positivity. -/
structure PositiveInverse (B : (R2 → ℝ) → (R2 → ℝ) → ℝ) where
  kernel : R2 → ℝ
  b : ℝ
  pos : 0 < b
  lower : ∀ z, b / ‖z‖ ≤ kernel z
  solve : ∀ p : R2 → ℝ, Measurable p → MemLp p (4/3) volume → (∀ x, 0 ≤ p x) →
    ∃ v, FiniteField v ∧ (∀ u, FiniteField u → B u v = ∫ x, p x * u x) ∧
      ∀ᵐ x ∂volume, Integrable (fun y => p y * kernel (x-y)) volume ∧
        v x = ∫ y, p y * kernel (x-y)

namespace PositiveInverse
variable {B : (R2 → ℝ) → (R2 → ℝ) → ℝ}

theorem nonnegative (I : PositiveInverse B) (p : R2 → ℝ) (hm : Measurable p)
    (hp : MemLp p (4/3) volume) (hpos : ∀ x, 0 ≤ p x) :
    ∃ v, FiniteField v ∧ (∀ᵐ x ∂volume, 0 ≤ v x) ∧
      ∀ u, FiniteField u → B u v = ∫ x, p x * u x := by
  obtain ⟨v,hv,hB,he⟩ := I.solve p hm hp hpos
  refine ⟨v,hv,?_,hB⟩
  filter_upwards [he] with x hx
  rw [hx.2]
  exact integral_nonneg fun y => mul_nonneg (hpos y)
    ((div_nonneg I.pos.le (norm_nonneg _)).trans (I.lower _))

/-- For a positive-measure bounded set the potential of its indicator
has a strictly positive uniform lower bound on every compact set. -/
theorem probe (I : PositiveInverse B) {S : Set R2} {N : ℝ}
    (hN : 0 ≤ N) (hs : S ⊆ Metric.ball (0:R2) N) (hm : MeasurableSet S)
    (hp : volume S ≠ 0) :
    ∃ v, FiniteField v ∧ (∀ u, FiniteField u → B u v = ∫ x in S, u x) ∧
      (∀ᵐ x ∂volume, 0 ≤ v x) ∧ ∀ K : Set R2, IsCompact K →
        ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, x ∈ K → c ≤ v x := by
  let p := S.indicator (fun _ => (1:ℝ))
  have hf : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono hs) measure_ball_lt_top).ne
  have hpm : Measurable p := measurable_const.indicator hm
  have hl : MemLp p (4/3) volume := memLp_indicator_const _ hm.nullMeasurableSet (1:ℝ) (Or.inr hf)
  have hpos (x : R2) : 0 ≤ p x := by simp [p,indicator]; split <;> norm_num
  obtain ⟨v,hv,hB,he⟩ := I.solve p hpm hl hpos
  refine ⟨v,hv,?_,?_,?_⟩
  · intro u hu
    rw [hB _ hu,← integral_indicator hm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S <;> simp [p,hx]
  · filter_upwards [he] with x hx
    rw [hx.2]
    exact integral_nonneg fun y => mul_nonneg (hpos y)
      ((div_nonneg I.pos.le (norm_nonneg _)).trans (I.lower _))
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:R2)
  let a := I.b / (|R|+N+1)
  have ha : 0 < a := div_pos I.pos (by positivity)
  refine ⟨volume.real S * a,mul_pos (ENNReal.toReal_pos hp hf) ha,?_⟩
  filter_upwards [he] with x hx hxK
  have hxn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hxK
  rw [hx.2]
  have hc : Integrable (S.indicator (fun _ => a)) volume :=
    (integrableOn_const hf).integrable_indicator hm
  have hv := integral_mono_ae hc hx.1
  rw [integral_indicator_const a hm,smul_eq_mul] at hv
  apply hv
  filter_upwards [show ∀ᵐ y : R2 ∂volume, y ≠ x from by simp [ae_iff]] with y hy
  by_cases h : y ∈ S
  · have hyn : ‖y‖ < N := by simpa [Metric.mem_ball] using hs h
    have hxy : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have hle : ‖x-y‖ ≤ |R|+N+1 := by linarith [norm_sub_le x y,le_abs_self R]
    simp only [p,indicator_of_mem h,one_mul]
    exact (div_le_div_of_nonneg_left I.pos.le hxy hle).trans (I.lower _)
  · simp [p,h]

/-- An energy-continuous functional nonpositive on the smooth compact
tests is nonpositive on the entire homogeneous space. -/
theorem extend_nonpos (D : WeakTest.SmoothDensity) {L : (R2 → ℝ) → ℝ} {E C : ℝ}
    (hL : ∀ f g, FiniteField f → FiniteField g →
      (L f - L g)^2 ≤ C * U_el E (fun x => f x - g x))
    (h : ∀ f, FiniteField f → Continuous f → HasCompactSupport f → L f ≤ 0)
    (v : R2 → ℝ) (hv : FiniteField v) : L v ≤ 0 := by
  apply le_of_tendsto (WeakTest.pairing_limit hL (WeakTest.finite_clip hv) hv
    (WeakTest.clip_converges hv E))
  filter_upwards with n
  have hn := WeakTest.finite_clip hv n
  obtain ⟨a,ha,_,he⟩ := D _ hn n (by positivity) (fun x => WeakTest.clip_bound n (v x))
  exact le_of_tendsto (WeakTest.pairing_limit hL (fun k => (ha k).2.2.1) hn (he E))
    (Eventually.of_forall fun k => h _ (ha k).2.2.1 (ha k).1.continuous (ha k).2.1)

/-- A nonzero positive reaction cannot vanish on a set of positive area.
If it did, the potential of the indicator would be orthogonal to the
reaction and would dominate every smooth compact test up to a factor. -/
theorem strict (I : PositiveInverse B) (D : WeakTest.SmoothDensity)
    {u : R2 → ℝ} (hu : FiniteField u) (hn : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hself : 0 < B u u)
    (hpos : ∀ f, FiniteField f → (∀ᵐ x ∂volume, 0 ≤ f x) → 0 ≤ B u f)
    (hlin : ∀ f g, FiniteField f → FiniteField g → ∀ t : ℝ,
      B u (fun x => f x + t*g x) = B u f + t*B u g)
    {E C : ℝ} (hb : ∀ f, FiniteField f → (B u f)^2 ≤ C * U_el E f) :
    ∀ᵐ x ∂volume, 0 < u x := by
  have hL (f g : R2 → ℝ) (hf : FiniteField f) (hg : FiniteField g) :
      (B u f - B u g)^2 ≤ C * U_el E (fun x => f x - g x) := by
    have h := hb _ (hf.shift hg (-1))
    rw [hlin _ _ hf hg] at h
    simpa only [neg_one_mul,← sub_eq_add_neg] using h
  have aux (n : ℕ) : ∀ᵐ x ∂volume, ‖x‖ < (n:ℝ) → u x ≠ 0 := by
    let S := Metric.ball (0:R2) n ∩ {x | u x = 0}
    have hm : MeasurableSet S := Metric.isOpen_ball.measurableSet.inter (measurableSet_eq_fun hu.1 measurable_const)
    suffices hz : volume S = 0 by
      filter_upwards [show ∀ᵐ x ∂volume, x ∉ S from ae_iff.mpr (by simpa using hz)] with x hx hxn
      exact fun h => hx ⟨by simpa [Metric.mem_ball] using hxn,h⟩
    by_contra hz
    obtain ⟨v,hv,hB,hvn,hK⟩ := I.probe (N := n) (by positivity) inter_subset_left hm hz
    have horth : B u v = 0 := by
      rw [hB u hu]
      exact integral_eq_zero_of_ae ((ae_restrict_mem hm).mono fun _ hx => hx.2)
    apply (not_le.mpr hself)
    refine extend_nonpos D hL ?_ u hu
    intro f hf hfc hfs
    obtain ⟨M,hM⟩ := hfs.exists_bound_of_continuous hfc
    obtain ⟨c,hc,hbound⟩ := hK (tsupport f) hfs
    let t := (|M| + 1) / c
    have ht : 0 < t := by unfold t; positivity
    let z := fun x => v x + (-t⁻¹) * f x
    have hzn : ∀ᵐ x ∂volume, 0 ≤ z x := by
      filter_upwards [hvn,hbound] with x hx hxK
      unfold z
      rw [neg_mul,← sub_eq_add_neg,sub_nonneg,inv_mul_le_iff₀ ht]
      by_cases hx' : x ∈ tsupport f
      · have hfx : f x ≤ |M|+1 :=
          (le_abs_self _).trans ((hM x).trans (by linarith [le_abs_self M]))
        have he : t*c = |M|+1 := div_mul_cancel₀ _ hc.ne'
        exact hfx.trans (he ▸ mul_le_mul_of_nonneg_left (hxK hx') ht.le)
      · rw [image_eq_zero_of_notMem_tsupport hx']
        exact mul_nonneg ht.le hx
    have h := hpos z (hv.shift hf _) hzn
    unfold z at h
    rw [hlin _ _ hv hf,horth,zero_add,neg_mul,neg_nonneg] at h
    exact nonpos_of_mul_nonpos_right h (inv_pos.mpr ht)
  filter_upwards [hn,ae_all_iff.mpr aux] with x hx hx'
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact lt_of_le_of_ne hx (hx' n hn).symm

end PositiveInverse
end AdhesionContactLaw
