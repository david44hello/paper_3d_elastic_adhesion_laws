-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.SmoothTest
public import AdhesionContactLaw.Proofs.TraceVariation
public import AdhesionContactLaw.Proofs.StrongMotion
@[expose] public section
open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw
namespace WeakTest

/-- The bounded version of homogeneous smooth density. This is the
positive mollifier and cutoff construction in Brasco, Gómez-Castro and
Vázquez, arXiv:2007.08000, Theorem 3.1, proof part 1, with n = p = 2
and s = 1/2. Take a subsequence for a.e. convergence by (3.1).
The input has no patch, pressure, equilibrium or contact data. -/
def SmoothDensity : Prop :=
  ∀ v : R2 → ℝ, FiniteField v → ∀ M : ℝ, 0 ≤ M → (∀ x, |v x| ≤ M) →
    ∃ a : ℕ → R2 → ℝ, (∀ n, SmoothPlane (a n) ∧ HasCompactSupport (a n) ∧
      FiniteField (a n) ∧ ∀ x, |a n x| ≤ M) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => a n x) atTop (𝓝 (v x))) ∧
      ∀ E : ℝ, Tendsto (fun n => U_el E (fun x => a n x - v x)) atTop (𝓝 0)

def SmoothBalance (Ω : Set R2) (p : R2 → ℝ) (L : (R2 → ℝ) → ℝ) : Prop :=
  ∀ f : R2 → ℝ, SmoothPlane f → HasCompactSupport f →
    L f = ∫ x in Ω, p x * f x

noncomputable def clip (n : ℕ) (s : ℝ) : ℝ := min (max s (-(n : ℝ))) (n : ℝ)

theorem clip_bound (n : ℕ) (s : ℝ) : |clip n s| ≤ (n : ℝ) := by
  rw [abs_le]
  exact ⟨le_min (le_max_right _ _) (by linarith [(Nat.cast_nonneg (α := ℝ) n)]), min_le_right _ _⟩

theorem clip_eventually (s : ℝ) : ∀ᶠ n in atTop, clip n s = s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |s|)] with n hn
  rw [clip, max_eq_left (abs_le.mp hn).1, min_eq_left (abs_le.mp hn).2]

theorem clip_mono (n : ℕ) {a b : ℝ} (h : a ≤ b) :
    clip n a ≤ clip n b ∧ clip n b - clip n a ≤ b - a := by
  unfold clip
  constructor
  · gcongr
  · cases le_total a (-(n:ℝ)) with
    | inl ha =>
      rw [max_eq_right ha, min_eq_left (by linarith [(Nat.cast_nonneg (α := ℝ) n)] : -(n:ℝ) ≤ n)]
      exact sub_le_iff_le_add.mpr ((min_le_left _ _).trans (max_le (by linarith) (by linarith)))
    | inr ha =>
      rw [max_eq_left ha, max_eq_left (ha.trans h)]
      rcases le_total a (n:ℝ) with han | han
      · rw [min_eq_left han]
        linarith [min_le_left b (n:ℝ)]
      · rw [min_eq_right han, min_eq_right (han.trans h)]
        linarith

theorem clip_contractions (n : ℕ) (a b : ℝ) :
    (clip n a - clip n b)^2 ≤ (a-b)^2 ∧
    ((clip n a - a) - (clip n b - b))^2 ≤ (a-b)^2 := by
  rcases le_total a b with h | h
  · obtain ⟨h₁,h₂⟩ := clip_mono n h
    constructor <;> rw [sq_le_sq, abs_le,abs_of_nonpos (sub_nonpos.mpr h)] <;> constructor <;> linarith
  · obtain ⟨h₁,h₂⟩ := clip_mono n h
    constructor <;> rw [sq_le_sq, abs_le,abs_of_nonneg (sub_nonneg.mpr h)] <;> constructor <;> linarith

theorem finite_clip {v : R2 → ℝ} (hv : FiniteField v) (n : ℕ) :
    FiniteField (fun x => clip n (v x)) := by
  have hm : Measurable (fun x => clip n (v x)) := (hv.1.max measurable_const).min measurable_const
  refine ⟨hm,hv.2.1.abs.mono' hm.aestronglyMeasurable ?_,lt_of_le_of_lt ?_ hv.2.2⟩
  · have hz : clip n 0 = 0 := by simp [clip]
    filter_upwards with x
    change ‖clip n (v x)‖ ≤ |v x|
    rw [Real.norm_eq_abs, ← sq_le_sq]
    simpa only [hz,sub_zero] using (clip_contractions n (v x) 0).1
  · unfold gagliardoEnergyENN
    refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right (clip_contractions n _ _).1 (by positivity)

theorem clip_converges {v : R2 → ℝ} (hv : FiniteField v) (E : ℝ) :
    Tendsto (fun n => U_el E (fun x => clip n (v x) - v x)) atTop (𝓝 0) := by
  let e := fun (n : ℕ) (x : R2) => clip n (v x) - v x
  have hm (n : ℕ) : Measurable (e n) := (finite_clip hv n).1.sub hv.1
  have ht : Tendsto (fun n => ∫ z, differenceQuotient (e n) z ^ 2) atTop
      (𝓝 (∫ _ : PairPlane, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => differenceQuotient v z ^ 2)
      (fun n => ((quotient_meas (hm n)).pow_const 2).aestronglyMeasurable)
      (quotient_mem hv).integrable_sq ?_ ?_
    · intro n
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _), quotient_sq, quotient_sq]
      exact div_le_div_of_nonneg_right (clip_contractions n _ _).2 (by positivity)
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      filter_upwards [clip_eventually (v z.1), clip_eventually (v z.2)] with n h₁ h₂
      simp [differenceQuotient,e,h₁,h₂]
  have he := ht.const_mul (ENNReal.ofReal (E/(16*Real.pi))).toReal
  rw [integral_zero, mul_zero] at he
  exact he.congr' (Eventually.of_forall fun n => (energy_quotient E (hm n)).symm)

theorem pairing_limit {E C : ℝ} {L : (R2 → ℝ) → ℝ}
    (hL : ∀ f g, FiniteField f → FiniteField g →
      (L f - L g)^2 ≤ C * U_el E (fun x => f x - g x))
    {a : ℕ → R2 → ℝ} {v : R2 → ℝ} (ha : ∀ n, FiniteField (a n)) (hv : FiniteField v)
    (h : Tendsto (fun n => U_el E (fun x => a n x - v x)) atTop (𝓝 0)) :
    Tendsto (fun n => L (a n)) atTop (𝓝 (L v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := h.const_mul C
  rw [mul_zero] at ht
  have hl := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => sq_nonneg (L (a n) - L v)) (fun n => hL _ _ (ha n) hv))
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using hl

theorem extend {Ω : Set R2} {p : R2 → ℝ} {E C : ℝ} {L : (R2 → ℝ) → ℝ}
    (hd : SmoothDensity) (hp : IntegrableOn p Ω volume)
    (hL : ∀ f g, FiniteField f → FiniteField g →
      (L f - L g)^2 ≤ C * U_el E (fun x => f x - g x))
    (hw : SmoothBalance Ω p L)
    (v : R2 → ℝ) (hv : FiniteField v)
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Ω, |v x| ≤ M) :
    L v = ∫ x in Ω, p x * v x := by
  have aux (f : R2 → ℝ) (hf : FiniteField f) (M : ℝ) (hM : 0 ≤ M) (b : ∀ x, |f x| ≤ M) :
      L f = ∫ x in Ω, p x * f x := by
    obtain ⟨a,ha,hae,hen⟩ := hd f hf M hM b
    have hlim := pairing_limit hL (fun n => (ha n).2.2.1) hf (hen E)
    apply tendsto_nhds_unique hlim
    simp_rw [show ∀ n, L (a n) = ∫ x in Ω, p x * a n x from fun n => hw _ (ha n).1 (ha n).2.1]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖p x‖ * M)
      (fun n => hp.aestronglyMeasurable.mul (ha n).2.2.1.1.aestronglyMeasurable)
      (hp.norm.mul_const M) ?_ ?_
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le ((ha n).2.2.2 x)) (norm_nonneg _)
    · filter_upwards [ae_restrict_of_ae hae] with x hx
      exact hx.const_mul _
  obtain ⟨M,hM⟩ := hb
  apply tendsto_nhds_unique (pairing_limit hL (finite_clip hv) hv (clip_converges hv E))
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with n hn
  rw [aux _ (finite_clip hv n) n (by positivity) (fun x => clip_bound n (v x))]
  apply integral_congr_ae
  filter_upwards [hM] with x hx
  have hle := abs_le.mp (hx.trans hn)
  rw [clip, max_eq_left hle.1, min_eq_left hle.2]

open HdotHalf

theorem isotropic {Ω : Set R2} {p u : R2 → ℝ} {E : ℝ} (hE : 0 < E)
    (hd : SmoothDensity) (hp : IntegrableOn p Ω volume) (hu : FiniteField u)
    (hw : SmoothBalance Ω p (B_el E u)) (v : R2 → ℝ) (hv : FiniteField v)
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Ω, |v x| ≤ M) :
    B_el E u v = ∫ x in Ω, p x * v x := by
  refine extend (E := E) (C := 4 * U_el E u) hd hp ?_ hw v hv hb
  intro f g hf hg
  rw [← pairing_difference hE hu hf hg]
  obtain ⟨U,hU⟩ := exists_HdotHalf_of_func hu.1 hu.2.1 hu.2.2
  have hz := hf.difference hg
  obtain ⟨Z,hZ⟩ := exists_HdotHalf_of_func hz.1 hz.2.1 hz.2.2
  rw [B_el_eq_inner_of_ae_toLp4 hE hu.1 hz.1 hU.symm hZ.symm,
    U_el_eq_of_ae_toLp4 hE.le hU.symm,U_el_eq_of_ae_toLp4 hE.le hZ.symm]
  have h := abs_real_inner_le_norm U Z
  rw [mul_pow]
  calc
    _ ≤ (E / 2)^2 * (‖U‖ * ‖Z‖)^2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h.trans (le_abs_self _))) (sq_nonneg _)
    _ = _ := by ring
end WeakTest
end AdhesionContactLaw
