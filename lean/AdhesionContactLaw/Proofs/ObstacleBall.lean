-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.Subcritical
public import AdhesionContactLaw.Paper.OpenTrace
public import AdhesionContactLaw.Proofs.DiskKelvin

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw.Paper
namespace Obstacle

abbrev Field := R2 → ℝ

/-- General half-order background, independent of the material, profile
and contact state. The representation is the positive finite-energy
measure theorem on the extended Dirichlet space. A functional positive
on the ball vanishes on tests supported off the closed ball. -/
structure Background : Prop where
  extend : ∀ R : ℝ, 0 < R → ExtensionInput (Metric.ball (0:R2) R)
  lift : ∀ v, FiniteField v → ∃ w, FiniteField w ∧ HalfQuasiContinuous w ∧ w =ᵐ[volume] v
  represent : ∀ (R : ℝ), 0 < R → ∀ L : Field → ℝ,
    (∀ f g, FiniteField f → FiniteField g → ∀ t : ℝ,
        L (fun x => f x + t*g x) = L f + t * L g) →
    (∃ E C : ℝ, 0 < E ∧ ∀ f, FiniteField f → (L f)^2 ≤ C * U_el E f) →
    (∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict (Metric.ball (0:R2) R), 0 ≤ f x) → 0 ≤ L f) →
    ∃ p : Measure R2, IsFiniteMeasure p ∧ (∀ᵐ x ∂p, x ∈ Metric.closedBall (0:R2) R) ∧
      (∀ S, outerHalfCap S = 0 → p S = 0) ∧
      ∀ f, FiniteField f → HalfQuasiContinuous f → Integrable f p ∧ L f = ∫ x, f x ∂p

/-- A comparison form for the two materials. The projection field
concerns only closed affine inequalities in the half-order space. -/
structure Form (U : Field → ℝ) (B : Field → Field → ℝ) : Prop where
  expand : ∀ u v, FiniteField u → FiniteField v → ∀ t : ℝ,
    U (fun x => u x + t * v x) = U u + t * B u v + t^2 * U v
  linear : ∀ u f g, FiniteField u → FiniteField f → FiniteField g → ∀ t : ℝ,
    B u (fun x => f x + t*g x) = B u f + t * B u g
  bound : ∀ u, FiniteField u → ∃ E C : ℝ, 0 < E ∧ ∀ f, FiniteField f → (B u f)^2 ≤ C * U_el E f
  project : ∀ (Ω : Set R2) (v : Field), FiniteField v →
    ∃ u, FiniteField u ∧ HalfQuasiContinuous u ∧ v ≤ᵐ[volume.restrict Ω] u ∧
      ∀ f, FiniteField f → v ≤ᵐ[volume.restrict Ω] f → U u ≤ U f
  green : ∀ p : Field, Measurable p → MemLp p (4/3) volume → (∀ x, 0 ≤ p x) →
    ∃ v, FiniteField v ∧ (∀ᵐ x ∂volume, 0 ≤ v x) ∧
      ∀ u, FiniteField u → B u v = ∫ x, p x * u x

variable {U : Field → ℝ} {B : Field → Field → ℝ}

/-- Positive pressure gives nonnegative displacement on the whole plane,
even when the quadratic form does not admit Markov truncation. -/
theorem green_nonnegative (A : Form U B) {u : Field} (hu : FiniteField u)
    (hp : ∀ v, FiniteField v → (∀ᵐ x ∂volume, 0 ≤ v x) → 0 ≤ B u v) :
    ∀ᵐ x ∂volume, 0 ≤ u x := by
  have aux (n : ℕ) : ∀ᵐ x ∂volume, ‖x‖ < (n:ℝ) → 0 ≤ u x := by
    let S := Metric.ball (0:R2) n ∩ {x | u x < 0}
    let p := S.indicator (fun _ => (1:ℝ))
    have hm : MeasurableSet S := Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt hu.1 measurable_const)
    have hf : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_left)
      measure_ball_lt_top).ne
    have hpm : Measurable p := measurable_const.indicator hm
    have hl : MemLp p (4/3) volume := memLp_indicator_const _ hm.nullMeasurableSet (1:ℝ) (Or.inr hf)
    have hpos (x : R2) : 0 ≤ p x := by simp [p,indicator]; split <;> norm_num
    obtain ⟨v,hv,hvn,hB⟩ := A.green p hpm hl hpos
    have h := hp v hv hvn
    rw [hB u hu] at h
    have : ENNReal.HolderTriple (4/3) 4 1 := by
      apply ENNReal.HolderConjugate.of_toReal
      constructor <;> norm_num
    have hi : Integrable (fun x => p x * u x) volume := hl.integrable_mul hu.2.1
    have hn : 0 ≤ᵐ[volume] (fun x => -(p x * u x)) := by
      filter_upwards with x
      by_cases hx : x ∈ S
      · simpa [p,hx] using hx.2.le
      · simp [p,hx]
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi.neg).mp
      (le_antisymm (by rw [integral_neg]; linarith) (integral_nonneg_of_ae hn))
    filter_upwards [hz] with x hx hxn
    by_contra! hneg
    have hxS : x ∈ S := ⟨by simpa [Metric.mem_ball] using hxn,hneg⟩
    simp [p,hxS] at hx
    linarith
  filter_upwards [ae_all_iff.mpr aux] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact hx n hn

theorem coercive_radius {h : Field} {α : ℝ} (hα : 0 < α) (hh : Continuous h)
    (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α * h x) (d : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∉ Metric.ball (0:R2) R, d ≤ h x := by
  have hs : (Metric.sphere (0:R2) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0:R2) 1).exists_isMinOn hs hh.continuousOn
  have hzp := hpos z (by intro he; simp [he] at hz)
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (d/h z)))
  refine ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx
  have hxn : max 1 R ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx
  have hxp : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hxn)
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ Metric.sphere (0:R2) 1 := by
    simp [y,norm_smul,hxp.ne']
  have hle := (div_le_iff₀ hzp).mp (hR ‖x‖ ((le_max_right _ _).trans hxn))
  calc d ≤ ‖x‖^α * h z := hle
       _ ≤ ‖x‖^α * h y := mul_le_mul_of_nonneg_left (hmin hy) (by positivity)
       _ = h x := by unfold y; rw [← hom _ hxp,smul_inv_smul₀ hxp.ne']

/-- Extend the obstacle on a disk slightly larger than the constraint
disk. This supplies both a feasible competitor and a pressure test that
agrees with the obstacle even on the boundary, up to a polar set. -/
theorem trial (D : Background) {h : Field} {α R : ℝ} (hα : 0 < α)
    (hh : Continuous h) (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ h x)
    (hf : ContinuousOn (fderiv ℝ h) {(0:R2)}ᶜ)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α * h x) (d : ℝ) (hR : 0 < R) :
    ∃ v, FiniteField v ∧ HalfQuasiContinuous v ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0:R2) R), v x = d-h x) ∧
      outerHalfCap {x ∈ Metric.closedBall (0:R2) R | v x ≠ d-h x} = 0 := by
  let W := Metric.ball (0:R2) (R+1)
  have ho : IsOpen W := Metric.isOpen_ball
  have : IsFiniteMeasure (volume.restrict W) := ⟨by
    rw [Measure.restrict_apply_univ,show W = Metric.ball (0:R2) (R+1) from rfl,
      volume_ball_R2 0 (by positivity)]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨hl,hg⟩ := memLp_and_gagliardo_lt_top_of_homogeneous hα ho.measurableSet
    Metric.isBounded_ball hh hd hf hom
  have hg' : gagliardoEnergyENN W (fun x => d - h x) < ⊤ := by
    convert hg using 1
    unfold gagliardoEnergyENN
    congr 1
    ext x
    congr 1
    ext y
    congr 2
    ring
  obtain ⟨f,hf',ht⟩ := D.extend (R+1) (by positivity) _ ((memLp_const d).sub hl) hg'
  obtain ⟨v,hv,hq,hvf⟩ := D.lift f hf'
  have he : v =ᵐ[volume.restrict W] (fun x => d-h x) := by
    filter_upwards [ae_restrict_of_ae hvf,ht] with x hx hx'
    exact hx.trans hx'
  have hs : Metric.closedBall (0:R2) R ⊆ W := Metric.closedBall_subset_ball (by linarith)
  refine ⟨v,hv,hq,ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hs) he,?_⟩
  have hz := polar_mismatch hq ho (continuous_const.sub hh).continuousOn he
  apply le_bot_iff.mp
  refine le_trans (outerHalfCap_mono ?_) hz.le
  exact fun _ hx => ⟨hs hx.1,hx.2⟩

theorem variation (A : Form U B) {u z : Field} (hu : FiniteField u) (hz : FiniteField z)
    (hmin : ∀ t : ℝ, 0 < t → t < 1 → U u ≤ U (fun x => u x + t*z x)) :
    0 ≤ B u z := by
  by_contra! h
  let k := |B u z| + |U z| + 1
  have hk : 0 < k := by unfold k; positivity
  let t := -B u z / k
  have ht : 0 < t := div_pos (neg_pos.mpr h) hk
  have ht' : t < 1 := by
    unfold t
    rw [div_lt_iff₀ hk]
    unfold k
    linarith [neg_le_abs (B u z),abs_nonneg (U z)]
  have he : t*k = -B u z := div_mul_cancel₀ _ hk.ne'
  have hu' : U z < k := by unfold k; linarith [le_abs_self (U z),abs_nonneg (B u z)]
  have hneg : B u z + t*U z < 0 := by linarith [mul_lt_mul_of_pos_left hu' ht]
  have hle := hmin t ht ht'
  rw [A.expand _ _ hu hz] at hle
  linarith [mul_neg_of_pos_of_neg ht hneg]

theorem polar_obstacle {u g : Field} (hq : HalfQuasiContinuous u) (hg : Continuous g)
    (h : g ≤ᵐ[volume] u) : outerHalfCap {x | u x < g x} = 0 := by
  have hf : HalfQuasiContinuous (fun x => min (u x) (g x)) := by
    intro ε hε
    obtain ⟨O,ho,hs,hc⟩ := hq ε hε
    exact ⟨O,ho,hs,hc.inf hg.continuousOn⟩
  have he : (fun x => min (u x) (g x)) =ᵐ[volume.restrict univ] g := by
    rw [Measure.restrict_univ]
    exact h.mono fun _ hx => min_eq_right hx
  have hz := polar_mismatch hf isOpen_univ hg.continuousOn he
  apply le_bot_iff.mp
  refine le_trans (outerHalfCap_mono ?_) hz.le
  intro x hx
  exact ⟨mem_univ x,ne_of_lt ((min_le_left _ _).trans_lt hx)⟩

/-- Solve first on the ball containing the positive obstacle. Positivity
of the inverse then enforces the constraint outside the ball as well.
A variation toward an extension of the obstacle proves coincidence. -/
theorem solve (D : Background) (A : Form U B) {h : Field} {α : ℝ} (hα : 0 < α)
    (hh : Continuous h) (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ h x)
    (hf : ContinuousOn (fderiv ℝ h) {(0:R2)}ᶜ)
    (hpos : ∀ x, x ≠ 0 → 0 < h x)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α * h x) (d : ℝ) :
    ∃ (u : Field) (p : Measure R2), IsFiniteMeasure p ∧ FiniteField u ∧ HalfQuasiContinuous u ∧
      outerHalfCap {x | u x < d - h x} = 0 ∧
      (∃ S, IsCompact S ∧ ∀ᵐ x ∂p, x ∈ S) ∧ (∀ᵐ x ∂p, u x = d - h x) ∧
      ∀ f, FiniteField f → HalfQuasiContinuous f → Integrable f p ∧ B u f = ∫ x, f x ∂p := by
  obtain ⟨R,hR,hout⟩ := coercive_radius hα hh hpos hom d
  let Ω := Metric.ball (0:R2) R
  obtain ⟨v,hv,hvq,hvt,hvp⟩ := trial D hα hh hd hf hom d hR
  obtain ⟨u,hu,huq,hge,hmin⟩ := A.project Ω v hv
  have hnonneg : ∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x) → 0 ≤ B u f := by
    intro f hff hfn
    apply variation A hu hff
    intro t ht _
    apply hmin _ (hu.shift hff t)
    filter_upwards [hge,hfn] with x hx hf'
    exact hx.trans (le_add_of_nonneg_right (mul_nonneg ht.le hf'))
  have hun := green_nonnegative A hu (fun v hv hvn => hnonneg v hv (ae_restrict_of_ae hvn))
  have hob : outerHalfCap {x | u x < d - h x} = 0 := by
    apply polar_obstacle huq (continuous_const.sub hh)
    filter_upwards [hun,(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hge,
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hvt] with x hx h₁ h₂
    by_cases hxΩ : x ∈ Ω
    · exact (h₂ hxΩ).symm.trans_le (h₁ hxΩ)
    · exact (sub_nonpos.mpr (hout x hxΩ)).trans hx
  obtain ⟨p,hp,hS,hpol,hw⟩ := D.represent R hR (B u) (fun f g => A.linear u f g hu)
    (A.bound u hu) hnonneg
  refine ⟨u,p,hp,hu,huq,hob,⟨_,isCompact_closedBall _ _,hS⟩,?_,hw⟩
  have hvp' : ∀ᵐ x ∂p, v x = d - h x := by
    filter_upwards [hS,show ∀ᵐ x ∂p, x ∉ {y ∈ Metric.closedBall (0:R2) R | v y ≠ d-h y}
      from ae_iff.mpr (by simpa using hpol _ hvp)] with x hx hn
    exact of_not_not fun he => hn ⟨hx,he⟩
  have hge' : v ≤ᵐ[p] u := by
    filter_upwards [hvp',show ∀ᵐ x ∂p, ¬u x < d-h x from ae_iff.mpr
      (by simpa only [not_not] using hpol _ hob)] with x hx hn
    exact hx.trans_le (not_lt.mp hn)
  have htest : 0 ≤ B u (fun x => v x + (-1) * u x) := by
    apply variation A hu (hv.shift hu (-1))
    intro t ht ht'
    apply hmin _ (hu.shift (hv.shift hu (-1)) t)
    filter_upwards [hge] with x hx
    linarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hx)]
  obtain ⟨hi,he⟩ := hw u hu huq
  obtain ⟨hi',he'⟩ := hw v hv hvq
  rw [A.linear _ _ _ hu hv hu,he,he'] at htest
  have hn : 0 ≤ᵐ[p] (fun x => u x - v x) := hge'.mono fun _ hx => sub_nonneg.mpr hx
  have hz : (∫ x, u x - v x ∂p) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hn)
    rw [integral_sub hi hi']
    linarith
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hi')).mp hz
  filter_upwards [heq,hvp'] with x hx hvx
  exact (sub_eq_zero.mp hx).trans hvx

end Obstacle
end AdhesionContactLaw.Paper
