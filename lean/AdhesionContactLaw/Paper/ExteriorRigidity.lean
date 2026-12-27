-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.FlatPunch
public import AdhesionContactLaw.Proofs.BoundedCapacity
public import AdhesionContactLaw.Proofs.TraceVariation
@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw

/-- A bounded C² patch, described by a regular defining function, with
the exterior unit normal and finitely many separated components. -/
structure ExteriorGeometry (Ω : Set R2) (n : R2 → R2) : Prop where
  op : IsOpen Ω
  bdd : Bornology.IsBounded Ω
  ne : Ω.Nonempty
  defining : ∃ ρ : R2 → ℝ, ContDiff ℝ 2 ρ ∧ Ω = {x | 0 < ρ x} ∧
    ∀ x ∈ frontier Ω, ρ x = 0 ∧ ‖n x‖ = 1 ∧
      ∃ c > 0, ∀ y, fderiv ℝ ρ x y = -c * inner ℝ (n x) y
  components : ∃ (m : ℕ) (G : Fin m → Set R2), Ω = ⋃ i, G i ∧
    (∀ i, IsOpen (G i) ∧ IsConnected (G i)) ∧
    Pairwise (fun i j => Disjoint (closure (G i)) (closure (G j)))

def HalfHolder (v : R2 → ℝ) : Prop :=
  Continuous v ∧ ∃ C : ℝ, ∀ x y, |v x - v y| ≤ C * Real.sqrt ‖x-y‖

/-- The exterior overdetermined theorem of Soave and Valdinoci,
arXiv:1412.5074, Theorem 1.1. The equation is in weak form with zero
exterior test data on the punch. Only the globally constant normal
derivative case is needed. There is no condition on the release rate. -/
def ExteriorSymmetry : Prop :=
  ∀ (Ω : Set R2) (n : R2 → R2), ExteriorGeometry Ω n →
  ∀ (E : ℝ), 0 < E → ∀ v : R2 → ℝ, FiniteField v → HalfHolder v →
    (∀ x ∈ closure Ω, v x = 1) → Tendsto v (cocompact R2) (𝓝 0) →
    (∀ z, FiniteField z → (∀ᵐ x ∂volume.restrict Ω, z x = 0) → B_el E v z = 0) →
    (∃ α : ℝ, ∀ x ∈ frontier Ω,
      Tendsto (fun t : ℝ => (v (x + t • n x) - v x) / Real.sqrt t) (𝓝[>] 0) (𝓝 α)) →
    ∃ (x₀ : R2) (a : ℝ), 0 < a ∧ Ω = Metric.ball x₀ a

/-- Boundary data of the actual capacitary potential. The half-order
opening and its release rate are linked by the same positive constant at
every boundary point. No equality between distinct edge values is assumed. -/
def PunchBoundaryLaw (Ω : Set R2) (n : R2 → R2) (G : R2 → ℝ) : Prop :=
  ∀ μ : Measure R2, IsProbabilityMeasure μ → μ ≪ volume.restrict Ω →
    planarEnergy μ = planarInf (closure Ω) →
    let v := normalizedPotential μ
    HalfHolder v ∧ ∃ (c : ℝ) (q : R2 → ℝ), 0 < c ∧ ContinuousOn q (frontier Ω) ∧
      ∀ x ∈ frontier Ω, G x = c * (q x) ^ 2 ∧
        Tendsto (fun t : ℝ => (v (x + t • n x) - v x) / Real.sqrt t) (𝓝[>] 0) (𝓝 (q x))

/-- Decay of a normalized potential of a boundedly supported probability. -/
theorem normalized_potential_decay {Ω : Set R2} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {μ : Measure R2} [IsProbabilityMeasure μ] (ha : μ ≪ volume.restrict Ω) :
    Tendsto (normalizedPotential μ) (cocompact R2) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : R2)
  have hv : Tendsto (planarPotential μ) (cocompact R2) (𝓝 0) := by
    have ht : Tendsto (fun x : R2 => ‖x‖ - R) (cocompact R2) atTop :=
      tendsto_atTop.2 fun b => by
        filter_upwards [(tendsto_norm_cocompact_atTop (E := R2)).eventually
          (eventually_ge_atTop (b + R))] with x hx
        exact le_sub_iff_add_le.mpr hx
    apply squeeze_zero_norm' _ ht.inv_tendsto_atTop
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
    have hle : ∀ᵐ y ∂μ, ‖‖x-y‖⁻¹‖ ≤ (‖x‖ - R)⁻¹ := by
      filter_upwards [(ae_restrict_mem ho.measurableSet).filter_mono ha.ae_le] with y hy
      have hRy : ‖y‖ ≤ R := by simpa using hR hy
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ hx (by linarith [norm_sub_norm_le x y])
    have hf : Integrable (fun y : R2 => ‖x-y‖⁻¹) μ :=
      (integrable_const _).mono' (by fun_prop) hle
    exact (norm_integral_le_integral_norm _).trans (by
      simpa using integral_mono_ae hf.norm (integrable_const _) hle)
  unfold normalizedPotential
  simpa [div_eq_mul_inv] using hv.mul_const ((planarEnergy μ).toReal)⁻¹

theorem normalized_potential_le_one {E : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {Ω : Set R2} (hb : Bornology.IsBounded Ω) {v : R2 → ℝ} (hv : FiniteField v)
    (hc : Continuous v) (hk : K_varENN E Ω = ENNReal.ofReal (2 * U_el E v))
    (hw : ∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, f x = 1) →
      B_el E v f = 2 * U_el E v) : ∀ x, v x ≤ 1 := by
  obtain ⟨f, hm, hl, hf1, ht, he⟩ := capacity_attained_nonneg_le_one D hb
  have hf : FiniteField f := by
    refine ⟨hm, hl, lt_top_iff_ne_top.mpr fun hinf => ?_⟩
    have hne : U_elENN E f = ⊤ := by
      unfold U_elENN U_gagENN
      rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    rw [hne, ENNReal.mul_top (by norm_num), hk] at he
    exact ENNReal.ofReal_ne_top he.symm
  have hfe : U_el E f = U_el E v := by
    have hnn : 0 ≤ U_el E v := ENNReal.toReal_nonneg
    rw [hk] at he
    have h := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    change (2 : ENNReal).toReal * U_el E f = _ at h
    norm_num at h
    linarith
  have hzero : U_el E (fun x => v x + (-1) * f x) = 0 := by
    rw [hv.expand hE hf, hw f hf ht, hfe]
    ring
  have heq : ∀ᵐ x ∂volume, v x = f x := by
    have hff := hv.shift hf (-1)
    by_contra hbad
    have hn : volume {x | v x + (-1) * f x ≠ 0} ≠ 0 := by
      intro hz
      apply hbad
      filter_upwards [show ∀ᵐ x ∂volume, v x + (-1) * f x = 0 from ae_iff.mpr hz] with x hx
      linarith
    have hp := U_elENN_pos_of_memLp_ne_zero hE hff.1 hff.2.1 hn
    exact (ENNReal.toReal_pos hp.ne' (Galin.finite_elastic hff E)).ne' hzero
  intro x
  by_contra hgt
  have hopen : IsOpen {x : R2 | 1 < v x} := isOpen_lt continuous_const hc
  have hpos := hopen.measure_pos volume ⟨x, lt_of_not_ge hgt⟩
  apply hpos.ne'
  refine measure_mono_null ?_ (ae_iff.mp heq)
  intro y hy
  change v y ≠ f y
  exact ne_of_gt ((hf1 y).2.trans_lt (show 1 < v y from hy))

namespace Paper

/-- Uniform release on the actual boundary implies a disk. This applies
the exterior theorem directly, without an auxiliary multi-ring velocity
or any shape derivative in the rigidity implication. -/
theorem thm_2b_uniform_release_disk {E w : ℝ} {hE : 0 < E} (hw : 0 < w)
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate) (S : ExteriorSymmetry)
    {Ω : Set R2} {n : R2 → R2} (X : ExteriorGeometry Ω n)
    (P : PatchInput Ω) {G : R2 → ℝ} (L : PunchBoundaryLaw Ω n G)
    (hg : ∀ x ∈ frontier Ω, G x = w) :
    ∃ (x₀ : R2) (a : ℝ), 0 < a ∧ Ω = Metric.ball x₀ a := by
  obtain ⟨μ, hμ, ha, he, hv, ht, _, _, hk, hwk⟩ := equilibrium_reaction hE C P
  let v := normalizedPotential μ
  obtain ⟨hc, c, q, hcp, _, hq⟩ := L μ hμ ha he
  have hv1 : ∀ x, v x ≤ 1 := by
    refine normalized_potential_le_one D X.bdd hv hc.1 hk ?_
    intro f hf hft
    rw [(hwk f hf).2, integral_congr_ae (hft.filter_mono ha.ae_le), integral_const]
    simp [v]
  have ht' : EqOn v (fun _ => 1) (closure Ω) :=
    (Measure.eqOn_of_ae_eq (f := v) (g := fun _ => 1) ht hc.1.continuousOn continuousOn_const
      (by rw [X.op.interior_eq]; exact subset_closure)).closure hc.1 continuous_const
  refine S Ω n X E hE v hv hc (fun x hx => ht' hx)
    (normalized_potential_decay X.op X.bdd ha) ?_ ?_
  · intro z hz hzt
    rw [(hwk z hz).2, integral_congr_ae (hzt.filter_mono ha.ae_le), integral_zero, mul_zero]
  · refine ⟨-Real.sqrt (w / c), fun x hx => ?_⟩
    obtain ⟨hgx, hlim⟩ := hq x hx
    have hn : q x ≤ 0 := by
      apply le_of_tendsto hlim
      filter_upwards with t
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((hv1 _).trans_eq (ht' (frontier_subset_closure hx)).symm)) (Real.sqrt_nonneg _)
    have heq : w / c = q x ^ 2 := by rw [← hg x hx, hgx]; field_simp
    rw [heq, Real.sqrt_sq_eq_abs, abs_of_nonpos hn, neg_neg]
    exact hlim

/-- The strict pinned ceiling with the release rate linked to the
actual edge opening. Continuity of the release rate follows from the
boundary law. No symmetry, flow or zero-area-rate assumption is needed. -/
theorem thm_2b_strict_pinned_exterior {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B]
    {E w F_pull d : ℝ} {hE : 0 < E} (hw : 0 < w) (hF : 0 ≤ F_pull)
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate) (S : ExteriorSymmetry)
    {Ω : Set R2} {n : R2 → R2} (X : ExteriorGeometry Ω n)
    (P : PatchInput Ω) {rate : R2 → ℝ} (L : PunchBoundaryLaw Ω n rate)
    {K : ℝ} (hK : 0 < K) (hK_eq : K_varENN E Ω = ENNReal.ofReal K) (hFd : F_pull = K * (-d))
    (μB : Measure B) [Measure.IsOpenPosMeasure μB]
    (pos normal : B → R2) (G_loc : B → ℝ)
    (hpc : Continuous pos) (hnc : Continuous normal)
    (hpos : Set.range pos = frontier Ω)
    (_hn : normal = n ∘ pos) (htrace : ∀ s, G_loc s = rate (pos s))
    (hG_nn : ∀ s : B, 0 ≤ G_loc s) (hG_le : ∀ s : B, G_loc s ≤ w)
    (hdiv : ∀ x₀ : R2, (1 / 2) * ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = volume.real Ω)
    (hint_geom : ∀ x₀ : R2, Integrable (fun s : B => inner ℝ (pos s - x₀) (normal s)) μB)
    (hint_G : ∀ x₀ : R2, Integrable (fun s : B => G_loc s * inner ℝ (pos s - x₀) (normal s)) μB)
    (hint_pos : ∀ x₀ : R2, Integrable (fun s : B => max (inner ℝ (pos s - x₀) (normal s)) 0) μB)
    (hHadamard : ∀ x₀ : R2,
      HasDerivAt (flatEnergy E Ω x₀ d)
        (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1)
    (x_star : R2) (hstar : ∀ s : B, 0 ≤ inner ℝ (pos s - x_star) (normal s))
    (hdense : Dense {s : B | 0 < inner ℝ (pos s - x_star) (normal s)})
    (hnot_disk : ¬ ∃ (x₀ : R2) (a : ℝ), 0 < a ∧ Ω = Metric.ball x₀ a) :
    F_pull < F_EB w K (volume.real Ω) := by
  have hopen := X.op
  have hbdd := X.bdd
  have hne := X.ne
  have hGc : Continuous G_loc := by
    obtain ⟨μ,hμ,ha,he,_⟩ := equilibrium_reaction hE C P
    obtain ⟨_, c, q, _, hq, hrep⟩ := L μ hμ ha he
    have hm : ∀ s, pos s ∈ frontier Ω := fun s => hpos ▸ Set.mem_range_self s
    have heq : G_loc = fun s => c * (q (pos s)) ^ 2 := by
      funext s
      rw [htrace, (hrep _ (hm s)).1]
    rw [heq]
    exact continuous_const.mul ((hq.comp_continuous hpc hm).pow 2)
  have hA_pos : 0 < volume.real Ω := by
    have hvol_pos : 0 < volume Ω := hopen.measure_pos volume hne
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : R2)
    have hvol_fin : volume Ω < ⊤ :=
      calc volume Ω ≤ volume (Metric.closedBall (0 : R2) R₀) := measure_mono hR₀
        _ ≤ volume (Metric.ball (0 : R2) (max R₀ 0 + 1)) :=
            measure_mono (Metric.closedBall_subset_ball (by linarith [le_max_left R₀ 0]))
        _ < ⊤ := by rw [volume_ball_R2 0 (by linarith [le_max_right R₀ 0])]; exact ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos hvol_pos.ne' hvol_fin.ne
  have h2b := thm_2b_flat_punch_complete hE hw hA_pos hF hK hK_eq hFd μB pos normal G_loc
    hG_nn hdiv hint_geom hint_G hHadamard
  have hstar_res := (h2b.2.2 hG_le hint_pos).2 x_star hstar
  apply lt_of_le_of_ne hstar_res.2.1
  intro heq
  have hGw : ∀ s : B, G_loc s = w := hstar_res.2.2 hGc hpc hnc hdense heq
  apply hnot_disk
  apply thm_2b_uniform_release_disk hw D C S X P L
  intro x hx
  rw [← hpos] at hx
  obtain ⟨s, rfl⟩ := hx
  exact (htrace s).symm.trans (hGw s)

end Paper
end AdhesionContactLaw
