-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.BoundedCapacity
public import AdhesionContactLaw.Proofs.DiskKelvin
public import AdhesionContactLaw.Paper.CrossTalk
public import AdhesionContactLaw.Paper.Sphere
public import AdhesionContactLaw.Paper.FlatPunch

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Theorems 4(c) and 2(d): Multi-Asperity Stiffness Sandwich, Unconditional q.e. Rigidity,
# and Disk-Array Radial-Shift Impossibility of Uniform $G_{\mathrm{loc}}$

Discharges P22 (`rearrange_ge_one_on_disk`), P23 (nonnegative minimizing witness), P24
(finiteness of every bounded island's capacity), unconditional Kelvin exterior decay
$v_D(x) \le a / \|x\| < 1$, quasi-everywhere capacity rigidity + converse, and links
the disk-array radial-shift drop directly to `K_varENN` and `G_loc`:
1. `AlmgrenLiebInput`: pure cited symmetric decreasing rearrangement (`Almgren–Lieb 1989` Thm. 9.2 +
   `Frank–Seiringer 2008` Thm. A.1) restricted to unit-bounded nonnegative $L^4$ functions
   $0 \le v \le 1$.
2. `Paper.thm_4c_complete` & `Paper.thm_4c_qcap_complete`: prove the two-sided stiffness sandwich
   in BOTH `K_varENN` and quasi-everywhere capacity `K_qcapENN` (with strict subadditivity for
   ALL bounded measurable islands — no open-island restriction!), UNCONDITIONAL exact iff
   disk rigidity `K_qcapENN E Ω = 2 E^* a ↔ ∃ x₀, outerHalfCap (Ω \ closedBall x₀ a) = 0 ∧
   volume (ball x₀ a \ Ω) = 0` (both directions, zero conditional `hlt1` premise!), and the
   assembled regular-open strictness corollary `thm_4c_open_strict_of_ne_ball`.
3. `Paper.thm_2d_disk_array_no_uniform_G`: links `thm_2d_disk_array_energy_drop` directly to
   the actual shifted variational stiffness `K_varENN` via `CoulombDualEstimate` (deriving
   multi-disk equilibrium support unconditionally from `2 ≤ N` and the isoperimetric lower bound!)
   and to Hadamard's formula for `G_loc`, proving uniform $G_{\mathrm{loc}} \equiv w$ is impossible
   on $N \ge 2$ disjoint congruent circular disks!
-/

/-- Pure cited symmetric decreasing rearrangement input (`Almgren–Lieb 1989` Thm. 9.2,
`Frank–Seiringer 2008` Thm. A.1) restricted to unit-bounded nonnegative $L^4$ functions
($0 \le v \le 1$, where the real-valued symmetric decreasing rearrangement $v^*$ is always
well-defined and satisfies $0 \le v^* \le 1$). Does NOT assume `rearrange_ge_one_on_disk`
(proved in `BoundedCapacity.lean` as `rearrange_ge_one_on_disk_of_equimeasurable`). -/
structure AlmgrenLiebInput (E : ℝ) where
  symm : (R2 → ℝ) → (R2 → ℝ)
  symm_measurable : ∀ v, Measurable v → MemLp v 4 volume → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    Measurable (symm v)
  symm_memLp : ∀ v, Measurable v → MemLp v 4 volume → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    MemLp (symm v) 4 volume
  equimeasurable : ∀ v, Measurable v → MemLp v 4 volume → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    ∀ t : ℝ, 0 < t → volume {x : R2 | t < symm v x} = volume {x : R2 | t < v x}
  radial_antitone : ∀ v, Measurable v → MemLp v 4 volume → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    ∀ x y : R2, ‖x‖ ≤ ‖y‖ → symm v y ≤ symm v x
  energy_le : ∀ v, Measurable v → MemLp v 4 volume → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    U_elENN E (symm v) ≤ U_elENN E v
  equality_rigidity : ∀ v, Measurable v → MemLp v 4 volume → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    0 < U_elENN E v → U_elENN E v < ⊤ →
    U_elENN E (symm v) = U_elENN E v →
    ∃ x₀ : R2, v =ᵐ[volume] fun x => symm v (x - x₀)

namespace Paper

/-- **Theorem 4(c) — Complete Two-Sided Multi-Asperity Stiffness Sandwich & Unconditional Disk
Rigidity (a.e. capacity `K_varENN`, BOTH directions, zero conditional exterior hypothesis!):** -/
theorem thm_4c_complete {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (R : RieszHalfSpace) (AL : AlmgrenLiebInput E)
    {N : ℕ} (A : Fin N → Set R2) (hm_A : ∀ j, MeasurableSet (A j))
    (hbdd_A : ∀ j, Bornology.IsBounded (A j))
    (hp : 0 < volume (⋃ j, A j)) (hf : volume (⋃ j, A j) < ⊤) :
    let Ω := ⋃ j, A j
    let a := Real.sqrt (volume.real Ω / Real.pi)
    ENNReal.ofReal (2 * E * a) ≤ K_varENN E Ω ∧
    K_varENN E Ω ≤ ∑ j : Fin N, K_varENN E (A j) ∧
    (∀ i j : Fin N, i ≠ j → 0 < K_varENN E (A i) → 0 < K_varENN E (A j) →
      K_varENN E Ω < ∑ k : Fin N, K_varENN E (A k)) ∧
    (K_varENN E Ω = ENNReal.ofReal (2 * E * a) ↔
      ∃ x₀ : R2, volume (Ω \ Metric.closedBall x₀ a) = 0 ∧
        volume (Metric.ball x₀ a \ Ω) = 0) := by
  intro Ω a
  have hbdd_Ω : Bornology.IsBounded Ω := Bornology.isBounded_iUnion.mpr hbdd_A
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos (ENNReal.toReal_pos hp.ne' hf.ne) Real.pi_pos)
  have hdisk_K : K_varENN E (Metric.ball (0 : R2) a) = ENNReal.ofReal (2 * E * a) :=
    (disk_solution R hE ha_pos 1).1
  obtain ⟨v, hvm, hvlp, hv01, hv1, hveq⟩ := capacity_attained_nonneg_le_one D hbdd_Ω
  have hv_ge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x := hv1.mono fun _ hx => hx.ge
  have hvstar_ge_pt : ∀ x ∈ Metric.ball (0 : R2) a, 1 ≤ AL.symm v x :=
    rearrange_ge_one_on_disk_of_equimeasurable hp hf hv_ge
      (AL.equimeasurable v hvm hvlp hv01) (AL.radial_antitone v hvm hvlp hv01)
  have hvstar_ge : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : R2) a), 1 ≤ AL.symm v x :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono hvstar_ge_pt
  have hKdisk_le : K_varENN E (Metric.ball (0 : R2) a) ≤ 2 * U_elENN E (AL.symm v) := by
    unfold K_varENN
    apply mul_le_mul_of_nonneg_left _ bot_le
    exact iInf_le_of_le (AL.symm v)
      (iInf_le_of_le (AL.symm_measurable v hvm hvlp hv01)
        (iInf_le_of_le (AL.symm_memLp v hvm hvlp hv01) (iInf_le _ hvstar_ge)))
  have hdrop : 2 * U_elENN E (AL.symm v) ≤ 2 * U_elENN E v :=
    mul_le_mul_of_nonneg_left (AL.energy_le v hvm hvlp hv01) bot_le
  have hleft : ENNReal.ofReal (2 * E * a) ≤ K_varENN E Ω := by
    rw [← hdisk_K, ← hveq]
    exact hKdisk_le.trans hdrop
  have hright : K_varENN E Ω ≤ ∑ j : Fin N, K_varENN E (A j) := by
    have hbi := K_varENN_biUnion_le E Finset.univ A
    simpa [Ω] using hbi
  have hstrict : ∀ i j : Fin N, i ≠ j → 0 < K_varENN E (A i) → 0 < K_varENN E (A j) →
      K_varENN E Ω < ∑ k : Fin N, K_varENN E (A k) := fun i j hne hi hj =>
    HdotHalf.strict_capacity_union D A i j hne hi hj
      (fun k => K_varENN_ne_top_of_isBounded hE (hbdd_A k))
  refine ⟨hleft, hright, hstrict, ?_⟩
  constructor
  · -- Forward direction: UNCONDITIONAL via Kelvin inversion + disk minimizer uniqueness!
    intro hEq
    have hU_eq : U_elENN E (AL.symm v) = U_elENN E v := by
      have h2eq : 2 * U_elENN E (AL.symm v) = 2 * U_elENN E v := by
        apply le_antisymm hdrop
        rw [hveq, hEq, ← hdisk_K]
        exact hKdisk_le
      exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2eq
    have hUv_pos : 0 < U_elENN E v := by
      have hKpos : 0 < K_varENN E Ω := by rw [hEq]; exact ENNReal.ofReal_pos.mpr (by positivity)
      rw [← hveq] at hKpos
      by_contra hle
      have h0 : U_elENN E v = 0 := le_antisymm (le_of_not_gt hle) bot_le
      rw [h0, mul_zero] at hKpos
      exact lt_irrefl 0 hKpos
    have hUv_lt_top : U_elENN E v < ⊤ := by
      have hKfin : K_varENN E Ω < ⊤ := by rw [hEq]; exact ENNReal.ofReal_lt_top
      rw [← hveq] at hKfin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (by norm_num)] at hKfin
      exact lt_irrefl ⊤ hKfin
    obtain ⟨x₀, hx₀_ae⟩ := AL.equality_rigidity v hvm hvlp hv01 hUv_pos hUv_lt_top hU_eq
    -- Unconditionally identify AL.symm v =ᵐ v_D and deduce AL.symm v < 1 a.e. outside closedBall 0 a!
    obtain ⟨v_D, _, _, _, hkelvin, huniq⟩ := disk_potential_unique_and_kelvin hE ha_pos R
    have hsymm_fin : FiniteField (AL.symm v) := by
      refine ⟨AL.symm_measurable v hvm hvlp hv01, AL.symm_memLp v hvm hvlp hv01, ?_⟩
      have hU_lt : U_elENN E (AL.symm v) < ⊤ := hU_eq ▸ hUv_lt_top
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [U_elENN, U_gagENN, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hU_lt
      exact lt_irrefl ⊤ hU_lt
    have hsymm_eq_vD : AL.symm v =ᵐ[volume] v_D :=
      huniq (AL.symm v) hsymm_fin hvstar_ge (by rw [hU_eq, hveq, hEq])
    have hlt1 : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : R2) a)ᶜ, AL.symm v x < 1 := by
      filter_upwards [ae_restrict_of_ae hsymm_eq_vD, hkelvin] with x hx hk
      rw [hx]; exact hk.2
    have hshift_lt1 : ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ a)ᶜ, AL.symm v (x - x₀) < 1 := by
      rw [ae_iff]
      have hm_set : MeasurableSet {x : R2 | ¬ (AL.symm v (x - x₀) < 1)} :=
        (measurableSet_lt ((AL.symm_measurable v hvm hvlp hv01).comp (measurable_id.sub measurable_const))
          measurable_const).compl
      have hm_set0 : MeasurableSet {x : R2 | ¬ (AL.symm v x < 1)} :=
        (measurableSet_lt (AL.symm_measurable v hvm hvlp hv01) measurable_const).compl
      rw [Measure.restrict_apply hm_set]
      have hpre : {x : R2 | ¬ (AL.symm v (x - x₀) < 1)} ∩ (Metric.closedBall x₀ a)ᶜ =
          (fun x : R2 => x - x₀) ⁻¹' ({x : R2 | ¬ (AL.symm v x < 1)} ∩ (Metric.closedBall (0 : R2) a)ᶜ) := by
        ext x; simp [Metric.mem_closedBall, dist_eq_norm]
      rw [hpre, (measurePreserving_sub_right (volume : Measure R2) x₀).measure_preimage_emb
        (MeasurableEquiv.subRight x₀).measurableEmbedding]
      have h0 := ae_iff.mp hlt1
      rwa [Measure.restrict_apply hm_set0] at h0
    have hdiff_null : volume (Ω \ Metric.closedBall x₀ a) = 0 := by
      have h1 : ∀ᵐ x ∂volume.restrict (Ω \ Metric.closedBall x₀ a), v x = 1 :=
        ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hv1
      have h2 : ∀ᵐ x ∂volume.restrict (Ω \ Metric.closedBall x₀ a), v x = AL.symm v (x - x₀) :=
        ae_restrict_of_ae hx₀_ae
      have h3 : ∀ᵐ x ∂volume.restrict (Ω \ Metric.closedBall x₀ a), AL.symm v (x - x₀) < 1 :=
        ae_restrict_of_ae_restrict_of_subset (fun _ hx => hx.2) hshift_lt1
      have hfalse : ∀ᵐ x ∂volume.restrict (Ω \ Metric.closedBall x₀ a), False := by
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3; linarith
      have h0 : (volume.restrict (Ω \ Metric.closedBall x₀ a)) Set.univ = 0 := by
        rw [ae_iff] at hfalse; simpa using hfalse
      rwa [Measure.restrict_apply_univ] at h0
    have hΩ_sub_ball_null : volume (Ω \ Metric.ball x₀ a) = 0 := by
      have hsub : Ω \ Metric.ball x₀ a ⊆ (Ω \ Metric.closedBall x₀ a) ∪ Metric.sphere x₀ a := by
        intro x ⟨hxΩ, hxnot⟩
        by_cases hcl : x ∈ Metric.closedBall x₀ a
        · right
          rw [Metric.mem_closedBall] at hcl
          rw [Metric.mem_ball] at hxnot
          exact le_antisymm hcl (le_of_not_gt hxnot)
        · exact Or.inl ⟨hxΩ, hcl⟩
      exact measure_mono_null hsub (measure_union_null hdiff_null (Measure.addHaar_sphere volume x₀ a))
    have hvol_ball : volume (Metric.ball x₀ a) = volume Ω := by
      rw [volume_ball_R2 x₀ ha_pos.le, Real.sq_sqrt (by positivity),
        mul_div_cancel₀ _ Real.pi_ne_zero, measureReal_def, ENNReal.ofReal_toReal hf.ne]
    have hball_diff : volume (Metric.ball x₀ a \ Ω) = 0 := by
      have hmeas_Ω : MeasurableSet Ω := MeasurableSet.iUnion hm_A
      have hmeas_b : MeasurableSet (Metric.ball x₀ a) := Metric.isOpen_ball.measurableSet
      have hΩ_eq : volume Ω = volume (Ω ∩ Metric.ball x₀ a) := by
        have h1 : Ω ⊆ (Ω ∩ Metric.ball x₀ a) ∪ (Ω \ Metric.ball x₀ a) := fun x hx => by
          by_cases hb : x ∈ Metric.ball x₀ a
          · exact Or.inl ⟨hx, hb⟩
          · exact Or.inr ⟨hx, hb⟩
        apply le_antisymm
        · calc volume Ω ≤ volume ((Ω ∩ Metric.ball x₀ a) ∪ (Ω \ Metric.ball x₀ a)) := measure_mono h1
            _ ≤ volume (Ω ∩ Metric.ball x₀ a) + volume (Ω \ Metric.ball x₀ a) := measure_union_le _ _
            _ = volume (Ω ∩ Metric.ball x₀ a) := by rw [hΩ_sub_ball_null, add_zero]
        · exact measure_mono Set.inter_subset_left
      have hsplit : volume (Metric.ball x₀ a \ Ω) =
          volume (Metric.ball x₀ a) - volume (Metric.ball x₀ a ∩ Ω) := by
        have hdiff_eq : Metric.ball x₀ a \ Ω = Metric.ball x₀ a \ (Metric.ball x₀ a ∩ Ω) := by ext x; simp
        rw [hdiff_eq,
          measure_sdiff Set.inter_subset_left (hmeas_b.inter hmeas_Ω).nullMeasurableSet
            (ne_top_of_le_ne_top (by rw [hvol_ball]; exact hf.ne) (measure_mono Set.inter_subset_left))]
      rw [hsplit, hvol_ball, Set.inter_comm, ← hΩ_eq, tsub_self]
    exact ⟨x₀, hdiff_null, hball_diff⟩
  · -- Converse direction: |Ω \ closedBall x₀ a| = 0 ⇒ K_varENN E Ω ≤ K_varENN E (ball x₀ a) = 2 E^* a!
    rintro ⟨x₀, hdiff_null, _⟩
    apply le_antisymm _ hleft
    obtain ⟨v_D, hv_D, hvD_tr, hvD_eq, _, _⟩ := disk_potential_unique_and_kelvin hE ha_pos R
    let w : R2 → ℝ := fun x => v_D (x - x₀)
    have hwm : Measurable w := hv_D.1.comp (measurable_id.sub measurable_const)
    have hwlp : MemLp w 4 volume := hv_D.2.1.comp_measurePreserving (measurePreserving_sub_right volume x₀)
    have hΩ_sub_ball_null : volume (Ω \ Metric.ball x₀ a) = 0 := by
      have hsub : Ω \ Metric.ball x₀ a ⊆ (Ω \ Metric.closedBall x₀ a) ∪ Metric.sphere x₀ a := by
        intro x ⟨hxΩ, hxnot⟩
        by_cases hcl : x ∈ Metric.closedBall x₀ a
        · right
          rw [Metric.mem_closedBall] at hcl; rw [Metric.mem_ball] at hxnot
          exact le_antisymm hcl (le_of_not_gt hxnot)
        · exact Or.inl ⟨hxΩ, hcl⟩
      exact measure_mono_null hsub (measure_union_null hdiff_null (Measure.addHaar_sphere volume x₀ a))
    have hw_ge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ w x := by
      rw [ae_iff]
      have hm_bad : MeasurableSet {x : R2 | ¬ (1 ≤ w x)} := (measurableSet_le measurable_const hwm).compl
      rw [Measure.restrict_apply hm_bad]
      have hsub : {x : R2 | ¬ (1 ≤ w x)} ∩ Ω ⊆
          (Ω \ Metric.ball x₀ a) ∪ ({x : R2 | ¬ (1 ≤ w x)} ∩ Metric.ball x₀ a) := by
        intro x ⟨hn, hxΩ⟩
        by_cases hb : x ∈ Metric.ball x₀ a
        · exact Or.inr ⟨hn, hb⟩
        · exact Or.inl ⟨hxΩ, hb⟩
      have hball_null : volume ({x : R2 | ¬ (1 ≤ w x)} ∩ Metric.ball x₀ a) = 0 := by
        have hpre : {x : R2 | ¬ (1 ≤ w x)} ∩ Metric.ball x₀ a =
            (fun x : R2 => x - x₀) ⁻¹' ({y : R2 | ¬ (1 ≤ v_D y)} ∩ Metric.ball (0 : R2) a) := by
          ext x; simp [w, Metric.mem_ball, dist_eq_norm]
        rw [hpre, (measurePreserving_sub_right (volume : Measure R2) x₀).measure_preimage_emb
          (MeasurableEquiv.subRight x₀).measurableEmbedding]
        have h0 := ae_iff.mp (hvD_tr.mono fun _ hx => hx.ge)
        have hm_vD : MeasurableSet {y : R2 | ¬ (1 ≤ v_D y)} := (measurableSet_le measurable_const hv_D.1).compl
        rwa [Measure.restrict_apply hm_vD] at h0
      exact measure_mono_null hsub (measure_union_null hΩ_sub_ball_null hball_null)
    calc K_varENN E Ω ≤ 2 * U_elENN E w :=
          mul_le_mul_of_nonneg_left
            (iInf_le_of_le w (iInf_le_of_le hwm (iInf_le_of_le hwlp (iInf_le _ hw_ge)))) bot_le
      _ = 2 * U_elENN E v_D := by rw [U_elENN_translate_comp]
      _ = ENNReal.ofReal (2 * E * a) := hvD_eq

/-- **Open $C^2$-style set rigidity (Theorem 4(c), end of Step 1):**
If $\Omega \subset \mathbb{R}^2$ is open, satisfies $|\Omega \setminus \overline{D}| = 0$ and
$|D \setminus \Omega| = 0$ for an open ball $D = B(x_0, a)$, and every boundary point
$x \in \partial\Omega \cap D$ admits a nonempty open subset of $D \setminus \overline{\Omega}$
(automatic for every bounded $C^2$ open set via an exterior half-ball), then $\Omega = D$! -/
theorem open_set_eq_ball_of_ae_eq {Ω : Set R2} (ho : IsOpen Ω) {x₀ : R2} {a : ℝ}
    (h1 : volume (Ω \ Metric.closedBall x₀ a) = 0)
    (h2 : volume (Metric.ball x₀ a \ Ω) = 0)
    (hext : ∀ x ∈ frontier Ω ∩ Metric.ball x₀ a,
      ∃ U : Set R2, IsOpen U ∧ U.Nonempty ∧ U ⊆ Metric.ball x₀ a \ closure Ω) :
    Ω = Metric.ball x₀ a := by
  have hsub_cl : Ω ⊆ Metric.closedBall x₀ a := by
    intro x hx
    by_contra hnot
    have hopen_diff : IsOpen (Ω \ Metric.closedBall x₀ a) :=
      ho.sdiff Metric.isClosed_closedBall
    have hpos : 0 < volume (Ω \ Metric.closedBall x₀ a) :=
      hopen_diff.measure_pos volume ⟨x, hx, hnot⟩
    exact hpos.ne' h1
  have hsub_ball : Ω ⊆ Metric.ball x₀ a := by
    have hint : interior (Metric.closedBall x₀ a) ⊆ Metric.ball x₀ a := by
      intro x hx
      rw [mem_interior] at hx
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
      by_contra hnot
      have hge : a ≤ dist x x₀ := by simpa [Metric.mem_ball] using hnot
      by_cases hx0 : x = x₀
      · subst hx0; simp at hge
        have hpos_r : 0 < r := hr
        let y : R2 := x + WithLp.toLp 2 ![r / 2, 0]
        have hyU : y ∈ U := hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          have : y - x = WithLp.toLp 2 ![r / 2, 0] := by simp [y]
          rw [this, EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, zero_pow (by decide : 2 ≠ 0), add_zero, sq_abs,
            Real.sqrt_sq (half_pos hr).le]
          linarith)
        have hyle : dist y x ≤ a := hU_sub hyU
        have hypos : 0 < dist y x := by
          rw [dist_eq_norm, show y - x = WithLp.toLp 2 ![r / 2, 0] by simp [y],
            EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, zero_pow (by decide : 2 ≠ 0), add_zero, sq_abs,
            Real.sqrt_sq (half_pos hr).le]
          exact half_pos hr
        linarith
      · have hne : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx0)
        have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx0)
        let y : R2 := x + ((r / 2) / ‖x - x₀‖) • (x - x₀)
        have hyU : y ∈ U := hball (by
          rw [Metric.mem_ball, dist_eq_norm, show y - x = ((r / 2) / ‖x - x₀‖) • (x - x₀) by
            simp [y], norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hne]
          linarith)
        have hyle : ‖y - x₀‖ ≤ a := by simpa [Metric.mem_closedBall, dist_eq_norm] using hU_sub hyU
        have hy_eq : y - x₀ = (1 + (r / 2) / ‖x - x₀‖) • (x - x₀) := by
          simp only [y, add_smul, one_smul]; abel
        rw [hy_eq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
          div_mul_cancel₀ _ hne] at hyle
        rw [dist_eq_norm] at hge
        linarith
    exact (interior_maximal hsub_cl ho).trans hint
  apply Set.Subset.antisymm hsub_ball
  intro x hx_ball
  by_contra hx_not
  -- Connect x ∈ ball \ Ω to any point of Ω (or directly note frontier Ω ∩ ball ≠ ∅)
  by_cases hfr : x ∈ frontier Ω
  · obtain ⟨U, hU_open, hU_ne, hU_sub⟩ := hext x ⟨hfr, hx_ball⟩
    have hU_in : U ⊆ Metric.ball x₀ a \ Ω :=
      hU_sub.trans (Set.sdiff_subset_sdiff_right subset_closure)
    have hpos : 0 < volume U := hU_open.measure_pos volume hU_ne
    exact hpos.ne' (measure_mono_null hU_in h2)
  · -- x ∉ closure Ω (since x ∉ Ω and x ∉ frontier Ω = closure Ω \ interior Ω)
    have hx_not_cl : x ∉ closure Ω := fun hcl => hfr ⟨hcl, by rwa [ho.interior_eq]⟩
    have hopen : IsOpen (Metric.ball x₀ a \ closure Ω) := Metric.isOpen_ball.sdiff isClosed_closure
    have hpos : 0 < volume (Metric.ball x₀ a \ closure Ω) :=
      hopen.measure_pos volume ⟨x, hx_ball, hx_not_cl⟩
    exact hpos.ne' (measure_mono_null (Set.sdiff_subset_sdiff_right subset_closure) h2)

/-- **Theorem 2(d) — Energy-Balance Contact-Splitting Ceiling for $N \ge 2$ Congruent Disks:**
Combines `thm_2d_cross_talk` with the exact disk stiffness $K(D_{a_1}) = 2 E^* a_0 N^{-1/2}$
to prove $F_{\mathrm{EB}}(\Omega) < N^{1/4} F_{\mathrm{Kendall}}(a_0)$ strictly! -/
theorem thm_2d_congruent_disks_ceiling {E w a₀ : ℝ} {hE : 0 < E} (hw : 0 < w) (ha₀ : 0 < a₀)
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate) (R : RieszHalfSpace)
    {N : ℕ} (hN : 2 ≤ N) (c : Fin N → R2)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => Metric.ball (c i) (a₀ / Real.sqrt N)))
    (P : PatchInput (⋃ i, Metric.ball (c i) (a₀ / Real.sqrt N)))
    (Q : ∀ i, PatchInput (Metric.ball (c i) (a₀ / Real.sqrt N))) :
    let a₁ := a₀ / Real.sqrt N
    let Ω := ⋃ i, Metric.ball (c i) a₁
    let K := (K_varENN E Ω).toReal
    let A := Real.pi * a₀ ^ 2
    K < (N : ℝ) * (2 * E * a₁) ∧
    F_EB w K A < (N : ℝ) ^ ((1 : ℝ) / 4) * F_Kendall E w a₀ := by
  intro a₁ Ω K A
  have hN_pos : (0 : ℝ) < N := by positivity
  have ha₁ : 0 < a₁ := div_pos ha₀ (Real.sqrt_pos.mpr hN_pos)
  obtain ⟨_, _, _, _, _, _, _, hpos_def⟩ :=
    thm_2d_cross_talk D C hN (fun i => Metric.ball (c i) a₁)
      (fun _ => Metric.isOpen_ball.measurableSet) hdisj P Q
  have hKi : ∀ i : Fin N, (K_varENN E (Metric.ball (c i) a₁)).toReal = 2 * E * a₁ := by
    intro i
    have htr : Metric.ball (c i) a₁ = (fun x => x + c i) '' Metric.ball (0 : R2) a₁ := by
      ext x
      simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
      exact ⟨fun h => ⟨x - c i, by simpa using h, by abel⟩,
             fun ⟨y, hy, hyx⟩ => by rw [← hyx, add_sub_cancel_right]; simpa using hy⟩
    rw [htr, K_varENN_translate, (disk_solution R hE ha₁ 1).1, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hKi] at hpos_def
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpos_def
  have hK_lt : K < (N : ℝ) * (2 * E * a₁) := by linarith
  refine ⟨hK_lt, ?_⟩
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  unfold F_EB F_Kendall
  have hrhs : (N : ℝ) ^ ((1 : ℝ) / 4) * √(8 * Real.pi * E * w * a₀ ^ 3) =
      √(4 * w * ((N : ℝ) * (2 * E * a₁)) * A) := by
    have h1 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, Real.sqrt_eq_rpow]
      norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4)), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [h1]
    unfold a₁ A
    have hsq : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hsq2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    field_simp [hsq]
    nlinarith [hsq2]
  rw [hrhs]
  exact Real.sqrt_lt_sqrt (by positivity) (by
    have h4wA : 0 < 4 * w * A := by unfold A; positivity
    nlinarith)

/-- Pushed-forward Coulomb energy of a measure family `μ i` on $N$ disjoint congruent disks
$B(c_i, a_1)$ under the radial center-shift $c_i(t) = (1 + t) c_i$. Note that `ENNReal.ofReal (0⁻¹) = 0`
on the diagonal $x = y$, agreeing with `planarKernel` for every diffuse (atomless) charge distribution. -/
noncomputable def diskArrayCoulombEnergy {N : ℕ} (c : Fin N → R2) (a₁ : ℝ)
    (μ : Fin N → Measure R2) (t : ℝ) : ENNReal :=
  ∑ i : Fin N, ∑ j : Fin N,
    ∫⁻ x in Metric.ball (c i) a₁,
      ∫⁻ y in Metric.ball (c j) a₁,
        ENNReal.ofReal ((‖(x + t • c i) - (y + t • c j)‖)⁻¹) ∂(μ j) ∂(μ i)

/-- **Theorem 2(d) — Radial Center-Shift Strict Coulomb Energy Drop on $N \ge 2$ Disjoint
Congruent Circular Disks (TeX line 403):**
For any $N \ge 2$ disjoint congruent circular disks $B(c_i, a_1)$ ($2 a_1 < \|c_i - c_j\|$ for
$i \ne j$) and any family of Borel measures $\mu_i$ on $B(c_i, a_1)$ with positive finite mass on
at least two distinct disks $i_0 \ne j_0$ and finite initial Coulomb energy $I(0) < \infty$:
1. There is an explicit constant $c_0 > 0$ such that for every $t \in (0, 1]$,
   $I(t) + t c_0 \le I(0)$ and strictly $I(t) < I(0)$.
2. Consequently, for any differentiable stiffness curve $K(t)$ satisfying $K(0) = \pi E^* / I_{\mathbb{R}}(0)$
   and the Thomson variational lower bound $K(t) \ge \pi E^* / I_{\mathbb{R}}(t)$ on $(0, 1]$,
   its derivative at $t = 0$ is **strictly positive** ($K'(0) > 0$, hence $K'(0) \ne 0$, directly
   contradicting uniform $G_{\mathrm{loc}} \equiv w$ where Hadamard's formula gives $K'(0) = 0$!). -/
theorem thm_2d_disk_array_energy_drop {N : ℕ} {a₁ E : ℝ} (ha₁ : 0 < a₁) (hE : 0 < E)
    (c : Fin N → R2) (hsep : ∀ i j : Fin N, i ≠ j → 2 * a₁ < ‖c i - c j‖)
    (μ : Fin N → Measure R2)
    (i₀ j₀ : Fin N) (hne : i₀ ≠ j₀)
    (hmi₀_pos : 0 < μ i₀ (Metric.ball (c i₀) a₁)) (hmi₀_fin : μ i₀ (Metric.ball (c i₀) a₁) ≠ ⊤)
    (hmj₀_pos : 0 < μ j₀ (Metric.ball (c j₀) a₁)) (hmj₀_fin : μ j₀ (Metric.ball (c j₀) a₁) ≠ ⊤)
    (hI0_fin : diskArrayCoulombEnergy c a₁ μ 0 < ⊤) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 →
        diskArrayCoulombEnergy c a₁ μ t + ENNReal.ofReal (t * c₀) ≤
          diskArrayCoulombEnergy c a₁ μ 0 ∧
        diskArrayCoulombEnergy c a₁ μ t < diskArrayCoulombEnergy c a₁ μ 0) ∧
      (∀ (K : ℝ → ℝ) (K' : ℝ),
        0 < (diskArrayCoulombEnergy c a₁ μ 0).toReal →
        K 0 = Real.pi * E / (diskArrayCoulombEnergy c a₁ μ 0).toReal →
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          0 < (diskArrayCoulombEnergy c a₁ μ t).toReal ∧
          Real.pi * E / (diskArrayCoulombEnergy c a₁ μ t).toReal ≤ K t) →
        HasDerivAt K K' 0 →
        0 < K' ∧ ¬ HasDerivAt K 0 0) := by
  -- Explicit uniform positive rate on the (i₀, j₀) inter-disk block!
  set w : R2 := c i₀ - c j₀
  have hsep0 : 2 * a₁ < ‖w‖ := hsep i₀ j₀ hne
  have hw_pos : 0 < ‖w‖ := lt_trans (by positivity) hsep0
  set δ : ℝ := ‖w‖ - 2 * a₁
  have hδ : 0 < δ := sub_pos.mpr hsep0
  set M : ℝ := ‖w‖ + 2 * a₁
  have hM : 0 < M := by positivity
  set α : ℝ := 2 * ‖w‖ * δ / (M * (M + ‖w‖) * (2 * M + ‖w‖))
  have hα : 0 < α := by positivity
  -- Pointwise lower bound on the (i₀, j₀) block for all t ∈ (0, 1]
  have hpair_drop : ∀ x ∈ Metric.ball (c i₀) a₁, ∀ y ∈ Metric.ball (c j₀) a₁,
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        (‖(x + t • c i₀) - (y + t • c j₀)‖)⁻¹ + t * α ≤ (‖x - y‖)⁻¹ := by
    intro x hx y hy t ht ht1
    have hx' : ‖x - c i₀‖ < a₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hy' : ‖y - c j₀‖ < a₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hsplit : x - y = w + ((x - c i₀) - (y - c j₀)) := by unfold w; abel
    have herr : ‖(x - c i₀) - (y - c j₀)‖ < 2 * a₁ := by
      calc ‖(x - c i₀) - (y - c j₀)‖ ≤ ‖x - c i₀‖ + ‖y - c j₀‖ := norm_sub_le _ _
        _ < a₁ + a₁ := add_lt_add hx' hy'
        _ = 2 * a₁ := by ring
    have hinner_ge : ‖w‖ * δ ≤ inner ℝ w (x - y) := by
      rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
      have hcs : |inner ℝ w ((x - c i₀) - (y - c j₀))| ≤
          ‖w‖ * ‖(x - c i₀) - (y - c j₀)‖ := abs_real_inner_le_norm _ _
      have h1 : ‖w‖ * ‖(x - c i₀) - (y - c j₀)‖ ≤ ‖w‖ * (2 * a₁) :=
        mul_le_mul_of_nonneg_left herr.le (norm_nonneg w)
      have h2 := (abs_le.mp hcs).1
      unfold δ
      nlinarith
    have hv_le : ‖x - y‖ ≤ M := by
      rw [hsplit]
      calc ‖w + ((x - c i₀) - (y - c j₀))‖ ≤ ‖w‖ + ‖(x - c i₀) - (y - c j₀)‖ := norm_add_le _ _
        _ ≤ ‖w‖ + 2 * a₁ := by linarith
    have hv_pos : 0 < ‖x - y‖ := (disk_array_radial_shift_interdisk_pos ha₁ hsep0 hx hy).2.1
    set v_t : R2 := (x + t • c i₀) - (y + t • c j₀)
    have hvt_eq : v_t = (x - y) + t • w := by unfold v_t w; rw [smul_sub]; abel
    have hvt_pos : 0 < ‖v_t‖ :=
      lt_trans hv_pos ((disk_array_radial_shift_interdisk_pos ha₁ hsep0 hx hy).2.2.1 t ht)
    have hvt_le : ‖v_t‖ ≤ M + ‖w‖ := by
      rw [hvt_eq]
      calc ‖(x - y) + t • w‖ ≤ ‖x - y‖ + ‖t • w‖ := norm_add_le _ _
        _ = ‖x - y‖ + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
        _ ≤ M + 1 * ‖w‖ := by nlinarith [norm_nonneg w]
        _ = M + ‖w‖ := by ring
    have hsq_diff : ‖v_t‖ ^ 2 - ‖x - y‖ ^ 2 = 2 * t * inner ℝ w (x - y) + t ^ 2 * ‖w‖ ^ 2 := by
      rw [hvt_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm w (x - y)]
      ring
    have hinv_diff : (‖x - y‖)⁻¹ - (‖v_t‖)⁻¹ =
        (‖v_t‖ ^ 2 - ‖x - y‖ ^ 2) / (‖x - y‖ * ‖v_t‖ * (‖x - y‖ + ‖v_t‖)) := by
      have hsum : ‖x - y‖ + ‖v_t‖ ≠ 0 := by positivity
      field_simp [hv_pos.ne', hvt_pos.ne', hsum]
      ring
    have hnum_ge : 2 * t * (‖w‖ * δ) ≤ ‖v_t‖ ^ 2 - ‖x - y‖ ^ 2 := by
      rw [hsq_diff]
      nlinarith [sq_nonneg (t * ‖w‖)]
    have hden_le : ‖x - y‖ * ‖v_t‖ * (‖x - y‖ + ‖v_t‖) ≤ M * (M + ‖w‖) * (2 * M + ‖w‖) := by
      have h1 : ‖x - y‖ * ‖v_t‖ ≤ M * (M + ‖w‖) :=
        mul_le_mul hv_le hvt_le hvt_pos.le hM.le
      have h2 : ‖x - y‖ + ‖v_t‖ ≤ 2 * M + ‖w‖ := by linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hfrac_ge : t * α ≤ (‖v_t‖ ^ 2 - ‖x - y‖ ^ 2) / (‖x - y‖ * ‖v_t‖ * (‖x - y‖ + ‖v_t‖)) := by
      unfold α
      rw [show t * (2 * ‖w‖ * δ / (M * (M + ‖w‖) * (2 * M + ‖w‖))) =
          (2 * t * (‖w‖ * δ)) / (M * (M + ‖w‖) * (2 * M + ‖w‖)) by ring]
      have hnum_nn : 0 ≤ ‖v_t‖ ^ 2 - ‖x - y‖ ^ 2 := by
        have hpos_lhs : 0 ≤ 2 * t * (‖w‖ * δ) := by positivity
        linarith
      exact div_le_div₀ hnum_nn hnum_ge (by positivity) hden_le
    linarith
  -- Pointwise monotonicity on ALL blocks (i, j) for t > 0
  have hall_le : ∀ (i j : Fin N), ∀ x ∈ Metric.ball (c i) a₁, ∀ y ∈ Metric.ball (c j) a₁,
      ∀ t : ℝ, 0 < t →
        ENNReal.ofReal ((‖(x + t • c i) - (y + t • c j)‖)⁻¹) ≤
          ENNReal.ofReal ((‖(x + (0 : ℝ) • c i) - (y + (0 : ℝ) • c j)‖)⁻¹) := by
    intro i j x hx y hy t ht
    simp only [zero_smul, add_zero]
    by_cases hij : i = j
    · subst hij
      rw [show (x + t • c i) - (y + t • c i) = x - y by abel]
    · have h := disk_array_radial_shift_interdisk_pos ha₁ (hsep i j hij) hx hy
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ h.2.1 (h.2.2.1 t ht).le)
  -- Set c₀ = α * μ_{i₀}(D_{i₀}).toReal * μ_{j₀}(D_{j₀}).toReal > 0
  set m₁ : ℝ := (μ i₀ (Metric.ball (c i₀) a₁)).toReal
  set m₂ : ℝ := (μ j₀ (Metric.ball (c j₀) a₁)).toReal
  have hm₁ : 0 < m₁ := ENNReal.toReal_pos hmi₀_pos.ne' hmi₀_fin
  have hm₂ : 0 < m₂ := ENNReal.toReal_pos hmj₀_pos.ne' hmj₀_fin
  set c₀ : ℝ := α * m₁ * m₂
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hdrop_all : ∀ t : ℝ, 0 < t → t ≤ 1 →
      diskArrayCoulombEnergy c a₁ μ t + ENNReal.ofReal (t * c₀) ≤
        diskArrayCoulombEnergy c a₁ μ 0 ∧
      diskArrayCoulombEnergy c a₁ μ t < diskArrayCoulombEnergy c a₁ μ 0 := by
    intro t ht ht1
    let term : ℝ → Fin N → Fin N → ENNReal := fun s i j =>
      ∫⁻ x in Metric.ball (c i) a₁, ∫⁻ y in Metric.ball (c j) a₁,
        ENNReal.ofReal ((‖(x + s • c i) - (y + s • c j)‖)⁻¹) ∂(μ j) ∂(μ i)
    have hterm_le : ∀ i j : Fin N, term t i j ≤ term 0 i j := fun i j => by
      refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (Eventually.of_forall fun x hx => ?_)
      refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (Eventually.of_forall fun y hy => ?_)
      exact hall_le i j x hx y hy t ht
    have hblock_drop : term t i₀ j₀ + ENNReal.ofReal (t * c₀) ≤ term 0 i₀ j₀ := by
      have hconst_outer :
          (∫⁻ _x in Metric.ball (c i₀) a₁,
            (ENNReal.ofReal (t * α) * μ j₀ (Metric.ball (c j₀) a₁)) ∂(μ i₀)) =
          ENNReal.ofReal (t * c₀) := by
        rw [setLIntegral_const, ← ENNReal.ofReal_toReal hmj₀_fin, ← ENNReal.ofReal_toReal hmi₀_fin,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold c₀ m₁ m₂
        ring
      rw [← hconst_outer]
      dsimp only [term]
      rw [← lintegral_add_right _ measurable_const]
      refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (Eventually.of_forall fun x hx => ?_)
      rw [← setLIntegral_const (μ := μ j₀) (s := Metric.ball (c j₀) a₁),
        ← lintegral_add_right _ measurable_const]
      refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (Eventually.of_forall fun y hy => ?_)
      simp only [zero_smul, add_zero]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpair_drop x hx y hy t ht ht1)
    have hsum_drop : diskArrayCoulombEnergy c a₁ μ t + ENNReal.ofReal (t * c₀) ≤
        diskArrayCoulombEnergy c a₁ μ 0 := by
      have hsplit : ∀ s : ℝ,
          diskArrayCoulombEnergy c a₁ μ s =
            (term s i₀ j₀ + ∑ j ∈ Finset.univ.erase j₀, term s i₀ j) +
            ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin N, term s i j := by
        intro s
        change ∑ i : Fin N, ∑ j : Fin N, term s i j = _
        rw [← Finset.add_sum_erase Finset.univ (fun i => ∑ j : Fin N, term s i j) (Finset.mem_univ i₀),
          ← Finset.add_sum_erase Finset.univ (fun j => term s i₀ j) (Finset.mem_univ j₀)]
      rw [hsplit t, hsplit 0]
      have hrest_j : ∑ j ∈ Finset.univ.erase j₀, term t i₀ j ≤
          ∑ j ∈ Finset.univ.erase j₀, term 0 i₀ j :=
        Finset.sum_le_sum fun j _ => hterm_le i₀ j
      have hrest_i : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin N, term t i j ≤
          ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin N, term 0 i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
      calc (term t i₀ j₀ + ∑ j ∈ Finset.univ.erase j₀, term t i₀ j) +
            (∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin N, term t i j) + ENNReal.ofReal (t * c₀)
          = (term t i₀ j₀ + ENNReal.ofReal (t * c₀)) +
            (∑ j ∈ Finset.univ.erase j₀, term t i₀ j) +
            (∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin N, term t i j) := by ac_rfl
        _ ≤ term 0 i₀ j₀ + (∑ j ∈ Finset.univ.erase j₀, term 0 i₀ j) +
            (∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin N, term 0 i j) :=
          add_le_add (add_le_add hblock_drop hrest_j) hrest_i
    have hstrict : diskArrayCoulombEnergy c a₁ μ t < diskArrayCoulombEnergy c a₁ μ 0 := by
      have hpos_tc : 0 < ENNReal.ofReal (t * c₀) := ENNReal.ofReal_pos.mpr (mul_pos ht hc₀)
      have ht_ne : diskArrayCoulombEnergy c a₁ μ t ≠ ⊤ :=
        ne_top_of_le_ne_top hI0_fin.ne (le_trans le_self_add hsum_drop)
      exact lt_of_lt_of_le (ENNReal.lt_add_right ht_ne hpos_tc.ne') hsum_drop
    exact ⟨hsum_drop, hstrict⟩
  refine ⟨c₀, hc₀, hdrop_all, ?_⟩
  intro K K' hI0_pos hK0 hKt hderiv
  set I0 : ℝ := (diskArrayCoulombEnergy c a₁ μ 0).toReal
  have hslope_ge : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Real.pi * E * c₀ / I0 ^ 2 ≤ (K t - K 0) / t := by
    intro t ⟨ht, ht1⟩
    obtain ⟨hsum_drop, _⟩ := hdrop_all t ht ht1.le
    obtain ⟨hIt_pos, hKt_ge⟩ := hKt t ht ht1.le
    set It : ℝ := (diskArrayCoulombEnergy c a₁ μ t).toReal
    have ht_ne : diskArrayCoulombEnergy c a₁ μ t ≠ ⊤ :=
      ne_top_of_le_ne_top hI0_fin.ne (le_trans le_self_add hsum_drop)
    have hIt_add : It + t * c₀ ≤ I0 := by
      have h1 := ENNReal.toReal_mono hI0_fin.ne hsum_drop
      rw [ENNReal.toReal_add ht_ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_pos ht hc₀).le] at h1
      exact h1
    have hIt_le_I0 : It ≤ I0 := by linarith [mul_pos ht hc₀]
    have hdiff_ge : Real.pi * E * (t * c₀) / (It * I0) ≤ K t - K 0 := by
      have h1 : Real.pi * E / It - Real.pi * E / I0 ≤ K t - K 0 := by linarith
      have h2 : Real.pi * E / It - Real.pi * E / I0 = Real.pi * E * (I0 - It) / (It * I0) := by
        field_simp [hIt_pos.ne', hI0_pos.ne']
      have h3 : Real.pi * E * (t * c₀) / (It * I0) ≤ Real.pi * E * (I0 - It) / (It * I0) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hdiv_t : Real.pi * E * c₀ / (It * I0) ≤ (K t - K 0) / t := by
      have h1 := div_le_div_of_nonneg_right hdiff_ge ht.le
      have h2 : Real.pi * E * (t * c₀) / (It * I0) / t = Real.pi * E * c₀ / (It * I0) := by
        field_simp [ht.ne', hIt_pos.ne', hI0_pos.ne']
      linarith
    have hden_le : It * I0 ≤ I0 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hIt_le_I0 hI0_pos.le
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le) hdiv_t
  have htend : Tendsto (fun t : ℝ => (K t - K 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 K') := by
    have h1 := hderiv.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using h1
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hge : Real.pi * E * c₀ / I0 ^ 2 ≤ K' :=
    ge_of_tendsto htend (Filter.mem_of_superset hmem hslope_ge)
  have hK'_pos : 0 < K' := lt_of_lt_of_le (by positivity) hge
  exact ⟨hK'_pos, fun h0 => hK'_pos.ne' (hderiv.unique h0)⟩

/-- **Theorem 4(c) — Full Quasi-Everywhere Multi-Asperity Stiffness Sandwich & Exact IFF Rigidity:**
In the paper's quasi-everywhere capacity `K_qcapENN E Ω`:
1. Left-hand isoperimetric bound: $2 E^* \sqrt{|\Omega|/\pi} \le K_{\mathrm{qcap}}(\Omega)$;
2. Right-hand subadditivity: $K_{\mathrm{qcap}}(\Omega) \le \sum_j K_{\mathrm{qcap}}(A_j)$,
   **strict for arbitrary bounded measurable islands** whenever at least two have positive capacity
   (NO open-island restriction!);
3. **Exact IFF left-hand rigidity (both directions, ZERO conditional exterior hypothesis!):**
   $$K_{\mathrm{qcap}}(\Omega) = 2 E^* \sqrt{|\Omega|/\pi} \iff
     \exists x_0 \in \mathbb{R}^2,\; \mathrm{outerHalfCap}(\Omega \setminus \overline{B(x_0, a)}) = 0
     \;\wedge\; |B(x_0, a) \setminus \Omega| = 0.$$ -/
theorem thm_4c_qcap_complete {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (R : RieszHalfSpace) (AL : AlmgrenLiebInput E)
    (Q : QuasiRepresentativeInput)
    {N : ℕ} (A : Fin N → Set R2) (hm_A : ∀ j, MeasurableSet (A j))
    (hbdd_A : ∀ j, Bornology.IsBounded (A j))
    (hp : 0 < volume (⋃ j, A j)) (hf : volume (⋃ j, A j) < ⊤) :
    let Ω := ⋃ j, A j
    let a := Real.sqrt (volume.real Ω / Real.pi)
    ENNReal.ofReal (2 * E * a) ≤ K_qcapENN E Ω ∧
    K_qcapENN E Ω ≤ ∑ j : Fin N, K_qcapENN E (A j) ∧
    (∀ i j : Fin N, i ≠ j →
      0 < K_qcapENN E (A i) → 0 < K_qcapENN E (A j) →
      K_qcapENN E Ω < ∑ k : Fin N, K_qcapENN E (A k)) ∧
    (K_qcapENN E Ω = ENNReal.ofReal (2 * E * a) ↔
      ∃ x₀ : R2, outerHalfCap (Ω \ Metric.closedBall x₀ a) = 0 ∧
        volume (Metric.ball x₀ a \ Ω) = 0) := by
  intro Ω a
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos (ENNReal.toReal_pos hp.ne' hf.ne) Real.pi_pos)
  obtain ⟨hleft_var, _, _, hiff_var⟩ := thm_4c_complete D R AL A hm_A hbdd_A hp hf
  have hleft : ENNReal.ofReal (2 * E * a) ≤ K_qcapENN E Ω :=
    hleft_var.trans (K_varENN_le_K_qcapENN E Ω)
  have hright : K_qcapENN E Ω ≤ ∑ j : Fin N, K_qcapENN E (A j) := by
    have hbi := K_qcapENN_biUnion_le E Finset.univ A
    simpa [Ω] using hbi
  have hstrict : ∀ i j : Fin N, i ≠ j →
      0 < K_qcapENN E (A i) → 0 < K_qcapENN E (A j) →
      K_qcapENN E Ω < ∑ k : Fin N, K_qcapENN E (A k) := fun i j hne hi hj =>
    strict_qcap_union D Q A hbdd_A i j hne hi hj
  refine ⟨hleft, hright, hstrict, ?_⟩
  constructor
  · -- Forward: K_qcapENN E Ω = 2 E a ⇒ outerHalfCap (Ω \ closedBall x₀ a) = 0 ∧ volume (ball x₀ a \ Ω) = 0!
    intro hq_eq
    have hvar_eq : K_varENN E Ω = ENNReal.ofReal (2 * E * a) :=
      le_antisymm ((K_varENN_le_K_qcapENN E Ω).trans hq_eq.le) hleft_var
    obtain ⟨x₀, hdiff_null, hball_null⟩ := hiff_var.mp hvar_eq
    refine ⟨x₀, ?_, hball_null⟩
    -- Decompose Ω \ closedBall x₀ a = ⋃ k : ℕ, {x ∈ Ω | a + 1/(k+1) ≤ ‖x - x₀‖}
    have hdecomp : Ω \ Metric.closedBall x₀ a =
        ⋃ k : ℕ, {x : R2 | x ∈ Ω ∧ a + 1 / ((k : ℝ) + 1) ≤ ‖x - x₀‖} := by
      ext x
      simp only [Set.mem_diff, Metric.mem_closedBall, dist_eq_norm, not_le, Set.mem_iUnion,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨hxΩ, hgt⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        exact ⟨k, hxΩ, by linarith⟩
      · rintro ⟨k, hxΩ, hge⟩
        exact ⟨hxΩ, lt_of_lt_of_le (lt_add_of_pos_right a (by positivity)) hge⟩
    rw [hdecomp]
    refine outerHalfCap_iUnion_eq_zero D fun k => ?_
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by unfold δ; positivity
    set A_k : Set R2 := {x : R2 | x ∈ Ω ∧ a + δ ≤ ‖x - x₀‖}
    -- Show outerHalfCap A_k = 0 by showing outerHalfCap A_k < ε for every ε > 0!
    apply le_bot_iff.mp
    by_contra hnot
    have hAk_pos : 0 < outerHalfCap A_k := lt_of_not_ge hnot
    obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < outerHalfCap A_k := by
      by_cases htop : outerHalfCap A_k = ⊤
      · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
      · set tr := (outerHalfCap A_k).toReal
        have htr : 0 < tr := ENNReal.toReal_pos hAk_pos.ne' htop
        refine ⟨tr / 2, half_pos htr, ?_⟩
        rw [show outerHalfCap A_k = ENNReal.ofReal tr from (ENNReal.ofReal_toReal htop).symm]
        exact (ENNReal.ofReal_lt_ofReal_iff htr).mpr (half_lt_self htr)
    -- Kelvin upper bound on U₁ = {x | a + δ/2 < ‖x - x₀‖}: v_D(x - x₀) ≤ a / (a + δ/2) < 1!
    obtain ⟨v_D, hv_D, hvD_tr, hvD_eq, hkelvin, _⟩ := disk_potential_unique_and_kelvin hE ha_pos R
    let v_Ds : R2 → ℝ := fun x => v_D (x - x₀)
    have hvDs_fin : FiniteField v_Ds := by
      refine ⟨hv_D.1.comp (measurable_id.sub measurable_const),
        hv_D.2.1.comp_measurePreserving (measurePreserving_sub_right volume x₀), ?_⟩
      have hU := U_elENN_translate_comp 1 x₀ v_D
      have heq : gagliardoEnergyENN univ v_Ds = gagliardoEnergyENN univ v_D := by
        have hpos1 : (ENNReal.ofReal (1 / (16 * Real.pi))) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        have htop1 : (ENNReal.ofReal (1 / (16 * Real.pi))) ≠ ⊤ := ENNReal.ofReal_ne_top
        exact (ENNReal.mul_right_inj hpos1 htop1).mp hU
      rw [heq]; exact hv_D.2.2
    obtain ⟨V_D, hVD⟩ := HdotHalf.exists_HdotHalf_of_func hvDs_fin.1 hvDs_fin.2.1 hvDs_fin.2.2
    have hVD_norm : (E / 4) * ‖V_D‖ ^ 2 = E * a := by
      have h1 := HdotHalf.U_el_eq_of_ae_toLp4 hE.le hVD.symm
      have h2 : U_el E v_Ds = E * a := by
        change (U_elENN E v_Ds).toReal = E * a
        rw [U_elENN_translate_comp]
        have := congrArg ENNReal.toReal hvD_eq
        rw [ENNReal.toReal_mul, show (2 : ENNReal).toReal = 2 by norm_num,
          ENNReal.toReal_ofReal (by positivity)] at this
        linarith
      linarith
    set θ : ℝ := a / (a + δ / 2)
    have hθ_lt1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    set c : ℝ := (1 + θ) / 2
    set γ : ℝ := (1 - θ) / 2
    have hγ_pos : 0 < γ := by unfold γ; linarith
    have hc_lt1 : c < 1 := by unfold c; linarith
    -- Choose τ > 0 small enough that 16 * (C_DL + 1) * (16π / (E * γ²)) * τ < r / 2
    set τ : ℝ := r * E * γ ^ 2 / (2048 * Real.pi * (D.C_DL + 1))
    have hτ_pos : 0 < τ := by unfold τ; have := D.C_DL_pos; positivity
    have hlt_q : (⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : QuasiGeOne Ω v), 2 * U_elENN E v) <
        ENNReal.ofReal (2 * E * a + τ) := by
      have h1 : K_qcapENN E Ω < ENNReal.ofReal (2 * E * a + τ) := by
        rw [hq_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      simpa only [K_qcapENN, ENNReal.mul_iInf_of_ne (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤)] using h1
    simp only [iInf_lt_iff] at hlt_q
    obtain ⟨v, hv_fin, hqv, hv_energy⟩ := hlt_q
    obtain ⟨V, hV⟩ := HdotHalf.exists_HdotHalf_of_func hv_fin.1 hv_fin.2.1 hv_fin.2.2
    -- Parallelogram law: ‖V - V_D‖² < (4 / E) * τ!
    have hV_norm : (E / 4) * ‖V‖ ^ 2 ≤ E * a + τ / 2 := by
      have h1 := HdotHalf.U_el_eq_of_ae_toLp4 hE.le hV.symm
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv_energy.le
      rw [ENNReal.toReal_mul, show (2 : ENNReal).toReal = 2 by norm_num,
        ENNReal.toReal_ofReal (by positivity)] at h2
      change 2 * U_el E v ≤ 2 * E * a + τ at h2
      linarith
    have hM_norm : E * a ≤ (E / 4) * ‖((1 / 2 : ℝ)) • (V + V_D)‖ ^ 2 := by
      let M := ((1 / 2 : ℝ)) • (V + V_D)
      have hv_ge_Ω : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x := by
        obtain ⟨f, hfv, _, S, hS0, hfge⟩ := hqv
        have hS_null := volume_eq_zero_of_outerHalfCap_eq_zero hS0
        have hm_v : MeasurableSet {x : R2 | ¬ (1 ≤ v x)} := (measurableSet_le measurable_const hv_fin.1).compl
        rw [ae_iff, Measure.restrict_apply hm_v]
        have hsub : {x : R2 | ¬ (1 ≤ v x)} ∩ Ω ⊆ {x : R2 | f x ≠ v x} ∪ S := by
          intro x ⟨hn, hxΩ⟩
          by_cases he : f x = v x
          · right; by_contra hnot; exact hn (he ▸ hfge x ⟨hxΩ, hnot⟩)
          · exact Or.inl he
        exact measure_mono_null hsub (measure_union_null (ae_iff.mp hfv) hS_null)
      have hvDs_ge_Ω : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v_Ds x := by
        have hΩ_ball : volume (Ω \ Metric.ball x₀ a) = 0 := by
          have hsub : Ω \ Metric.ball x₀ a ⊆ (Ω \ Metric.closedBall x₀ a) ∪ Metric.sphere x₀ a := by
            intro x ⟨hxΩ, hxnot⟩
            by_cases hcl : x ∈ Metric.closedBall x₀ a
            · right; rw [Metric.mem_closedBall] at hcl; rw [Metric.mem_ball] at hxnot
              exact le_antisymm hcl (le_of_not_gt hxnot)
            · exact Or.inl ⟨hxΩ, hcl⟩
          exact measure_mono_null hsub (measure_union_null hdiff_null (Measure.addHaar_sphere volume x₀ a))
        have hm_vDs : MeasurableSet {x : R2 | ¬ (1 ≤ v_Ds x)} := (measurableSet_le measurable_const hvDs_fin.1).compl
        rw [ae_iff, Measure.restrict_apply hm_vDs]
        have hsub : {x : R2 | ¬ (1 ≤ v_Ds x)} ∩ Ω ⊆
            (Ω \ Metric.ball x₀ a) ∪ ({x : R2 | ¬ (1 ≤ v_Ds x)} ∩ Metric.ball x₀ a) := by
          intro x ⟨hn, hxΩ⟩
          by_cases hb : x ∈ Metric.ball x₀ a
          · exact Or.inr ⟨hn, hb⟩
          · exact Or.inl ⟨hxΩ, hb⟩
        have hb0 : volume ({x : R2 | ¬ (1 ≤ v_Ds x)} ∩ Metric.ball x₀ a) = 0 := by
          have hpre : {x : R2 | ¬ (1 ≤ v_Ds x)} ∩ Metric.ball x₀ a =
              (fun x : R2 => x - x₀) ⁻¹' ({y : R2 | ¬ (1 ≤ v_D y)} ∩ Metric.ball (0 : R2) a) := by
            ext x; simp [v_Ds, Metric.mem_ball, dist_eq_norm]
          rw [hpre, (measurePreserving_sub_right (volume : Measure R2) x₀).measure_preimage_emb
            (MeasurableEquiv.subRight x₀).measurableEmbedding]
          have h0 := ae_iff.mp (hvD_tr.mono fun _ hx => hx.ge)
          have hm_vD : MeasurableSet {y : R2 | ¬ (1 ≤ v_D y)} := (measurableSet_le measurable_const hv_D.1).compl
          rwa [Measure.restrict_apply hm_vD] at h0
        exact measure_mono_null hsub (measure_union_null hΩ_ball hb0)
      have hM_ge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ HdotHalf.reprFunc M x := by
        have hM_ae : HdotHalf.reprFunc M =ᵐ[volume] fun x => (1 / 2 : ℝ) * (v x + v_Ds x) := by
          have h1 := HdotHalf.reprFunc_ae_eq M
          have h2 : HdotHalf.toLp4 M = (1 / 2 : ℝ) • (HdotHalf.toLp4 V + HdotHalf.toLp4 V_D) := by
            simp only [M, HdotHalf.toLp4_smul, HdotHalf.toLp4_add]
          rw [h2] at h1
          filter_upwards [h1, Lp.coeFn_smul (1 / 2 : ℝ) (HdotHalf.toLp4 V + HdotHalf.toLp4 V_D),
            Lp.coeFn_add (HdotHalf.toLp4 V) (HdotHalf.toLp4 V_D), hV, hVD] with x hx1 hx2 hx3 hvx hdx
          rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, Pi.add_apply, hvx, hdx]
        filter_upwards [ae_restrict_of_ae hM_ae, hv_ge_Ω, hvDs_ge_Ω] with x hx h1 h2
        rw [hx]; linarith
      have hK_le : K_varENN E Ω ≤ 2 * U_elENN E (HdotHalf.reprFunc M) :=
        mul_le_mul_of_nonneg_left
          (iInf_le_of_le (HdotHalf.reprFunc M) (iInf_le_of_le (HdotHalf.reprFunc_measurable M)
            (iInf_le_of_le (HdotHalf.reprFunc_memLp M) (iInf_le _ hM_ge)))) bot_le
      rw [hvar_eq] at hK_le
      have hM_fin : U_elENN E (HdotHalf.reprFunc M) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable M)
            (HdotHalf.reprFunc_ae_eq M)).ne
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hM_fin) hK_le
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
        show (2 : ENNReal).toReal = 2 by norm_num] at hreal
      have hMu := HdotHalf.U_el_eq_of_ae_toLp4 hE.le (HdotHalf.reprFunc_ae_eq M)
      change 2 * E * a ≤ 2 * U_el E (HdotHalf.reprFunc M) at hreal
      linarith
    have hpar : ‖V + V_D‖ ^ 2 + ‖V - V_D‖ ^ 2 = 2 * ‖V‖ ^ 2 + 2 * ‖V_D‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hM_sq : ‖((1 / 2 : ℝ)) • (V + V_D)‖ ^ 2 = (1 / 4 : ℝ) * ‖V + V_D‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
    have hdiff_norm : ‖V - V_D‖ ^ 2 ≤ 4 * τ / E := by
      have h1 : (E / 4) * ‖V - V_D‖ ^ 2 ≤ τ := by
        have h2 : (E / 4) * (‖V + V_D‖ ^ 2 + ‖V - V_D‖ ^ 2) =
            2 * ((E / 4) * ‖V‖ ^ 2) + 2 * ((E / 4) * ‖V_D‖ ^ 2) := by rw [hpar]; ring
        have h3 : 4 * ((E / 4) * ‖((1 / 2 : ℝ)) • (V + V_D)‖ ^ 2) = (E / 4) * ‖V + V_D‖ ^ 2 := by
          rw [hM_sq]; ring
        linarith
      rw [le_div_iff₀ hE]; linarith
    -- Define w_diff := (1 / γ) * (v - v_Ds): finiteField with small graph norm!
    let w_diff : R2 → ℝ := fun x => γ⁻¹ * (v x - v_Ds x)
    have hwd_ae : w_diff =ᵐ[volume] (HdotHalf.toLp4 (γ⁻¹ • (V - V_D)) : R2 → ℝ) := by
      rw [HdotHalf.toLp4_smul, HdotHalf.toLp4_sub]
      filter_upwards [Lp.coeFn_smul γ⁻¹ (HdotHalf.toLp4 V - HdotHalf.toLp4 V_D),
        Lp.coeFn_sub (HdotHalf.toLp4 V) (HdotHalf.toLp4 V_D), hV, hVD] with x h1 h2 hvx hdx
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, hvx, hdx]
    have hwd_m : Measurable w_diff := measurable_const.mul (hv_fin.1.sub hvDs_fin.1)
    have hwd_fin : FiniteField w_diff :=
      ⟨hwd_m, (hv_fin.2.1.sub hvDs_fin.2.1).const_mul γ⁻¹,
        HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 hwd_m hwd_ae⟩
    have hwd_gag : gagliardoEnergyENN univ w_diff ≤ ENNReal.ofReal (16 * Real.pi * τ / (E * γ ^ 2)) := by
      have hU1 := HdotHalf.U_el_eq_of_ae_toLp4 zero_le_one hwd_ae
      have hU2 : U_el 1 w_diff = (1 / (16 * Real.pi)) * (gagliardoEnergyENN univ w_diff).toReal := by
        unfold U_el U_gag U_gagENN
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hreal : (gagliardoEnergyENN univ w_diff).toReal ≤ 16 * Real.pi * τ / (E * γ ^ 2) := by
        have h1 : (gagliardoEnergyENN univ w_diff).toReal = 4 * Real.pi * ‖γ⁻¹ • (V - V_D)‖ ^ 2 := by
          have h1' : 4 * U_el 1 w_diff = ‖γ⁻¹ • (V - V_D)‖ ^ 2 := by linarith
          have h2' : 16 * Real.pi * U_el 1 w_diff = (gagliardoEnergyENN univ w_diff).toReal := by
            field_simp [Real.pi_ne_zero] at hU2 ⊢; linarith
          rw [← h1', ← h2']; ring
        rw [h1, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hγ_pos).le, mul_pow, inv_pow]
        have h2 : 4 * Real.pi * ((γ ^ 2)⁻¹ * ‖V - V_D‖ ^ 2) ≤ 4 * Real.pi * ((γ ^ 2)⁻¹ * (4 * τ / E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_norm (by positivity)) (by positivity)
        have h3 : 4 * Real.pi * ((γ ^ 2)⁻¹ * (4 * τ / E)) = 16 * Real.pi * τ / (E * γ ^ 2) := by
          field_simp [hE.ne', hγ_pos.ne']
          ring
        rw [← h3]
        exact h2
      rw [← ENNReal.ofReal_toReal hwd_fin.2.2.ne]
      exact ENNReal.ofReal_le_ofReal hreal
    -- Cover A_k \ S by G ∪ (U₁ ∩ K_closedᶜ) using HalfQuasiContinuous f!
    obtain ⟨f, hfv, hfq, S, hS0, hfge⟩ := hqv
    obtain ⟨G, hG_open, hG_cap, hf_cont⟩ := hfq (ENNReal.ofReal (r / 64))
      (ENNReal.ofReal_pos.mpr (by positivity))
    let U₁ : Set R2 := {x : R2 | a + δ / 2 < ‖x - x₀‖}
    have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    let K_cl : Set R2 := {x : R2 | x ∈ Gᶜ ∧ f x ≤ c}
    have hK_closed : IsClosed K_cl := hG_open.isClosed_compl.isClosed_le hf_cont continuousOn_const
    let O_bad : Set R2 := U₁ ∩ K_clᶜ
    have hObad_open : IsOpen O_bad := hU₁_open.inter hK_closed.isOpen_compl
    have hAk_sub : A_k ⊆ S ∪ (G ∪ O_bad) := by
      intro x ⟨hxΩ, hxnorm⟩
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · right
        by_cases hxG : x ∈ G
        · exact Or.inl hxG
        · right
          refine ⟨show a + δ / 2 < ‖x - x₀‖ by linarith, fun hK => ?_⟩
          have hf1 : 1 ≤ f x := hfge x ⟨hxΩ, hxS⟩
          linarith [hK.2, hc_lt1]
    -- Cover G ∪ O_bad by the open set O_G ∪ O_bad and test with u := max v_G 0 + max w_diff 0.
    have hG_cap' : outerHalfCap G < ENNReal.ofReal (r / 64) := hG_cap
    unfold outerHalfCap at hG_cap'
    simp only [iInf_lt_iff] at hG_cap'
    obtain ⟨O_G, hOG_open, hG_sub_OG, v_G, hvG_fin, hvG_ge, hvG_norm⟩ := hG_cap'
    -- Take open cover O_tot := O_G ∪ O_bad ⊇ G ∪ O_bad, with test function u := max v_G 0 + max w_diff 0!
    have hcap_GU : outerHalfCap (G ∪ O_bad) ≤
        4 * (ENNReal.ofReal (r / 64) + ((eLpNorm w_diff 4 volume) ^ 2 + gagliardoEnergyENN univ w_diff)) := by
      -- Prove via u = max v_G 0 + max w_diff 0 on O_G ∪ O_bad!
      obtain ⟨hwG, hLpG, hgagG⟩ := finiteField_posPart hvG_fin
      obtain ⟨hwdp, hLpd, hgagd⟩ := finiteField_posPart hwd_fin
      let u : R2 → ℝ := fun x => max (v_G x) 0 + max (w_diff x) 0
      have hum : Measurable u := hwG.1.add hwdp.1
      have hu_lp : MemLp u 4 volume := hwG.2.1.add hwdp.2.1
      have hu_gag : gagliardoEnergyENN univ u ≤
          2 * gagliardoEnergyENN univ v_G + 2 * gagliardoEnergyENN univ w_diff := by
        have hm_ker : ∀ g_fn : R2 → ℝ, Measurable g_fn →
            Measurable (fun x : R2 => ∫⁻ y : R2, ENNReal.ofReal ((g_fn x - g_fn y) ^ 2 / ‖x - y‖ ^ 3)) :=
          fun g_fn hg_fn => Measurable.lintegral_prod_right' (ν := (volume : Measure R2))
            ((((hg_fn.comp measurable_fst).sub (hg_fn.comp measurable_snd)).pow_const 2 |>.div
              (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal)
        have hstep : gagliardoEnergyENN univ u ≤
            2 * gagliardoEnergyENN univ (fun x => max (v_G x) 0) +
            2 * gagliardoEnergyENN univ (fun x => max (w_diff x) 0) := by
          unfold gagliardoEnergyENN
          rw [Measure.restrict_univ, ← lintegral_const_mul _ (hm_ker _ hwG.1),
            ← lintegral_const_mul _ (hm_ker _ hwdp.1),
            ← lintegral_add_left ((hm_ker _ hwG.1).const_mul 2)]
          refine lintegral_mono fun x => ?_
          have hmx1 : Measurable (fun y : R2 => ENNReal.ofReal ((max (v_G x) 0 - max (v_G y) 0) ^ 2 / ‖x - y‖ ^ 3)) :=
            (((measurable_const.sub hwG.1).pow_const 2).div
              (((continuous_const.sub continuous_id).norm.pow 3).measurable)).ennreal_ofReal
          have hmx2 : Measurable (fun y : R2 => ENNReal.ofReal ((max (w_diff x) 0 - max (w_diff y) 0) ^ 2 / ‖x - y‖ ^ 3)) :=
            (((measurable_const.sub hwdp.1).pow_const 2).div
              (((continuous_const.sub continuous_id).norm.pow 3).measurable)).ennreal_ofReal
          rw [← lintegral_const_mul _ hmx1, ← lintegral_const_mul _ hmx2,
            ← lintegral_add_left (hmx1.const_mul 2)]
          refine lintegral_mono fun y => ?_
          have h2eq : ∀ z : ℝ, 0 ≤ z → (2 : ENNReal) * ENNReal.ofReal z = ENNReal.ofReal (2 * z) :=
            fun z _ => by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
          rw [h2eq _ (by positivity), h2eq _ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hsq : (u x - u y) ^ 2 ≤
              2 * (max (v_G x) 0 - max (v_G y) 0) ^ 2 + 2 * (max (w_diff x) 0 - max (w_diff y) 0) ^ 2 := by
            dsimp only [u]
            nlinarith [sq_nonneg ((max (v_G x) 0 - max (v_G y) 0) - (max (w_diff x) 0 - max (w_diff y) 0))]
          have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ ‖x - y‖ ^ 3)
          linarith [add_div (2 * (max (v_G x) 0 - max (v_G y) 0) ^ 2)
              (2 * (max (w_diff x) 0 - max (w_diff y) 0) ^ 2) (‖x - y‖ ^ 3),
            mul_div_assoc (2 : ℝ) ((max (v_G x) 0 - max (v_G y) 0) ^ 2) (‖x - y‖ ^ 3),
            mul_div_assoc (2 : ℝ) ((max (w_diff x) 0 - max (w_diff y) 0) ^ 2) (‖x - y‖ ^ 3)]
        exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hgagG bot_le)
          (mul_le_mul_of_nonneg_left hgagd bot_le))
      have hu_fin : FiniteField u :=
        ⟨hum, hu_lp, lt_of_le_of_lt hu_gag
          (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hvG_fin.2.2,
            ENNReal.mul_lt_top (by simp) hwd_fin.2.2⟩)⟩
      -- Check u ≥ 1 a.e. on O_G ∪ O_bad!
      have hvDs_le_θ : ∀ᵐ x ∂volume.restrict U₁, v_Ds x ≤ θ := by
        have hkel_shift : ∀ᵐ x ∂volume.restrict (Metric.closedBall x₀ a)ᶜ, v_Ds x ≤ a / ‖x - x₀‖ := by
          rw [ae_iff]
          have hm1 : MeasurableSet {x : R2 | ¬ (v_Ds x ≤ a / ‖x - x₀‖)} :=
            (measurableSet_le hvDs_fin.1 (measurable_const.div (continuous_id.sub continuous_const).norm.measurable)).compl
          have hm0 : MeasurableSet {y : R2 | ¬ (v_D y ≤ a / ‖y‖)} :=
            (measurableSet_le hv_D.1 (measurable_const.div continuous_norm.measurable)).compl
          rw [Measure.restrict_apply hm1]
          have hpre : {x : R2 | ¬ (v_Ds x ≤ a / ‖x - x₀‖)} ∩ (Metric.closedBall x₀ a)ᶜ =
              (fun x : R2 => x - x₀) ⁻¹' ({y : R2 | ¬ (v_D y ≤ a / ‖y‖)} ∩ (Metric.closedBall (0 : R2) a)ᶜ) := by
            ext x; simp [v_Ds, Metric.mem_closedBall, dist_eq_norm]
          rw [hpre, (measurePreserving_sub_right (volume : Measure R2) x₀).measure_preimage_emb
            (MeasurableEquiv.subRight x₀).measurableEmbedding]
          have h0 := ae_iff.mp (hkelvin.mono fun _ hk => hk.1)
          rwa [Measure.restrict_apply hm0] at h0
        have hU₁_sub : U₁ ⊆ (Metric.closedBall x₀ a)ᶜ := fun x hx => by
          simpa [U₁, Metric.mem_closedBall, dist_eq_norm] using lt_trans (lt_add_of_pos_right a (half_pos hδ_pos)) hx
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hU₁_sub hkel_shift,
          ae_restrict_mem hU₁_open.measurableSet] with x hx hxU₁
        have hdiv : a / ‖x - x₀‖ ≤ θ :=
          div_le_div_of_nonneg_left ha_pos.le (by positivity) (le_of_lt hxU₁)
        exact hx.trans hdiv
      have hu_ge : ∀ᵐ x ∂volume.restrict (O_G ∪ O_bad), 1 ≤ u x := by
        apply (ae_restrict_iff' (hOG_open.union hObad_open).measurableSet).mpr
        filter_upwards [(ae_restrict_iff' hOG_open.measurableSet).mp hvG_ge,
          (ae_restrict_iff' hU₁_open.measurableSet).mp hvDs_le_θ, hfv] with x hxG hxθ hfx hxU
        rcases hxU with h1 | h2
        · have : 1 ≤ max (v_G x) 0 := (hxG h1).trans (le_max_left _ _)
          have : 0 ≤ max (w_diff x) 0 := le_max_right _ _
          dsimp only [u]; linarith
        · by_cases hxG' : x ∈ G
          · have : 1 ≤ max (v_G x) 0 := (hxG (hG_sub_OG hxG')).trans (le_max_left _ _)
            have : 0 ≤ max (w_diff x) 0 := le_max_right _ _
            dsimp only [u]; linarith
          · have hfx_gt : c < f x := by
              by_contra hle; push_neg at hle
              exact h2.2 ⟨hxG', hle⟩
            have hv_gt : c < v x := hfx ▸ hfx_gt
            have hvd_le : v_Ds x ≤ θ := hxθ h2.1
            have hwd_ge1 : 1 ≤ w_diff x := by
              dsimp only [w_diff]
              rw [← div_eq_inv_mul, one_le_div hγ_pos]
              unfold c γ at *; linarith
            have : 0 ≤ max (v_G x) 0 := le_max_right _ _
            have : 1 ≤ max (w_diff x) 0 := hwd_ge1.trans (le_max_left _ _)
            dsimp only [u]; linarith
      have hu_lp_sq : (eLpNorm u 4 volume) ^ 2 ≤
          4 * (eLpNorm v_G 4 volume) ^ 2 + 4 * (eLpNorm w_diff 4 volume) ^ 2 := by
        have htri : eLpNorm u 4 volume ≤ eLpNorm v_G 4 volume + eLpNorm w_diff 4 volume :=
          (eLpNorm_add_le (f := fun x => max (v_G x) 0) (g := fun x => max (w_diff x) 0)
            (p := 4) (μ := volume) (by norm_num)).trans (add_le_add hLpG hLpd)
        rcases le_total (eLpNorm v_G 4 volume) (eLpNorm w_diff 4 volume) with h | h
        · calc (eLpNorm u 4 volume) ^ 2
              ≤ (eLpNorm w_diff 4 volume + eLpNorm w_diff 4 volume) ^ 2 :=
                pow_le_pow_left (htri.trans (add_le_add_left h _)) 2
            _ = 4 * (eLpNorm w_diff 4 volume) ^ 2 := by ring
            _ ≤ 4 * (eLpNorm v_G 4 volume) ^ 2 + 4 * (eLpNorm w_diff 4 volume) ^ 2 := le_add_self
        · calc (eLpNorm u 4 volume) ^ 2
              ≤ (eLpNorm v_G 4 volume + eLpNorm v_G 4 volume) ^ 2 :=
                pow_le_pow_left (htri.trans (add_le_add_right h _)) 2
            _ = 4 * (eLpNorm v_G 4 volume) ^ 2 := by ring
            _ ≤ 4 * (eLpNorm v_G 4 volume) ^ 2 + 4 * (eLpNorm w_diff 4 volume) ^ 2 := le_self_add
      have hcap_u : outerHalfCap (G ∪ O_bad) ≤ (eLpNorm u 4 volume) ^ 2 + gagliardoEnergyENN univ u := by
        unfold outerHalfCap
        exact iInf_le_of_le (O_G ∪ O_bad) (iInf_le_of_le (hOG_open.union hObad_open)
          (iInf_le_of_le (Set.union_subset_union hG_sub_OG Subset.rfl)
            (iInf_le_of_le u (iInf_le_of_le hu_fin (iInf_le _ hu_ge)))))
      have hgag4 : gagliardoEnergyENN univ u ≤
          4 * gagliardoEnergyENN univ v_G + 4 * gagliardoEnergyENN univ w_diff :=
        hu_gag.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) bot_le)
          (mul_le_mul_of_nonneg_right (by norm_num) bot_le))
      calc outerHalfCap (G ∪ O_bad)
          ≤ (eLpNorm u 4 volume) ^ 2 + gagliardoEnergyENN univ u := hcap_u
        _ ≤ (4 * (eLpNorm v_G 4 volume) ^ 2 + 4 * (eLpNorm w_diff 4 volume) ^ 2) +
            (4 * gagliardoEnergyENN univ v_G + 4 * gagliardoEnergyENN univ w_diff) :=
          add_le_add hu_lp_sq hgag4
        _ = 4 * (((eLpNorm v_G 4 volume) ^ 2 + gagliardoEnergyENN univ v_G) +
                 ((eLpNorm w_diff 4 volume) ^ 2 + gagliardoEnergyENN univ w_diff)) := by ring
        _ ≤ 4 * (ENNReal.ofReal (r / 64) +
                 ((eLpNorm w_diff 4 volume) ^ 2 + gagliardoEnergyENN univ w_diff)) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hvG_norm.le _) bot_le
    -- Combine with D.deny_lions_L4 to get outerHalfCap A_k ≤ ENNReal.ofReal (r / 2) < ENNReal.ofReal r!
    have hwd_tot : (eLpNorm w_diff 4 volume) ^ 2 + gagliardoEnergyENN univ w_diff ≤ ENNReal.ofReal (r / 64) := by
      have hLp := D.deny_lions_L4 w_diff hwd_fin.1 hwd_fin.2.1
      calc (eLpNorm w_diff 4 volume) ^ 2 + gagliardoEnergyENN univ w_diff
          ≤ ENNReal.ofReal D.C_DL * gagliardoEnergyENN univ w_diff + gagliardoEnergyENN univ w_diff :=
            add_le_add_left hLp _
        _ = ENNReal.ofReal (D.C_DL + 1) * gagliardoEnergyENN univ w_diff := by
            rw [ENNReal.ofReal_add D.C_DL_pos.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
        _ ≤ ENNReal.ofReal (D.C_DL + 1) * ENNReal.ofReal (16 * Real.pi * τ / (E * γ ^ 2)) :=
            mul_le_mul_of_nonneg_left hwd_gag bot_le
        _ = ENNReal.ofReal ((D.C_DL + 1) * (16 * Real.pi * τ / (E * γ ^ 2))) :=
            (ENNReal.ofReal_mul (by linarith [D.C_DL_pos])).symm
        _ = ENNReal.ofReal (r / 128) := by
            congr 1; unfold τ
            have hC1 : D.C_DL + 1 ≠ 0 := by linarith [D.C_DL_pos]
            field_simp [hE.ne', hγ_pos.ne', Real.pi_ne_zero, hC1]; ring
        _ ≤ ENNReal.ofReal (r / 64) := ENNReal.ofReal_le_ofReal (by linarith)
    have hAk_le : outerHalfCap A_k ≤ ENNReal.ofReal (r / 2) := by
      calc outerHalfCap A_k
          ≤ outerHalfCap (S ∪ (G ∪ O_bad)) := outerHalfCap_mono hAk_sub
        _ ≤ 4 * (outerHalfCap S + outerHalfCap (G ∪ O_bad)) := outerHalfCap_union_le S (G ∪ O_bad)
        _ = 4 * outerHalfCap (G ∪ O_bad) := by rw [hS0, zero_add]
        _ ≤ 4 * (4 * (ENNReal.ofReal (r / 64) + ENNReal.ofReal (r / 64))) :=
            mul_le_mul_of_nonneg_left (hcap_GU.trans (mul_le_mul_of_nonneg_left
              (add_le_add_right hwd_tot _) bot_le)) bot_le
        _ = ENNReal.ofReal (r / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              show (4 : ENNReal) * (4 * ENNReal.ofReal (r / 64 + r / 64)) =
                ENNReal.ofReal 16 * ENNReal.ofReal (r / 64 + r / 64) by
                  rw [← mul_assoc]; norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    have hcontr : ENNReal.ofReal r < ENNReal.ofReal (r / 2) := lt_of_lt_of_le hr_lt hAk_le
    linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r / 2)).mp hcontr]
  · -- Converse: outerHalfCap (Ω \ closedBall x₀ a) = 0 ∧ volume (ball x₀ a \ Ω) = 0 ⇒ K_qcapENN E Ω = 2 E a!
    rintro ⟨x₀, hcap_null, _⟩
    apply le_antisymm _ hleft
    -- For every ε > 0, dilate the disk to B(x₀, (1 + ε) a) ⊃ closedBall x₀ a:
    -- since B(x₀, (1 + ε) a) is open, K_qcapENN E (B(x₀, (1+ε)a)) = K_varENN E (B(x₀, (1+ε)a)) = 2 E (1+ε) a!
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set η : ℝ := (ε : ℝ) / (2 * E * a)
    have hη_pos : 0 < η := div_pos (NNReal.coe_pos.mpr hε) (by positivity)
    set B_big : Set R2 := Metric.ball x₀ ((1 + η) * a)
    have hcl_sub : Metric.closedBall x₀ a ⊆ B_big :=
      Metric.closedBall_subset_ball (by nlinarith)
    have hΩ_sub : Ω ⊆ B_big ∪ (Ω \ Metric.closedBall x₀ a) := fun x hx => by
      by_cases hcl : x ∈ Metric.closedBall x₀ a
      · exact Or.inl (hcl_sub hcl)
      · exact Or.inr ⟨hx, hcl⟩
    have hK_big : K_qcapENN E B_big = ENNReal.ofReal (2 * E * ((1 + η) * a)) := by
      rw [K_qcapENN_eq_K_varENN_of_isOpen Q hE Metric.isOpen_ball]
      have htr : Metric.ball x₀ ((1 + η) * a) = (fun y => y + x₀) '' Metric.ball (0 : R2) ((1 + η) * a) := by
        ext x; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
        exact ⟨fun h => ⟨x - x₀, by simpa using h, by abel⟩,
               fun ⟨y, hy, hyx⟩ => by rw [← hyx, add_sub_cancel_right]; simpa using hy⟩
      rw [htr, K_varENN_translate, (disk_solution R hE (by positivity) 1).1]
    have hK_null : K_qcapENN E (Ω \ Metric.closedBall x₀ a) = 0 := by
      -- Since outerHalfCap (Ω \ closedBall x₀ a) = 0, its K_qcapENN is 0!
      apply le_bot_iff.mp
      have hz : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
      have hqz : QuasiGeOne (Ω \ Metric.closedBall x₀ a) (0 : R2 → ℝ) :=
        ⟨0, EventuallyEq.rfl, continuous_halfQuasiContinuous continuous_const,
          Ω \ Metric.closedBall x₀ a, hcap_null, fun _ h => absurd h.1 h.2⟩
      have hle : K_qcapENN E (Ω \ Metric.closedBall x₀ a) ≤ 2 * U_elENN E (0 : R2 → ℝ) :=
        mul_le_mul_of_nonneg_left (iInf_le_of_le 0 (iInf_le_of_le hz (iInf_le _ hqz))) bot_le
      simpa [U_elENN, U_gagENN, gagliardoEnergyENN] using hle
    have hK_mono : K_qcapENN E Ω ≤ K_qcapENN E (B_big ∪ (Ω \ Metric.closedBall x₀ a)) := by
      unfold K_qcapENN
      apply mul_le_mul_of_nonneg_left _ bot_le
      refine le_iInf fun v => le_iInf fun hv => le_iInf fun hq => ?_
      obtain ⟨f, hfv, hfq, S, hS0, hfge⟩ := hq
      exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le _ ⟨f, hfv, hfq, S, hS0,
        fun x ⟨hxΩ, hxS⟩ => hfge x ⟨hΩ_sub hxΩ, hxS⟩⟩))
    calc K_qcapENN E Ω
        ≤ K_qcapENN E (B_big ∪ (Ω \ Metric.closedBall x₀ a)) := hK_mono
      _ ≤ K_qcapENN E B_big + K_qcapENN E (Ω \ Metric.closedBall x₀ a) :=
          K_qcapENN_union_le E B_big (Ω \ Metric.closedBall x₀ a)
      _ = ENNReal.ofReal (2 * E * ((1 + η) * a)) := by rw [hK_big, hK_null, add_zero]
      _ = ENNReal.ofReal (2 * E * a) + (ε : ENNReal) := by
          have heq : 2 * E * ((1 + η) * a) = 2 * E * a + (ε : ℝ) := by
            unfold η; field_simp [hE.ne', ha_pos.ne']
          rw [heq, ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

/-- **Theorem 4(c) — Assembled Regular-Open ($C^2$) Strict Isoperimetric Inequality:**
For any bounded regular open set $\Omega$ ($\Omega = \mathrm{int}(\overline{\Omega})$, automatic
for every bounded $C^2$ open set — with the exterior-open condition derived directly from
regularity!) that is NOT a circular disk, the left-hand isoperimetric bound is **strict** in both
`K_varENN` and `K_qcapENN`! -/
theorem thm_4c_open_strict_of_ne_ball {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (R : RieszHalfSpace) (AL : AlmgrenLiebInput E)
    (Q : QuasiRepresentativeInput)
    {Ω : Set R2} (ho : IsOpen Ω) (hreg : Ω = interior (closure Ω))
    (hbdd : Bornology.IsBounded Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (hnot_ball : ∀ x₀ : R2, Ω ≠ Metric.ball x₀ (Real.sqrt (volume.real Ω / Real.pi))) :
    let a := Real.sqrt (volume.real Ω / Real.pi)
    ENNReal.ofReal (2 * E * a) < K_varENN E Ω ∧
    ENNReal.ofReal (2 * E * a) < K_qcapENN E Ω := by
  intro a
  have h1 := thm_4c_complete D R AL (N := 1) (fun _ => Ω) (fun _ => ho.measurableSet)
    (fun _ => hbdd) (by simpa only [iUnion_const] using hp) (by simpa only [iUnion_const] using hf)
  simp only [iUnion_const] at h1
  have hext : ∀ x₀ : R2, ∀ x ∈ frontier Ω ∩ Metric.ball x₀ a,
      ∃ U : Set R2, IsOpen U ∧ U.Nonempty ∧ U ⊆ Metric.ball x₀ a \ closure Ω := by
    intro x₀ x ⟨hx_fr, hx_ball⟩
    refine ⟨Metric.ball x₀ a \ closure Ω, Metric.isOpen_ball.inter isClosed_closure.isOpen_compl, ?_, Subset.rfl⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : Metric.ball x₀ a ⊆ closure Ω := Set.diff_eq_empty.mp hne
    have hx_int : x ∈ interior (closure Ω) := interior_maximal hsub Metric.isOpen_ball hx_ball
    have hx_Ω : x ∈ Ω := hreg.symm ▸ hx_int
    exact hx_fr.2 (ho.interior_eq.symm ▸ hx_Ω)
  have hlt_var : ENNReal.ofReal (2 * E * a) < K_varENN E Ω := by
    apply lt_of_le_of_ne h1.1
    intro heq
    obtain ⟨x₀, hdiff, hball⟩ := h1.2.2.2.mp heq.symm
    exact hnot_ball x₀ (open_set_eq_ball_of_ae_eq ho hdiff hball (hext x₀))
  exact ⟨hlt_var, by rwa [K_qcapENN_eq_K_varENN_of_isOpen Q hE ho]⟩

/-- **Theorem 2(d) — Direct Link to `K_varENN` and Impossibility of Uniform $G_{\mathrm{loc}} \equiv w$
on $N \ge 2$ Disjoint Congruent Circular Disks (ZERO `hpos_mass` assumption!):**
Given `CoulombDualEstimate`, `FractionalSobolevData`, `RieszHalfSpace`, `AlmgrenLiebInput`,
and `PatchInput` for the $N$-disk array $\Omega_0 = \bigcup_{k=1}^N B(c_k, a_1)$ ($N \ge 2$):
1. **Proves** that the equilibrium probability measure $\mu$ carries strictly positive mass on at
   least two distinct disks $i_0 \ne j_0$ (if all mass sat on a single disk $k_0$, Thomson's bound
   on that disk would give $K_{\mathrm{var}}(\Omega_0) \le 2 E^* a_1$, contradicting the
   isoperimetric lower bound $K_{\mathrm{var}}(\Omega_0) \ge 2 E^* \sqrt{N}\,a_1 > 2 E^* a_1$!);
2. Derives the Thomson lower bound $K_{\mathrm{arr}}(t) \ge \pi E^* / I_{\mathbb{R}}(t)$
   **directly from `CoulombDualEstimate`** for the actual shifted array stiffness
   $K_{\mathrm{arr}}(t) = (K_{\mathrm{var}}(\bigcup_k B((1+t) c_k, a_1)))_{\mathbb{R}}$;
3. Proves $K_{\mathrm{arr}}'(0) > 0$ strictly;
4. Pairs with Hadamard's shape derivative for radial center shifts
   $K_{\mathrm{arr}}'(0) = 2 \sum_k \langle c_k, \int_{\partial D_k} G_{\mathrm{loc}, k} \hat{n}_k \rangle$
   and $\int_{\partial D_k} \hat{n}_k = 0$ to prove **$\neg (\forall k s, G_{\mathrm{loc}, k}(s) = w)$**
   (uniform $G_{\mathrm{loc}} \equiv w$ is impossible on $N \ge 2$ congruent circular disks!). -/
theorem thm_2d_disk_array_no_uniform_G {B : Type*} [MeasurableSpace B]
    {N : ℕ} (hN : 2 ≤ N) {a₁ E w : ℝ} (ha₁ : 0 < a₁) {hE : 0 < E}
    (D : FractionalSobolevData E hE) (R : RieszHalfSpace) (AL : AlmgrenLiebInput E)
    (C : CoulombDualEstimate)
    (c : Fin N → R2) (hsep : ∀ i j : Fin N, i ≠ j → 2 * a₁ < ‖c i - c j‖)
    (P : PatchInput (⋃ i, Metric.ball (c i) a₁))
    (K' : ℝ)
    (hderiv : HasDerivAt
      (fun t : ℝ => (K_varENN E (⋃ i, Metric.ball ((1 + t) • c i) a₁)).toReal) K' 0) :
    0 < K' ∧
    (∀ (μB : Fin N → Measure B) (normal : Fin N → B → R2) (G_loc : Fin N → B → ℝ),
      K' = 2 * ∑ k : Fin N, inner ℝ (c k) (∫ s : B, G_loc k s • normal k s ∂(μB k)) →
      (∀ k : Fin N, ∫ s : B, normal k s ∂(μB k) = 0) →
      ¬ (∀ (k : Fin N) (s : B), G_loc k s = w)) := by
  -- Extract equilibrium measure μ from equilibrium_reaction!
  obtain ⟨μ, hμ_prob, hμ_abs, _, _, _, hK0_pos, hK0_eq, hK0_var, _⟩ :=
    equilibrium_reaction hE C P
  have hμ_vol : μ ≪ volume :=
    hμ_abs.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hI0_pos : 0 < (planarEnergy μ).toReal := by
    by_contra hle; push_neg at hle
    have h0 : (planarEnergy μ).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [h0, div_zero] at hK0_eq
    linarith
  have hI0_fin : planarEnergy μ < ⊤ := (ENNReal.toReal_pos_iff.mp hI0_pos).2
  -- Partition μ into μ_k := μ.restrict (ball (c k) a₁)
  let μ_part : Fin N → Measure R2 := fun k => μ.restrict (Metric.ball (c k) a₁)
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin N => Metric.ball (c i) a₁) := by
    intro i j hij
    change Disjoint (Metric.ball (c i) a₁) (Metric.ball (c j) a₁)
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : ‖x - c i‖ < a₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hxi
    have h2 : ‖x - c j‖ < a₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hxj
    have htri : ‖c i - c j‖ ≤ ‖x - c i‖ + ‖x - c j‖ := by
      have : c i - c j = (x - c j) - (x - c i) := by abel
      rw [this]; calc ‖(x - c j) - (x - c i)‖ ≤ ‖x - c j‖ + ‖x - c i‖ := norm_sub_le _ _
        _ = ‖x - c i‖ + ‖x - c j‖ := add_comm _ _
    linarith [hsep i j hij]
  have hμ_sum : μ = Measure.sum μ_part := by
    have h1 := Measure.restrict_iUnion hdisj (fun _ => Metric.isOpen_ball.measurableSet) (μ := μ)
    have h2 : μ.restrict (⋃ i, Metric.ball (c i) a₁) = μ := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      exact (ae_restrict_mem (MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet)).filter_mono hμ_abs.ae_le
    rw [← h2, h1]
  -- Pushed-forward probability measure μ_t := ∑_k (x ↦ x + t • c k)_# μ_part k on Ω_t!
  let T_shift : ℝ → Fin N → R2 → R2 := fun t k x => x + t • c k
  let μ_t : ℝ → Measure R2 := fun t => Measure.sum (fun k => (μ_part k).map (T_shift t k))
  -- Show planarEnergy (μ_t t) = diskArrayCoulombEnergy c a₁ μ_part t for every t ≥ 0!
  have hE_eq : ∀ t : ℝ, 0 ≤ t → planarEnergy (μ_t t) = diskArrayCoulombEnergy c a₁ μ_part t := by
    intro t _
    unfold planarEnergy diskArrayCoulombEnergy
    have hsum_lint : ∀ (ν : Fin N → Measure R2) (f : R2 → ENNReal), Measurable f →
        (∫⁻ x, f x ∂(Measure.sum ν)) = ∑ k : Fin N, ∫⁻ x, f x ∂(ν k) := by
      intro ν f _
      rw [lintegral_sum_measure, tsum_fintype]
    have hker_m : Measurable (Function.uncurry planarKernel) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.ennreal_ofReal).inv
    have hker_x : ∀ x : R2, Measurable (fun y => planarKernel x y) := fun x =>
      ((continuous_const.sub continuous_id).norm.measurable.ennreal_ofReal).inv
    have houter_m : Measurable (fun x : R2 => ∫⁻ y, planarKernel x y ∂(μ_t t)) :=
      Measurable.lintegral_prod_right' (ν := μ_t t) hker_m
    rw [hsum_lint _ _ houter_m]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner_eq : ∀ x : R2, (∫⁻ y, planarKernel x y ∂(μ_t t)) =
        ∑ j : Fin N, ∫⁻ y, planarKernel x y ∂((μ_part j).map (T_shift t j)) := fun x =>
      hsum_lint _ _ (hker_x x)
    simp_rw [hinner_eq]
    have hlint_sum : ∀ (s : Finset (Fin N)) (f : Fin N → R2 → ENNReal),
        (∀ j ∈ s, Measurable (f j)) →
        (∫⁻ x, ∑ j ∈ s, f j x ∂((μ_part i).map (T_shift t i))) =
        ∑ j ∈ s, ∫⁻ x, f j x ∂((μ_part i).map (T_shift t i)) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
          ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    rw [hlint_sum Finset.univ (fun j x => ∫⁻ y, planarKernel x y ∂((μ_part j).map (T_shift t j)))
      (fun j _ => Measurable.lintegral_prod_right' (ν := (μ_part j).map (T_shift t j)) hker_m)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm_ti : Measurable (T_shift t i) := measurable_id.add measurable_const
    have hm_tj : Measurable (T_shift t j) := measurable_id.add measurable_const
    have hm_inner : Measurable (fun x : R2 => ∫⁻ y, planarKernel x y ∂((μ_part j).map (T_shift t j))) :=
      Measurable.lintegral_prod_right' (ν := (μ_part j).map (T_shift t j)) hker_m
    rw [lintegral_map hm_inner hm_ti]
    have hmap_j : ∀ x : R2, (∫⁻ y, planarKernel (T_shift t i x) y ∂((μ_part j).map (T_shift t j))) =
        ∫⁻ y, planarKernel (T_shift t i x) (T_shift t j y) ∂(μ_part j) := fun x =>
      lintegral_map (hker_x _) hm_tj
    simp_rw [hmap_j]
    -- Restrict from μ_part i to μ_part i restricted to ball (c i) a₁ (identical!) and replace planarKernel by ofReal (‖·‖⁻¹) a.e.
    have hrestr_self : ∀ k : Fin N, (μ_part k).restrict (Metric.ball (c k) a₁) = μ_part k := fun k =>
      Measure.restrict_restrict_of_subset Subset.rfl
    rw [hrestr_self i]
    refine lintegral_congr fun x => ?_
    rw [hrestr_self j]
    refine lintegral_congr_ae ?_
    -- Since μ_part j ≪ volume, the single point y where T_shift t j y = T_shift t i x has measure 0!
    have hne_ae : ∀ᵐ y ∂(μ_part j), T_shift t i x ≠ T_shift t j y := by
      have hbad : {y : R2 | ¬ (T_shift t i x ≠ T_shift t j y)} = {T_shift t i x - t • c j} := by
        ext y; simp only [Set.mem_setOf_eq, not_not, Set.mem_singleton_iff, T_shift]
        exact ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
      rw [ae_iff, hbad]
      have hvol0 : volume ({T_shift t i x - t • c j} : Set R2) = 0 := measure_singleton _
      exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.trans hμ_vol) hvol0
    filter_upwards [hne_ae] with y hne_xy
    have hpos : 0 < ‖T_shift t i x - T_shift t j y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_xy)
    unfold planarKernel
    rw [ENNReal.ofReal_inv_of_pos hpos]
  -- At t = 0, μ_t 0 = μ!
  have hμ_t0 : μ_t 0 = μ := by
    rw [hμ_sum]
    dsimp only [μ_t]
    congr 1; funext k
    have : T_shift 0 k = id := by ext x; simp [T_shift]
    rw [this, Measure.map_id]
  have hI0_disk_eq : diskArrayCoulombEnergy c a₁ μ_part 0 = planarEnergy μ := by
    rw [← hE_eq 0 le_rfl, hμ_t0]
  -- Each μ_t t is a probability measure ≪ volume.restrict (Ω_t)!
  have hμt_prob : ∀ t : ℝ, IsProbabilityMeasure (μ_t t) := fun t => by
    refine ⟨?_⟩
    unfold μ_t
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hmap_u : ∀ k : Fin N, ((μ_part k).map (T_shift t k)) Set.univ = μ_part k Set.univ := fun k =>
      Measure.map_apply (measurable_id.add measurable_const) MeasurableSet.univ
    simp_rw [hmap_u]
    have hsum1 : ∑ k : Fin N, μ_part k Set.univ = μ Set.univ := by
      conv_rhs => rw [hμ_sum]
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    rw [hsum1, measure_univ]
  have hμt_abs : ∀ t : ℝ, μ_t t ≪ volume.restrict (⋃ i, Metric.ball ((1 + t) • c i) a₁) := by
    intro t s hs
    set Ω_t : Set R2 := ⋃ i, Metric.ball ((1 + t) • c i) a₁
    set t_s : Set R2 := toMeasurable (volume.restrict Ω_t) s
    have ht_meas : MeasurableSet t_s := measurableSet_toMeasurable _ _
    have ht_zero : volume (t_s ∩ Ω_t) = 0 := by
      have h1 : (volume.restrict Ω_t) t_s = 0 := by
        rw [measure_toMeasurable]; exact hs
      rwa [Measure.restrict_apply ht_meas] at h1
    apply le_bot_iff.mp
    calc μ_t t s ≤ μ_t t t_s := measure_mono (subset_toMeasurable _ _)
      _ = ∑ k : Fin N, ((μ_part k).map (T_shift t k)) t_s := by
          unfold μ_t; rw [Measure.sum_apply _ ht_meas, tsum_fintype]
      _ = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hm_tk : Measurable (T_shift t k) := measurable_id.add measurable_const
          rw [Measure.map_apply hm_tk ht_meas]
          dsimp only [μ_part]
          rw [Measure.restrict_apply (hm_tk ht_meas)]
          apply hμ_vol
          have hpre : T_shift t k ⁻¹' t_s ∩ Metric.ball (c k) a₁ =
              T_shift t k ⁻¹' (t_s ∩ Metric.ball ((1 + t) • c k) a₁) := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, T_shift]
            have hsub : (x + t • c k) - (1 + t) • c k = x - c k := by
              rw [add_smul, one_smul]; abel
            rw [hsub]
          rw [hpre, (measurePreserving_add_right (volume : Measure R2) (t • c k)).measure_preimage_emb
            (MeasurableEquiv.addRight (t • c k)).measurableEmbedding]
          exact measure_mono_null (Set.inter_subset_inter_right t_s
            (Set.subset_iUnion (fun i => Metric.ball ((1 + t) • c i) a₁) k)) ht_zero
  -- PROVE unconditionally that μ puts strictly positive mass on at least two distinct disks i₀ ≠ j₀!
  have hsum_mass : ∑ k : Fin N, μ (Metric.ball (c k) a₁) = 1 := by
    have h1 : μ (⋃ i, Metric.ball (c i) a₁) = ∑ k : Fin N, μ (Metric.ball (c k) a₁) := by
      have hm := measure_iUnion (μ := μ) (ι := Fin N) hdisj
        (fun _ => Metric.isOpen_ball.measurableSet)
      rw [hm, tsum_fintype]
    have h2 : μ (⋃ i, Metric.ball (c i) a₁) = 1 := by
      have hcomp : μ (⋃ i, Metric.ball (c i) a₁)ᶜ = 0 := by
        apply hμ_abs
        rw [Measure.restrict_apply (MeasurableSet.iUnion fun _ : Fin N => Metric.isOpen_ball.measurableSet).compl,
          Set.compl_inter_self, measure_empty]
      have htot := measure_add_measure_compl (μ := μ) (s := ⋃ i, Metric.ball (c i) a₁)
        (MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet)
      rw [hcomp, add_zero, measure_univ] at htot
      exact htot
    rw [← h1, h2]
  obtain ⟨i₀, hi₀_pos⟩ : ∃ i₀ : Fin N, 0 < μ (Metric.ball (c i₀) a₁) := by
    by_contra hall; push_neg at hall
    have h0 : ∑ k : Fin N, μ (Metric.ball (c k) a₁) = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (hall k) bot_le
    rw [h0] at hsum_mass; exact zero_ne_one hsum_mass
  obtain ⟨j₀, hne, hj₀_pos⟩ : ∃ j₀ : Fin N, i₀ ≠ j₀ ∧ 0 < μ (Metric.ball (c j₀) a₁) := by
    by_contra hall; push_neg at hall
    -- If every j ≠ i₀ has μ(ball (c j) a₁) = 0, then μ ≪ volume.restrict (ball (c i₀) a₁)!
    have hμ_single : μ ≪ volume.restrict (Metric.ball (c i₀) a₁) := by
      intro s hs
      have hsplit_s : s ⊆ (s ∩ Metric.ball (c i₀) a₁) ∪ (⋃ k ∈ Finset.univ.erase i₀, Metric.ball (c k) a₁) ∪
          (⋃ i, Metric.ball (c i) a₁)ᶜ := by
        intro x hx
        by_cases hU : x ∈ ⋃ i, Metric.ball (c i) a₁
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hU
          by_cases hki : k = i₀
          · exact Or.inl (Or.inl ⟨hx, hki ▸ hk⟩)
          · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) hk))
        · exact Or.inr hU
      have h1 : μ (s ∩ Metric.ball (c i₀) a₁) = 0 := by
        apply hμ_vol
        have hvol0 : volume (s ∩ Metric.ball (c i₀) a₁) = 0 := by
          have htm : (volume.restrict (Metric.ball (c i₀) a₁)) (toMeasurable (volume.restrict (Metric.ball (c i₀) a₁)) s) = 0 := by
            rwa [measure_toMeasurable]
          rw [Measure.restrict_apply (measurableSet_toMeasurable _ _)] at htm
          exact measure_mono_null (Set.inter_subset_inter_left _ (subset_toMeasurable _ _)) htm
        exact hvol0
      have h2 : μ (⋃ k ∈ Finset.univ.erase i₀, Metric.ball (c k) a₁) = 0 := by
        apply le_bot_iff.mp
        calc μ (⋃ k ∈ Finset.univ.erase i₀, Metric.ball (c k) a₁)
            ≤ ∑ k ∈ Finset.univ.erase i₀, μ (Metric.ball (c k) a₁) := measure_biUnion_finset_le _ _
          _ = 0 := Finset.sum_eq_zero fun k hk =>
              le_antisymm (hall k (Finset.ne_of_mem_erase hk).symm) bot_le
      have h3 : μ (⋃ i, Metric.ball (c i) a₁)ᶜ = 0 := by
        apply hμ_abs
        rw [Measure.restrict_apply (MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet).compl,
          Set.compl_inter_self, measure_empty]
      exact measure_mono_null hsplit_s (measure_union_null (measure_union_null h1 h2) h3)
    -- Thomson on the single disk B(c i₀, a₁) gives π E / I(μ) ≤ 2 E a₁!
    have hthom_1 := thomson_lower_bound_K_varENN hE C hμ_single hI0_fin hI0_pos
    have hK_disk : K_varENN E (Metric.ball (c i₀) a₁) = ENNReal.ofReal (2 * E * a₁) := by
      have htr : Metric.ball (c i₀) a₁ = (fun y => y + c i₀) '' Metric.ball (0 : R2) a₁ := by
        ext x; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
        exact ⟨fun h => ⟨x - c i₀, by simpa using h, by abel⟩,
               fun ⟨y, hy, hyx⟩ => by rw [← hyx, add_sub_cancel_right]; simpa using hy⟩
      rw [htr, K_varENN_translate, (disk_solution R hE ha₁ 1).1]
    rw [hK_disk, ← hK0_eq, ← hK0_var] at hthom_1
    -- Isoperimetric lower bound on Ω = ⋃ i B(c i, a₁) gives K_varENN E Ω ≥ 2 E √N a₁ > 2 E a₁!
    have hvol_Ω : volume (⋃ i, Metric.ball (c i) a₁) = ENNReal.ofReal ((N : ℝ) * (Real.pi * a₁ ^ 2)) := by
      rw [measure_iUnion hdisj (fun _ => Metric.isOpen_ball.measurableSet), tsum_fintype]
      simp_rw [volume_ball_R2 _ ha₁.le]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hhp : 0 < volume (⋃ i, Metric.ball (c i) a₁) := by
      rw [hvol_Ω]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hhf : volume (⋃ i, Metric.ball (c i) a₁) < ⊤ := by
      rw [hvol_Ω]; exact ENNReal.ofReal_lt_top
    have hiso := (thm_4c_complete D R AL (fun i => Metric.ball (c i) a₁)
      (fun _ => Metric.isOpen_ball.measurableSet) (fun _ => Metric.isBounded_ball) hhp hhf).1
    have hvol_real : volume.real (⋃ i, Metric.ball (c i) a₁) = (N : ℝ) * (Real.pi * a₁ ^ 2) := by
      rw [measureReal_def, hvol_Ω, ENNReal.toReal_ofReal (by positivity)]
    rw [hvol_real] at hiso
    have hle_both : ENNReal.ofReal (2 * E * Real.sqrt ((N : ℝ) * (Real.pi * a₁ ^ 2) / Real.pi)) ≤
        ENNReal.ofReal (2 * E * a₁) := hiso.trans hthom_1
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_both
    have hsqrt_eq : Real.sqrt ((N : ℝ) * (Real.pi * a₁ ^ 2) / Real.pi) = Real.sqrt N * a₁ := by
      rw [show (N : ℝ) * (Real.pi * a₁ ^ 2) / Real.pi = (N : ℝ) * a₁ ^ 2 by
        field_simp [Real.pi_ne_zero], Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq ha₁.le]
    rw [hsqrt_eq] at hreal_le
    have hN_gt1 : (1 : ℝ) < Real.sqrt N := by
      have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt N := Real.sqrt_lt_sqrt zero_le_one this
    have h2Ea : 0 < 2 * E * a₁ := by positivity
    have hstrict_mul : 2 * E * a₁ < 2 * E * (Real.sqrt N * a₁) := by
      have := mul_lt_mul_of_pos_right hN_gt1 h2Ea
      linarith
    linarith
  have hmi₀_pos : 0 < μ_part i₀ (Metric.ball (c i₀) a₁) := by
    simpa [μ_part, Measure.restrict_apply Metric.isOpen_ball.measurableSet] using hi₀_pos
  have hmj₀_pos : 0 < μ_part j₀ (Metric.ball (c j₀) a₁) := by
    simpa [μ_part, Measure.restrict_apply Metric.isOpen_ball.measurableSet] using hj₀_pos
  have hmi₀_fin : μ_part i₀ (Metric.ball (c i₀) a₁) ≠ ⊤ := measure_ne_top _ _
  have hmj₀_fin : μ_part j₀ (Metric.ball (c j₀) a₁) ≠ ⊤ := measure_ne_top _ _
  obtain ⟨_, _, hdrop_I, hK_pos_thm⟩ := thm_2d_disk_array_energy_drop ha₁ hE c hsep μ_part i₀ j₀ hne
    hmi₀_pos hmi₀_fin hmj₀_pos hmj₀_fin (hI0_disk_eq.symm ▸ hI0_fin)
  -- Check K_arr(0) = π E / I(0) and K_arr(t) ≥ π E / I(t) via thomson_lower_bound_K_varENN!
  have hK0_arr : (K_varENN E (⋃ i, Metric.ball ((1 + (0 : ℝ)) • c i) a₁)).toReal =
      Real.pi * E / (diskArrayCoulombEnergy c a₁ μ_part 0).toReal := by
    simp only [add_zero, one_smul]
    rw [hK0_var, ENNReal.toReal_ofReal hK0_pos.le, hK0_eq, hI0_disk_eq]
  have hKt_arr : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 < (diskArrayCoulombEnergy c a₁ μ_part t).toReal ∧
      Real.pi * E / (diskArrayCoulombEnergy c a₁ μ_part t).toReal ≤
        (K_varENN E (⋃ i, Metric.ball ((1 + t) • c i) a₁)).toReal := by
    intro t ht ht1
    have hIt_fin : diskArrayCoulombEnergy c a₁ μ_part t < ⊤ :=
      lt_trans (hdrop_I t ht ht1).2 (hI0_disk_eq.symm ▸ hI0_fin)
    have hIt_pos : 0 < (diskArrayCoulombEnergy c a₁ μ_part t).toReal := by
      -- On the (i₀, j₀) block, ‖(x + t c i₀) - (y + t c j₀)‖⁻¹ is uniformly bounded below by M_b⁻¹ > 0.
      have hIt_ne0 : diskArrayCoulombEnergy c a₁ μ_part t ≠ 0 := by
        intro h0
        haveI := hμt_prob t
        have hpos_block : 0 < ∫⁻ x in Metric.ball (c i₀) a₁, ∫⁻ y in Metric.ball (c j₀) a₁,
            ENNReal.ofReal ((‖(x + t • c i₀) - (y + t • c j₀)‖)⁻¹) ∂(μ_part j₀) ∂(μ_part i₀) := by
          set M_b : ℝ := 2 * (‖c i₀ - c j₀‖ + 2 * a₁)
          have hMb_pos : 0 < M_b := by unfold M_b; have := hsep i₀ j₀ hne; positivity
          have hlb : ∀ x ∈ Metric.ball (c i₀) a₁, ∀ y ∈ Metric.ball (c j₀) a₁,
              ENNReal.ofReal (M_b⁻¹) ≤ ENNReal.ofReal ((‖(x + t • c i₀) - (y + t • c j₀)‖)⁻¹) := by
            intro x hx y hy
            have hx' : ‖x - c i₀‖ < a₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
            have hy' : ‖y - c j₀‖ < a₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
            have hpos_d : 0 < ‖(x + t • c i₀) - (y + t • c j₀)‖ :=
              lt_trans (disk_array_radial_shift_interdisk_pos ha₁ (hsep i₀ j₀ hne) hx hy).2.1
                ((disk_array_radial_shift_interdisk_pos ha₁ (hsep i₀ j₀ hne) hx hy).2.2.1 t ht)
            have hle_d : ‖(x + t • c i₀) - (y + t • c j₀)‖ ≤ M_b := by
              have hrew : (x + t • c i₀) - (y + t • c j₀) =
                  ((1 + t) • (c i₀ - c j₀)) + ((x - c i₀) - (y - c j₀)) := by
                rw [add_smul, one_smul, smul_sub]; abel
              rw [hrew]
              calc ‖(1 + t) • (c i₀ - c j₀) + ((x - c i₀) - (y - c j₀))‖
                  ≤ ‖(1 + t) • (c i₀ - c j₀)‖ + ‖(x - c i₀) - (y - c j₀)‖ := norm_add_le _ _
                _ ≤ (1 + t) * ‖c i₀ - c j₀‖ + (‖x - c i₀‖ + ‖y - c j₀‖) := by
                    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
                    exact add_le_add le_rfl (norm_sub_le _ _)
                _ ≤ M_b := by unfold M_b; nlinarith [norm_nonneg (c i₀ - c j₀)]
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ hpos_d hle_d)
          have hge : ENNReal.ofReal (M_b⁻¹) * μ_part j₀ (Metric.ball (c j₀) a₁) *
              μ_part i₀ (Metric.ball (c i₀) a₁) ≤
              ∫⁻ x in Metric.ball (c i₀) a₁, ∫⁻ y in Metric.ball (c j₀) a₁,
                ENNReal.ofReal ((‖(x + t • c i₀) - (y + t • c j₀)‖)⁻¹) ∂(μ_part j₀) ∂(μ_part i₀) := by
            calc ENNReal.ofReal (M_b⁻¹) * μ_part j₀ (Metric.ball (c j₀) a₁) *
                  μ_part i₀ (Metric.ball (c i₀) a₁)
                = ∫⁻ _x in Metric.ball (c i₀) a₁,
                    (∫⁻ _y in Metric.ball (c j₀) a₁, ENNReal.ofReal (M_b⁻¹) ∂(μ_part j₀)) ∂(μ_part i₀) := by
                  rw [setLIntegral_const, setLIntegral_const]
              _ ≤ ∫⁻ x in Metric.ball (c i₀) a₁, ∫⁻ y in Metric.ball (c j₀) a₁,
                    ENNReal.ofReal ((‖(x + t • c i₀) - (y + t • c j₀)‖)⁻¹) ∂(μ_part j₀) ∂(μ_part i₀) := by
                  refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (Eventually.of_forall fun x hx => ?_)
                  refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (Eventually.of_forall fun y hy => ?_)
                  exact hlb x hx y hy
          have hpos_lhs : 0 < ENNReal.ofReal (M_b⁻¹) * μ_part j₀ (Metric.ball (c j₀) a₁) *
              μ_part i₀ (Metric.ball (c i₀) a₁) :=
            ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hmj₀_pos.ne').ne' hmi₀_pos.ne'
          exact lt_of_lt_of_le hpos_lhs hge
        have hle_tot : (∫⁻ x in Metric.ball (c i₀) a₁, ∫⁻ y in Metric.ball (c j₀) a₁,
              ENNReal.ofReal ((‖(x + t • c i₀) - (y + t • c j₀)‖)⁻¹) ∂(μ_part j₀) ∂(μ_part i₀)) ≤
            diskArrayCoulombEnergy c a₁ μ_part t := by
          unfold diskArrayCoulombEnergy
          calc _ ≤ ∑ j : Fin N, ∫⁻ x in Metric.ball (c i₀) a₁, ∫⁻ y in Metric.ball (c j) a₁,
                  ENNReal.ofReal ((‖(x + t • c i₀) - (y + t • c j)‖)⁻¹) ∂(μ_part j) ∂(μ_part i₀) :=
                Finset.single_le_sum (f := fun j => ∫⁻ x in Metric.ball (c i₀) a₁, ∫⁻ y in Metric.ball (c j) a₁,
                  ENNReal.ofReal ((‖(x + t • c i₀) - (y + t • c j)‖)⁻¹) ∂(μ_part j) ∂(μ_part i₀))
                  (fun _ _ => bot_le) (Finset.mem_univ j₀)
            _ ≤ ∑ i : Fin N, ∑ j : Fin N, ∫⁻ x in Metric.ball (c i) a₁, ∫⁻ y in Metric.ball (c j) a₁,
                  ENNReal.ofReal ((‖(x + t • c i) - (y + t • c j)‖)⁻¹) ∂(μ_part j) ∂(μ_part i) :=
                Finset.single_le_sum (f := fun i => ∑ j : Fin N, ∫⁻ x in Metric.ball (c i) a₁, ∫⁻ y in Metric.ball (c j) a₁,
                  ENNReal.ofReal ((‖(x + t • c i) - (y + t • c j)‖)⁻¹) ∂(μ_part j) ∂(μ_part i))
                  (fun _ _ => bot_le) (Finset.mem_univ i₀)
        rw [h0] at hle_tot
        exact (lt_of_lt_of_le hpos_block hle_tot).false
      exact ENNReal.toReal_pos hIt_ne0 hIt_fin.ne
    refine ⟨hIt_pos, ?_⟩
    haveI := hμt_prob t
    have hthom := thomson_lower_bound_K_varENN hE C (hμt_abs t)
      (by rwa [hE_eq t ht.le]) (by rwa [hE_eq t ht.le])
    rw [hE_eq t ht.le] at hthom
    have hbdd_t : Bornology.IsBounded (⋃ i, Metric.ball ((1 + t) • c i) a₁) :=
      Bornology.isBounded_iUnion.mpr fun _ => Metric.isBounded_ball
    have hK_ne_top : K_varENN E (⋃ i, Metric.ball ((1 + t) • c i) a₁) ≠ ⊤ :=
      K_varENN_ne_top_of_isBounded hE hbdd_t
    have hreal := ENNReal.toReal_mono hK_ne_top hthom
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hK'_pos : 0 < K' := (hK_pos_thm _ K' (hI0_disk_eq.symm ▸ hI0_pos) hK0_arr hKt_arr hderiv).1
  refine ⟨hK'_pos, fun μB normal G_loc hHad hnorm0 hG_unif => ?_⟩
  have hK'0 : K' = 0 := by
    rw [hHad]
    have hzero : ∀ k : Fin N, ∫ s : B, G_loc k s • normal k s ∂(μB k) = 0 := fun k => by
      simp_rw [hG_unif k, integral_smul, hnorm0 k, smul_zero]
    simp_rw [hzero, inner_zero_right, Finset.sum_const_zero, mul_zero]
  linarith

end Paper
end AdhesionContactLaw
