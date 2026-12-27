-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.HdotHalf
public import AdhesionContactLaw.Paper.OpenTrace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

theorem memLp2_of_memLp4_restrict {Ω : Set R2} (hf : volume Ω < ⊤)
    {f : R2 → ℝ} (h4 : MemLp f 4 volume) :
    MemLp f 2 (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  exact (h4.restrict Ω).mono_exponent (by norm_num)

theorem eLpNorm2_le_eLpNorm4_restrict {Ω : Set R2} (hf : volume Ω < ⊤)
    {f : R2 → ℝ} (h4 : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNorm f 2 (volume.restrict Ω) ≤
      (volume Ω) ^ ((1 : ℝ) / 2 - 1 / 4) * eLpNorm f 4 (volume.restrict Ω) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Ω)
    (p := 2) (q := 4) (by norm_num) h4
  simpa [Measure.restrict_apply_univ, mul_comm] using h

/-- Continuous linear restriction map $\dot{H}^{1/2}(\mathbb{R}^2) \to L^2(\Omega)$
for any finite-measure set $\Omega \subset \mathbb{R}^2$, given the critical fractional
Sobolev embedding `FractionalSobolevData`. -/
noncomputable def HdotHalf.restrictLp2CLM {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤) :
    HdotHalf →L[ℝ] Lp ℝ 2 (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  refine LinearMap.mkContinuous
    { toFun := fun u =>
        (memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 u))).toLp
          ((HdotHalf.toLp4 u : R2 → ℝ))
      map_add' := fun u v => by
        apply Lp.ext
        have h1 := MemLp.coeFn_toLp (memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 (u + v))))
        have h2 := MemLp.coeFn_toLp (memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 u)))
        have h3 := MemLp.coeFn_toLp (memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 v)))
        have h4 := Lp.coeFn_add
          ((memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 u))).toLp (HdotHalf.toLp4 u : R2 → ℝ))
          ((memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 v))).toLp (HdotHalf.toLp4 v : R2 → ℝ))
        have h5 : ((HdotHalf.toLp4 (u + v) : R2 → ℝ)) =ᵐ[volume.restrict Ω]
            ((HdotHalf.toLp4 u : R2 → ℝ) + (HdotHalf.toLp4 v : R2 → ℝ)) :=
          ae_restrict_of_ae (HdotHalf.toLp4_add u v ▸ Lp.coeFn_add (HdotHalf.toLp4 u) (HdotHalf.toLp4 v))
        filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
        simp only [Pi.add_apply] at hx4 hx5 ⊢
        rw [hx1, hx4, hx2, hx3, hx5]
      map_smul' := fun c u => by
        apply Lp.ext
        have h1 := MemLp.coeFn_toLp (memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 (c • u))))
        have h2 := MemLp.coeFn_toLp (memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 u)))
        have h3 := Lp.coeFn_smul c
          ((memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 u))).toLp (HdotHalf.toLp4 u : R2 → ℝ))
        have h4 : ((HdotHalf.toLp4 (c • u) : R2 → ℝ)) =ᵐ[volume.restrict Ω]
            (c • (HdotHalf.toLp4 u : R2 → ℝ)) :=
          ae_restrict_of_ae (HdotHalf.toLp4_smul c u ▸ Lp.coeFn_smul c (HdotHalf.toLp4 u))
        filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hx3 hx4 ⊢
        rw [hx1, hx3, hx2, hx4] }
    (((volume Ω) ^ ((1 : ℝ) / 4)).toReal * Real.sqrt (4 * Real.pi * D.C_DL))
    (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      have h4le : eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 4 (volume.restrict Ω) ≤
          eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 4 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have hstep : eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 2 (volume.restrict Ω) ≤
          (volume Ω) ^ ((1 : ℝ) / 2 - 1 / 4) * eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 4 volume :=
        (eLpNorm2_le_eLpNorm4_restrict hf (Lp.aestronglyMeasurable (HdotHalf.toLp4 u)).restrict).trans
          (by gcongr)
      have hsub : ((1 : ℝ) / 2 - 1 / 4) = 1 / 4 := by norm_num
      rw [hsub] at hstep
      have hfin1 : (volume Ω) ^ ((1 : ℝ) / 4) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf.ne
      have hfin2 : eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 4 volume ≠ ⊤ :=
        (Lp.memLp (HdotHalf.toLp4 u)).eLpNorm_ne_top
      have htoReal : (eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 2 (volume.restrict Ω)).toReal ≤
          ((volume Ω) ^ ((1 : ℝ) / 4)).toReal * ‖HdotHalf.toLp4 u‖ := by
        calc (eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 2 (volume.restrict Ω)).toReal
            ≤ ((volume Ω) ^ ((1 : ℝ) / 4) * eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 4 volume).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1 hfin2) hstep
          _ = ((volume Ω) ^ ((1 : ℝ) / 4)).toReal * ‖HdotHalf.toLp4 u‖ := by
              rw [ENNReal.toReal_mul, Lp.norm_def]
      have hsob := HdotHalf.norm_toLp4_le D u
      calc (eLpNorm ((HdotHalf.toLp4 u : R2 → ℝ)) 2 (volume.restrict Ω)).toReal
          ≤ ((volume Ω) ^ ((1 : ℝ) / 4)).toReal * ‖HdotHalf.toLp4 u‖ := htoReal
        _ ≤ ((volume Ω) ^ ((1 : ℝ) / 4)).toReal * (Real.sqrt (4 * Real.pi * D.C_DL) * ‖u‖) :=
            mul_le_mul_of_nonneg_left hsob ENNReal.toReal_nonneg
        _ = ((volume Ω) ^ ((1 : ℝ) / 4)).toReal * Real.sqrt (4 * Real.pi * D.C_DL) * ‖u‖ := by
            ring)

theorem HdotHalf.restrictLp2CLM_coeFn {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤) (u : HdotHalf) :
    (HdotHalf.restrictLp2CLM D hf u : R2 → ℝ) =ᵐ[volume.restrict Ω] (HdotHalf.toLp4 u : R2 → ℝ) := by
  unfold HdotHalf.restrictLp2CLM
  exact MemLp.coeFn_toLp (memLp2_of_memLp4_restrict hf (Lp.memLp (HdotHalf.toLp4 u)))

/-- `unrestrictedEnergy` depends only on the a.e. equivalence class of `h` on `Ω`. -/
theorem unrestrictedEnergy_congr_ae (E : ℝ) {Ω : Set R2} {h₁ h₂ : R2 → ℝ}
    (heq : h₁ =ᵐ[volume.restrict Ω] h₂) :
    unrestrictedEnergy E Ω h₁ = unrestrictedEnergy E Ω h₂ := by
  unfold unrestrictedEnergy
  refine iInf_congr fun d => iInf_congr fun v => iInf_congr fun hv => ?_
  have hiff : (∀ᵐ x ∂volume.restrict Ω, v x = d - h₁ x) ↔
      (∀ᵐ x ∂volume.restrict Ω, v x = d - h₂ x) := by
    constructor <;> intro ht
    · filter_upwards [ht, heq] with x hx h12; rw [hx, h12]
    · filter_upwards [ht, heq] with x hx h12; rw [hx, h12]
  simp only [hiff]

/-- **Lower semicontinuity of `unrestrictedEnergy` on $L^2(\Omega)$:**
Every sublevel set `{f ∈ L²(Ω) | unrestrictedEnergy E Ω f ≤ c}` is closed in $L^2(\Omega)$,
proved via Banach–Alaoglu (`WeakDual.isCompact_closedBall`) in the complete Hilbert space
`HdotHalf` and weak continuity of `restrictLp2CLM`. -/
theorem lowerSemicontinuous_unrestrictedEnergy {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    LowerSemicontinuous (fun f : Lp ℝ 2 (volume.restrict Ω) =>
      unrestrictedEnergy E Ω (f : R2 → ℝ)) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  haveI : CompleteSpace HdotHalf := HdotHalf.completeSpace_HdotHalf D
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · simp [Set.preimage]
  set M : ℝ := c.toReal with hM_def
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hc_eq : c = ENNReal.ofReal M := (ENNReal.ofReal_toReal hc_top).symm
  rw [← isSeqClosed_iff_isClosed]
  intro f_seq f hf_mem hf_tendsto
  change unrestrictedEnergy E Ω (f : R2 → ℝ) ≤ c
  -- For each n, extract d_n : ℝ and v_n : HdotHalf with trace d_n - f_seq n and energy ≤ M + 1/(n+1)
  have hex : ∀ n : ℕ, ∃ (d : ℝ) (v : HdotHalf),
      (HdotHalf.restrictLp2CLM D hf v : R2 → ℝ) =ᵐ[volume.restrict Ω]
        (fun x => d - (f_seq n : R2 → ℝ) x) ∧
      (E / 4) * ‖v‖ ^ 2 ≤ M + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : unrestrictedEnergy E Ω (f_seq n : R2 → ℝ) <
        ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) := by
      have hle : unrestrictedEnergy E Ω (f_seq n : R2 → ℝ) ≤ ENNReal.ofReal M :=
        hc_eq ▸ hf_mem n
      exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    unfold unrestrictedEnergy at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨d, g, hg, ht, hU⟩ := hlt
    obtain ⟨v, hv⟩ := HdotHalf.exists_HdotHalf_of_func hg.1 hg.2.1 hg.2.2
    refine ⟨d, v, ?_, ?_⟩
    · filter_upwards [HdotHalf.restrictLp2CLM_coeFn D hf v,
        ae_restrict_of_ae hv, ht] with x h1 h2 h3
      rw [h1, h2, h3]
    · have hU_eq : U_elENN E g = ENNReal.ofReal ((E / 4) * ‖v‖ ^ 2) := by
        have hfin : U_elENN E g ≠ ⊤ := Galin.finite_elastic hg E
        rw [← ENNReal.ofReal_toReal hfin]
        congr 1
        exact HdotHalf.U_el_eq_of_ae_toLp4 hE.le hv.symm
      rw [hU_eq] at hU
      exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hU)
  choose d_seq v_seq hv_trace hv_energy using hex
  -- Uniform norm bound on v_seq
  set R : ℝ := Real.sqrt ((4 / E) * (M + 1))
  have hv_norm : ∀ n : ℕ, ‖v_seq n‖ ≤ R := by
    intro n
    have h1 : ‖v_seq n‖ ^ 2 ≤ (4 / E) * (M + 1) := by
      have hle1 : M + 1 / ((n : ℝ) + 1) ≤ M + 1 := by
        have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have h2 := (hv_energy n).trans hle1
      have : (4 / E) * ((E / 4) * ‖v_seq n‖ ^ 2) ≤ (4 / E) * (M + 1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hcancel : (4 / E) * ((E / 4) * ‖v_seq n‖ ^ 2) = ‖v_seq n‖ ^ 2 := by
        field_simp [hE.ne']
      linarith
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr h1
  -- Embed v_seq into WeakDual ℝ HdotHalf via Riesz isomorphism
  let toW : HdotHalf → WeakDual ℝ HdotHalf := fun u =>
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ HdotHalf u)
  let L_seq : ℕ → WeakDual ℝ HdotHalf := fun n => toW (v_seq n)
  let ballW : Set (WeakDual ℝ HdotHalf) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ HdotHalf) R
  have hmem_ball : ∀ n : ℕ, L_seq n ∈ ballW := by
    intro n
    simp only [ballW, Set.mem_preimage, Metric.mem_closedBall, L_seq, toW,
      LinearEquiv.apply_symm_apply]
    have hdist : dist ((InnerProductSpace.toDual ℝ HdotHalf) (v_seq n)) 0 =
        ‖(InnerProductSpace.toDual ℝ HdotHalf) (v_seq n)‖ := dist_zero_right _
    rw [hdist, LinearIsometryEquiv.norm_map]
    exact hv_norm n
  -- Apply Banach-Alaoglu via an ultrafilter refining atTop
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hcomp : IsCompact ballW := WeakDual.isCompact_closedBall 0 R
  have hmem_map : (𝒰.map L_seq : Filter (WeakDual ℝ HdotHalf)) ≤ Filter.principal ballW :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' hmem_ball))
  obtain ⟨L, _, h𝒰_tendsto⟩ := hcomp.ultrafilter_le_nhds (𝒰.map L_seq) hmem_map
  have hL_tendsto : Tendsto L_seq (𝒰 : Filter ℕ) (𝓝 L) := h𝒰_tendsto
  -- Recover v ∈ HdotHalf from L by Riesz representation
  let v : HdotHalf := (InnerProductSpace.toDual ℝ HdotHalf).symm (WeakDual.toStrongDual L)
  have hweak_inner : ∀ y : HdotHalf,
      Tendsto (fun n => inner ℝ (v_seq n) y) (𝒰 : Filter ℕ) (𝓝 (inner ℝ v y)) := by
    intro y
    have heval : Continuous (fun φ : WeakDual ℝ HdotHalf => φ y) :=
      WeakDual.eval_continuous y
    have ht := (heval.tendsto L).comp hL_tendsto
    refine ht.congr' (Eventually.of_forall fun n => ?_) |>.trans_eq ?_
    · change (InnerProductSpace.toDual ℝ HdotHalf (v_seq n)) y = inner ℝ (v_seq n) y
      exact InnerProductSpace.toDual_apply_apply
    · congr 1
      change (WeakDual.toStrongDual L) y = inner ℝ v y
      rw [show WeakDual.toStrongDual L = InnerProductSpace.toDual ℝ HdotHalf v from
        ((InnerProductSpace.toDual ℝ HdotHalf).apply_symm_apply _).symm]
      exact InnerProductSpace.toDual_apply_apply
  -- Step 1: Norm bound (E/4) * ‖v‖^2 ≤ M
  have hv_bound : (E / 4) * ‖v‖ ^ 2 ≤ M := by
    have hnorm_le : ∀ ε : ℝ, 0 < ε → ‖v‖ ^ 2 ≤ (4 / E) * (M + ε) := by
      intro ε hε
      have hev : ∀ᶠ n in atTop, ‖v_seq n‖ ≤ Real.sqrt ((4 / E) * (M + ε)) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hinv : 1 / ((n : ℝ) + 1) ≤ ε := by
          have hn1 : 1 / ε < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          rw [div_le_iff₀ (by positivity)]
          have : 1 < ε * ((n : ℝ) + 1) := ((div_lt_iff₀ hε).mp hn1).trans_eq (mul_comm _ _)
          linarith
        have h2 : (E / 4) * ‖v_seq n‖ ^ 2 ≤ M + ε := (hv_energy n).trans (by linarith)
        have hsq : ‖v_seq n‖ ^ 2 ≤ (4 / E) * (M + ε) := by
          have : (4 / E) * ((E / 4) * ‖v_seq n‖ ^ 2) ≤ (4 / E) * (M + ε) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have hcancel : (4 / E) * ((E / 4) * ‖v_seq n‖ ^ 2) = ‖v_seq n‖ ^ 2 := by
            field_simp [hE.ne']
          linarith
        exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
      have hinner_le : inner ℝ v v ≤ Real.sqrt ((4 / E) * (M + ε)) * ‖v‖ := by
        apply le_of_tendsto (hweak_inner v)
        filter_upwards [h𝒰_le hev] with n hn
        calc inner ℝ (v_seq n) v ≤ |inner ℝ (v_seq n) v| := le_abs_self _
          _ ≤ ‖v_seq n‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ Real.sqrt ((4 / E) * (M + ε)) * ‖v‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      rw [real_inner_self_eq_norm_sq] at hinner_le
      by_cases hv0 : ‖v‖ = 0
      · rw [hv0, zero_pow (by decide)]; positivity
      · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
        have h1 : ‖v‖ ≤ Real.sqrt ((4 / E) * (M + ε)) := by nlinarith
        have h2 := sq_le_sq' (by linarith [Real.sqrt_nonneg ((4 / E) * (M + ε))]) h1
        rwa [Real.sq_sqrt (by positivity)] at h2
    have hsq_le : ‖v‖ ^ 2 ≤ (4 / E) * M := by
      by_contra hlt
      push Not at hlt
      set ε := (E / 8) * (‖v‖ ^ 2 - (4 / E) * M)
      have hε : 0 < ε := by positivity
      have hbad := hnorm_le ε hε
      have : (4 / E) * (M + ε) = (4 / E) * M + (‖v‖ ^ 2 - (4 / E) * M) / 2 := by
        unfold ε; field_simp [hE.ne']; ring
      linarith
    have : (E / 4) * ‖v‖ ^ 2 ≤ (E / 4) * ((4 / E) * M) :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have hcancel : (E / 4) * ((4 / E) * M) = M := by field_simp [hE.ne']
    linarith
  -- Step 2: Weak convergence of T (v_seq n) → T v in L²(Ω) along 𝒰
  let T := HdotHalf.restrictLp2CLM D hf
  have hT_weak : ∀ ψ : Lp ℝ 2 (volume.restrict Ω),
      Tendsto (fun n => inner ℝ (T (v_seq n)) ψ) (𝒰 : Filter ℕ) (𝓝 (inner ℝ (T v) ψ)) := by
    intro ψ
    let φ : StrongDual ℝ HdotHalf := (InnerProductSpace.toDual ℝ _ ψ).comp T
    let y : HdotHalf := (InnerProductSpace.toDual ℝ HdotHalf).symm φ
    have heq : ∀ u : HdotHalf, inner ℝ (T u) ψ = inner ℝ u y := by
      intro u
      rw [← real_inner_comm (T u) ψ, ← real_inner_comm u y]
      have h1 : inner ℝ ψ (T u) = (InnerProductSpace.toDual ℝ _ ψ) (T u) :=
        InnerProductSpace.toDual_apply_apply.symm
      have h2 : inner ℝ y u = (InnerProductSpace.toDual ℝ HdotHalf y) u :=
        InnerProductSpace.toDual_apply_apply.symm
      rw [h1, h2]
      simp [y, φ]
    simp_rw [heq]
    exact hweak_inner y
  -- Step 3: Constant 1 on Ω in L²(Ω)
  have h1_memLp : MemLp (fun _ : R2 => (1 : ℝ)) 2 (volume.restrict Ω) := memLp_const 1
  let oneLp : Lp ℝ 2 (volume.restrict Ω) := h1_memLp.toLp (fun _ => 1)
  have hone_norm_sq : inner ℝ oneLp oneLp = volume.real Ω := by
    rw [L2.inner_def]
    calc ∫ x in Ω, (oneLp : R2 → ℝ) x * (oneLp : R2 → ℝ) x
        = ∫ x in Ω, (1 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [MemLp.coeFn_toLp h1_memLp] with x hx
          change (h1_memLp.toLp (fun _ => 1) : R2 → ℝ) x * (h1_memLp.toLp (fun _ => 1) : R2 → ℝ) x = 1
          rw [hx]; ring
      _ = volume.real Ω := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hA_pos : 0 < volume.real Ω := ENNReal.toReal_pos hp.ne' hf.ne
  -- Relation T (v_seq n) = d_seq n • oneLp - f_seq n in L²(Ω)
  have hT_eq : ∀ n : ℕ, T (v_seq n) = d_seq n • oneLp - f_seq n := by
    intro n
    apply Lp.ext
    filter_upwards [hv_trace n, Lp.coeFn_sub (d_seq n • oneLp) (f_seq n),
      Lp.coeFn_smul (d_seq n) oneLp, MemLp.coeFn_toLp h1_memLp] with x htr hsub hsmul h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, oneLp] at hsub hsmul h1 ⊢
    rw [htr, hsub, hsmul, h1, mul_one]
  -- Deduce convergence of d_seq along 𝒰
  let d : ℝ := (inner ℝ (T v) oneLp + inner ℝ f oneLp) / volume.real Ω
  have hf_𝒰 : Tendsto f_seq (𝒰 : Filter ℕ) (𝓝 f) := hf_tendsto.mono_left h𝒰_le
  have hd_tendsto : Tendsto d_seq (𝒰 : Filter ℕ) (𝓝 d) := by
    have hnum : Tendsto (fun n => inner ℝ (T (v_seq n)) oneLp + inner ℝ (f_seq n) oneLp)
        (𝒰 : Filter ℕ) (𝓝 (inner ℝ (T v) oneLp + inner ℝ f oneLp)) :=
      (hT_weak oneLp).add (((Continuous.inner continuous_id continuous_const).tendsto f).comp hf_𝒰)
    have hdiv := hnum.div_const (volume.real Ω)
    refine hdiv.congr fun n => ?_
    rw [hT_eq n, inner_sub_left, inner_smul_left]
    simp only [conj_trivial, hone_norm_sq]
    field_simp [hA_pos.ne']
    ring
  -- Identify T v = d • oneLp - f by testing against every ψ ∈ L²(Ω)
  have hT_lim : T v = d • oneLp - f := by
    have horth : ∀ ψ : Lp ℝ 2 (volume.restrict Ω), inner ℝ (T v - (d • oneLp - f)) ψ = 0 := by
      intro ψ
      have ht1 : Tendsto (fun n => inner ℝ (T (v_seq n)) ψ) (𝒰 : Filter ℕ) (𝓝 (inner ℝ (T v) ψ)) :=
        hT_weak ψ
      have ht2 : Tendsto (fun n => inner ℝ (T (v_seq n)) ψ) (𝒰 : Filter ℕ)
          (𝓝 (inner ℝ (d • oneLp - f) ψ)) := by
        have hstep : Tendsto (fun n => d_seq n * inner ℝ oneLp ψ - inner ℝ (f_seq n) ψ)
            (𝒰 : Filter ℕ) (𝓝 (d * inner ℝ oneLp ψ - inner ℝ f ψ)) :=
          (hd_tendsto.mul_const _).sub
            (((Continuous.inner continuous_id continuous_const).tendsto f).comp hf_𝒰)
        refine (hstep.congr fun n => ?_).trans_eq ?_
        · rw [hT_eq n, inner_sub_left, inner_smul_left]; simp
        · rw [inner_sub_left, inner_smul_left]; simp
      have heq := tendsto_nhds_unique ht1 ht2
      rw [inner_sub_left, heq, sub_self]
    have h0 := horth (T v - (d • oneLp - f))
    rw [real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  -- Step 4: Conclude unrestrictedEnergy E Ω f ≤ U_elENN E (reprFunc v) ≤ c
  let u := HdotHalf.reprFunc v
  have hu_field : FiniteField u :=
    ⟨HdotHalf.reprFunc_measurable v, HdotHalf.reprFunc_memLp v,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable v)
        (HdotHalf.reprFunc_ae_eq v)⟩
  have hu_trace : ∀ᵐ x ∂volume.restrict Ω, u x = d - (f : R2 → ℝ) x := by
    have hTv := HdotHalf.restrictLp2CLM_coeFn D hf v
    rw [hT_lim] at hTv
    filter_upwards [ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq v), hTv,
      Lp.coeFn_sub (d • oneLp) f, Lp.coeFn_smul d oneLp, MemLp.coeFn_toLp h1_memLp]
      with x h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, oneLp, u] at h3 h4 h5 ⊢
    rw [h1, ← h2, h3, h4, h5, mul_one]
  have hU_le : U_elENN E u ≤ c := by
    have hfin : U_elENN E u ≠ ⊤ := Galin.finite_elastic hu_field E
    rw [← ENNReal.ofReal_toReal hfin, hc_eq]
    apply ENNReal.ofReal_le_ofReal
    have hval := HdotHalf.U_el_eq_of_ae_toLp4 hE.le (HdotHalf.reprFunc_ae_eq v)
    exact hval.le.trans hv_bound
  unfold unrestrictedEnergy
  exact le_trans (iInf_le_of_le d (iInf_le_of_le u (iInf_le_of_le hu_field (iInf_le _ hu_trace)))) hU_le

/-- Separability of $L^2(\Omega)$ for any finite-measure set $\Omega \subset \mathbb{R}^2$,
via compactly supported continuous approximations on closed balls $\overline{B(0, N)}$. -/
theorem separableSpace_Lp2_restrict {Ω : Set R2} (hf : volume Ω < ⊤) :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume.restrict Ω)) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have hK_sep : ∀ N : ℕ, ∃ s : Set (Lp ℝ 2 (volume.restrict Ω)), s.Countable ∧
      ∀ g : R2 → ℝ, Continuous g → HasCompactSupport g →
        tsupport g ⊆ Metric.closedBall (0 : R2) (N : ℝ) →
        ∀ ε : ℝ, 0 < ε → ∃ y ∈ s,
          eLpNorm (fun x => g x - (y : R2 → ℝ) x) 2 (volume.restrict Ω) < ENNReal.ofReal ε := by
    intro N
    let K : Set R2 := Metric.closedBall (0 : R2) (N : ℝ)
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : R2) (N : ℝ))
    haveI : TopologicalSpace.SeparableSpace C(K, ℝ) := inferInstance
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(K, ℝ)
    let ext : C(K, ℝ) → R2 → ℝ := fun φ x => if hx : x ∈ K then φ ⟨x, hx⟩ else 0
    have hext_memLp : ∀ φ : C(K, ℝ), MemLp (ext φ) 2 (volume.restrict Ω) := by
      intro φ
      have hmeas : Measurable (ext φ) := by
        refine measurable_of_isOpen fun U hU => ?_
        have hopenK : IsOpen (φ ⁻¹' U) := hU.preimage φ.continuous
        obtain ⟨V, hV_open, hVK⟩ := isOpen_induced_iff.mp hopenK
        have hpre : ext φ ⁻¹' U = (V ∩ K) ∪ (if (0 : ℝ) ∈ U then Kᶜ else ∅) := by
          ext x
          by_cases hx : x ∈ K
          · have h1 : ext φ x = φ ⟨x, hx⟩ := dite_eq_left hx
            have hmem : x ∈ V ↔ φ ⟨x, hx⟩ ∈ U := by
              have := Set.ext_iff.mp hVK ⟨x, hx⟩
              simpa using this
            simp only [Set.mem_preimage, h1, Set.mem_union, Set.mem_inter_iff]
            constructor
            · intro hU'; exact Or.inl ⟨hmem.mpr hU', hx⟩
            · rintro (⟨hV, _⟩ | hbad)
              · exact hmem.mp hV
              · by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0, hx] at hbad
          · have h1 : ext φ x = 0 := dite_eq_right hx
            by_cases h0 : (0 : ℝ) ∈ U <;> simp [h1, hx, h0]
        rw [hpre]
        refine (hV_open.measurableSet.inter Metric.isClosed_closedBall.measurableSet).union ?_
        split_ifs
        · exact Metric.isClosed_closedBall.measurableSet.compl
        · exact MeasurableSet.empty
      have hbdd : ∀ x : R2, ‖ext φ x‖ ≤ ‖φ‖ := by
        intro x
        by_cases hx : x ∈ K
        · rw [show ext φ x = φ ⟨x, hx⟩ from dite_eq_left hx]
          exact ContinuousMap.norm_coe_le_norm φ ⟨x, hx⟩
        · rw [show ext φ x = 0 from dite_eq_right hx, norm_zero]
          exact norm_nonneg φ
      exact MemLp.of_bound hmeas.aestronglyMeasurable ‖φ‖ (Eventually.of_forall hbdd)
    let ι : C(K, ℝ) → Lp ℝ 2 (volume.restrict Ω) := fun φ => (hext_memLp φ).toLp (ext φ)
    refine ⟨ι '' D, hD_count.image ι, ?_⟩
    intro g hg _ htsup ε hε
    let gK : C(K, ℝ) := ⟨fun x => g x.1, hg.comp continuous_subtypeVal⟩
    set Cvol : ℝ := ((volume Ω) ^ ((1 : ℝ) / 2)).toReal + 1
    have hCpos : 0 < Cvol := by positivity
    obtain ⟨φ, hφD, hφdist⟩ := Metric.mem_closure_iff.mp (hD_dense gK) (ε / Cvol) (div_pos hε hCpos)
    refine ⟨ι φ, ⟨φ, hφD, rfl⟩, ?_⟩
    have hpt : ∀ x : R2, ‖g x - ext φ x‖ ≤ dist gK φ := by
      intro x
      by_cases hx : x ∈ K
      · simp only [ext, dif_pos hx]
        rw [dist_eq_norm]
        exact ContinuousMap.norm_coe_le_norm (gK - φ) ⟨x, hx⟩
      · have hgx : g x = 0 := by
          by_contra hne
          exact hx (htsup (subset_tsupport g hne))
        simp only [ext, dif_neg hx, hgx, sub_zero, norm_zero]
        exact dist_nonneg
    have hsub_ae : (fun x => g x - (ι φ : R2 → ℝ) x) =ᵐ[volume.restrict Ω] (fun x => g x - ext φ x) := by
      filter_upwards [MemLp.coeFn_toLp (hext_memLp φ)] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hsub_ae]
    have hbound : eLpNorm (fun x => g x - ext φ x) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal (dist gK φ) * (volume Ω) ^ ((1 : ℝ) / 2) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),
        eLpNorm'_eq_lintegral_eNorm]
      · simp only [ENNReal.toReal_ofNat]
        have hlint : ∫⁻ x in Ω, ‖g x - ext φ x‖ₑ ^ (2 : ℝ) ≤
            (ENNReal.ofReal (dist gK φ)) ^ (2 : ℝ) * volume Ω := by
          calc ∫⁻ x in Ω, ‖g x - ext φ x‖ₑ ^ (2 : ℝ)
              ≤ ∫⁻ _ in Ω, (ENNReal.ofReal (dist gK φ)) ^ (2 : ℝ) := by
                apply lintegral_mono fun x => ?_
                apply ENNReal.rpow_le_rpow _ (by norm_num)
                rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
                exact ENNReal.ofReal_le_ofReal (hpt x)
            _ = (ENNReal.ofReal (dist gK φ)) ^ (2 : ℝ) * volume Ω := by
                rw [setLIntegral_const]
        calc (∫⁻ x in Ω, ‖g x - ext φ x‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
            ≤ ((ENNReal.ofReal (dist gK φ)) ^ (2 : ℝ) * volume Ω) ^ ((1 : ℝ) / 2) :=
              ENNReal.rpow_le_rpow hlint (by norm_num)
          _ = ENNReal.ofReal (dist gK φ) * (volume Ω) ^ ((1 : ℝ) / 2) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
              norm_num
      · exact hg.aestronglyMeasurable.sub (hext_memLp φ).aestronglyMeasurable
    calc eLpNorm (fun x => g x - ext φ x) 2 (volume.restrict Ω)
        ≤ ENNReal.ofReal (dist gK φ) * (volume Ω) ^ ((1 : ℝ) / 2) := hbound
      _ < ENNReal.ofReal ε := by
          have hfin : (volume Ω) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
            ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf.ne
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul dist_nonneg]
          apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
          have h1 : dist gK φ < ε / Cvol := hφdist
          have h2 : ((volume Ω) ^ ((1 : ℝ) / 2)).toReal < Cvol := by unfold Cvol; linarith
          have h3 : dist gK φ * ((volume Ω) ^ ((1 : ℝ) / 2)).toReal ≤ dist gK φ * Cvol :=
            mul_le_mul_of_nonneg_left h2.le dist_nonneg
          have h4 : dist gK φ * Cvol < ε := (lt_div_iff₀ hCpos).mp h1
          linarith
  choose s_seq hs_count hs_approx using hK_sep
  refine ⟨⟨⋃ N : ℕ, s_seq N, Set.countable_iUnion hs_count, ?_⟩⟩
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hgsup, hgd, hgcont, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨R, hR⟩ := hgsup.isBounded.subset_closedBall (0 : R2)
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have htsup : tsupport g ⊆ Metric.closedBall (0 : R2) (N : ℝ) :=
    hR.trans (Metric.closedBall_subset_closedBall hN)
  obtain ⟨y, hy, hyd⟩ := hs_approx N g hgcont hgsup htsup (ε / 2) (half_pos hε)
  refine ⟨y, Set.mem_iUnion.mpr ⟨N, hy⟩, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have htri : eLpNorm ((f - y : Lp ℝ 2 (volume.restrict Ω)) : R2 → ℝ) 2 (volume.restrict Ω) ≤
      eLpNorm (fun x => (f : R2 → ℝ) x - g x) 2 (volume.restrict Ω) +
      eLpNorm (fun x => g x - (y : R2 → ℝ) x) 2 (volume.restrict Ω) := by
    have hsplit : ((f - y : Lp ℝ 2 (volume.restrict Ω)) : R2 → ℝ) =ᵐ[volume.restrict Ω]
        ((fun x => (f : R2 → ℝ) x - g x) + (fun x => g x - (y : R2 → ℝ) x)) := by
      filter_upwards [Lp.coeFn_sub f y] with x hx
      simp only [hx, Pi.add_apply, Pi.sub_apply]
      ring
    rw [eLpNorm_congr_ae hsplit]
    exact eLpNorm_add_le (by norm_num)
  have hsum_lt : eLpNorm ((f - y : Lp ℝ 2 (volume.restrict Ω)) : R2 → ℝ) 2 (volume.restrict Ω) <
      ENNReal.ofReal ε := by
    calc eLpNorm ((f - y : Lp ℝ 2 (volume.restrict Ω)) : R2 → ℝ) 2 (volume.restrict Ω)
        ≤ eLpNorm (fun x => (f : R2 → ℝ) x - g x) 2 (volume.restrict Ω) +
            eLpNorm (fun x => g x - (y : R2 → ℝ) x) 2 (volume.restrict Ω) := htri
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgd) hgd hyd
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf
  exact ENNReal.toReal_lt_of_lt_ofReal hsum_lt

/-- If `h` fails to belong to `L²(Ω)` on a finite-measure set `Ω`, then no `FiniteField`
can match `d - h` a.e. on `Ω`, so `unrestrictedEnergy E Ω h = ⊤`. -/
theorem unrestrictedEnergy_eq_top_of_not_memLp2 (E : ℝ) {Ω : Set R2} (hf : volume Ω < ⊤)
    {h : R2 → ℝ} (hnot : ¬ MemLp h 2 (volume.restrict Ω)) :
    unrestrictedEnergy E Ω h = ⊤ := by
  unfold unrestrictedEnergy
  simp only [iInf_eq_top]
  intro d v hv ht
  exfalso
  apply hnot
  have hv2 : MemLp v 2 (volume.restrict Ω) := memLp2_of_memLp4_restrict hf hv.2.1
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have hdv : MemLp (fun x => d - v x) 2 (volume.restrict Ω) := (memLp_const d).sub hv2
  exact hdv.ae_eq (ht.mono fun x hx => by linarith)

/-- **Exact measurability of the variational roughness energy `unrestrictedEnergy E Ω (h ω)`:**
For any jointly measurable random topography `h : W → R2 → ℝ` and any finite-measure set
`Ω ⊂ ℝ²` with `0 < volume Ω < ⊤`, the random variable `ω ↦ unrestrictedEnergy E Ω (h ω)`
is measurable (with no Gaussian, stationarity, or sample-path continuity requirement). -/
theorem measurable_unrestrictedEnergy {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hm : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {W : Type*} [MeasurableSpace W] {h : W → R2 → ℝ}
    (hmeas : Measurable (Function.uncurry h)) :
    Measurable (fun ω : W => unrestrictedEnergy E Ω (h ω)) := by
  classical
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  haveI : TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume.restrict Ω)) :=
    separableSpace_Lp2_restrict hf
  haveI : SecondCountableTopology (Lp ℝ 2 (volume.restrict Ω)) :=
    UniformSpace.secondCountable_of_separable _
  letI : MeasurableSpace (Lp ℝ 2 (volume.restrict Ω)) := borel _
  haveI : BorelSpace (Lp ℝ 2 (volume.restrict Ω)) := ⟨rfl⟩
  -- Measurable set A = {ω | h ω ∈ L²(Ω)}
  have hsq_meas : Measurable (fun ω : W => ∫⁻ x in Ω, ‖h ω x‖ₑ ^ (2 : ℕ)) := by
    have hprod : Measurable (fun p : W × R2 => ‖h p.1 p.2‖ₑ ^ (2 : ℕ)) :=
      (hmeas.eNorm).pow_const 2
    exact hprod.lintegral_prod_right'
  let A : Set W := {ω | ∫⁻ x in Ω, ‖h ω x‖ₑ ^ (2 : ℕ) < ⊤}
  have hA_meas : MeasurableSet A := measurableSet_lt hsq_meas measurable_const
  have hmemA_iff : ∀ ω : W, ω ∈ A ↔ MemLp (h ω) 2 (volume.restrict Ω) := by
    intro ω
    have hω_meas : Measurable (h ω) := hmeas.comp (measurable_const.prodMk measurable_id)
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ENNReal) ≤ 2)]
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, A, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
    · intro hlt
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl ⊤ hlt
    exact hω_meas.aestronglyMeasurable
  -- Map Φ : W → L²(Ω) sending ω ∈ A to (h ω).toLp and ω ∉ A to 0
  let Φ : W → Lp ℝ 2 (volume.restrict Ω) := fun ω =>
    if hω : MemLp (h ω) 2 (volume.restrict Ω) then hω.toLp (h ω) else 0
  -- Prove Φ is Borel measurable using ball preimages + second-countability of L²(Ω)
  have hΦ_meas : Measurable Φ := by
    have hdist_meas : ∀ e : Lp ℝ 2 (volume.restrict Ω), Measurable (fun ω => dist (Φ ω) e) := by
      intro e
      let e' : R2 → ℝ := (Lp.aestronglyMeasurable e).mk (e : R2 → ℝ)
      have he'_m : Measurable e' := (Lp.aestronglyMeasurable e).measurable_mk
      have he'_ae : (e : R2 → ℝ) =ᵐ[volume.restrict Ω] e' := (Lp.aestronglyMeasurable e).ae_eq_mk
      have hdiff_int : Measurable (fun ω : W =>
          (∫⁻ x in Ω, ‖h ω x - e' x‖ₑ ^ (2 : ℕ)) ^ ((1 : ℝ) / 2)) := by
        have hprod : Measurable (fun p : W × R2 => ‖h p.1 p.2 - e' p.2‖ₑ ^ (2 : ℕ)) :=
          ((hmeas.sub (he'_m.comp measurable_snd)).eNorm).pow_const 2
        exact (hprod.lintegral_prod_right').pow_const _
      have heq_pw : (fun ω => dist (Φ ω) e) =
          A.piecewise (fun ω => ((∫⁻ x in Ω, ‖h ω x - e' x‖ₑ ^ (2 : ℕ)) ^ ((1 : ℝ) / 2)).toReal)
            (fun _ => ‖e‖) := by
        ext ω
        by_cases hωA : ω ∈ A
        · have hω : MemLp (h ω) 2 (volume.restrict Ω) := (hmemA_iff ω).mp hωA
          rw [Set.piecewise_eq_of_mem _ _ _ hωA]
          have hΦω : Φ ω = hω.toLp (h ω) := dite_eq_left hω
          rw [hΦω, dist_eq_norm, Lp.norm_def]
          congr 1
          have hsub_ae : ((hω.toLp (h ω) - e : Lp ℝ 2 (volume.restrict Ω)) : R2 → ℝ) =ᵐ[volume.restrict Ω]
              fun x => h ω x - e' x := by
            filter_upwards [Lp.coeFn_sub (hω.toLp (h ω)) e, MemLp.coeFn_toLp hω, he'_ae]
              with x h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
          rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num),
            eLpNorm'_eq_lintegral_eNorm]
          · simp [ENNReal.toReal_ofNat]
          · exact ((hmeas.comp (measurable_const.prodMk measurable_id)).sub he'_m).aestronglyMeasurable
        · have hω : ¬ MemLp (h ω) 2 (volume.restrict Ω) := fun h' => hωA ((hmemA_iff ω).mpr h')
          rw [Set.piecewise_eq_of_notMem _ _ _ hωA]
          have hΦω : Φ ω = 0 := dite_eq_right hω
          rw [hΦω, dist_zero_left]
      rw [heq_pw]
      exact Measurable.piecewise hA_meas hdiff_int.ennreal_toReal measurable_const
    have hball : ∀ (e : Lp ℝ 2 (volume.restrict Ω)) (r : ℝ),
        MeasurableSet (Φ ⁻¹' Metric.ball e r) := fun e r =>
      measurableSet_lt (hdist_meas e) measurable_const
    refine measurable_of_isOpen fun U hU => ?_
    obtain ⟨D, hD_count, hD_dense⟩ :=
      TopologicalSpace.exists_countable_dense (Lp ℝ 2 (volume.restrict Ω))
    let balls : Set (Lp ℝ 2 (volume.restrict Ω) × ℚ) :=
      {p | p.1 ∈ D ∧ 0 < (p.2 : ℝ) ∧ Metric.ball p.1 (p.2 : ℝ) ⊆ U}
    have hballs_count : balls.Countable :=
      (hD_count.prod (Set.countable_univ : (Set.univ : Set ℚ).Countable)).mono fun p hp =>
        Set.mem_prod.mpr ⟨hp.1, Set.mem_univ _⟩
    have hU_eq : U = ⋃ p ∈ balls, Metric.ball p.1 (p.2 : ℝ) := by
      ext x
      simp only [Set.mem_iUnion, balls, Set.mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (0 : ℝ) < r / 2 by positivity)
        obtain ⟨d, hdD, hd_dist⟩ := Metric.mem_closure_iff.mp (hD_dense x) (q : ℝ) hq1
        refine ⟨(d, q), ⟨hdD, hq1, ?_⟩, ?_⟩
        · intro y hy
          apply hsub
          rw [Metric.mem_ball] at hy ⊢
          calc dist y x ≤ dist y d + dist d x := dist_triangle y d x
            _ = dist y d + dist x d := by rw [dist_comm d x]
            _ < (q : ℝ) + (q : ℝ) := add_lt_add hy hd_dist
            _ < r := by linarith
        · simp only [Metric.mem_ball]
          exact dist_comm x d ▸ hd_dist
      · rintro ⟨p, ⟨_, _, hsub⟩, hx⟩
        exact hsub hx
    rw [hU_eq, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion hballs_count fun p _ => hball p.1 (p.2 : ℝ)
  -- Compose with the lower-semicontinuous (hence Borel-measurable) functional on L²(Ω)
  let E_Lp : Lp ℝ 2 (volume.restrict Ω) → ENNReal := fun f => unrestrictedEnergy E Ω (f : R2 → ℝ)
  have hE_meas : Measurable E_Lp := (lowerSemicontinuous_unrestrictedEnergy D hp hf).measurable
  have hpw : (fun ω : W => unrestrictedEnergy E Ω (h ω)) =
      A.piecewise (E_Lp ∘ Φ) (fun _ => ⊤) := by
    ext ω
    by_cases hωA : ω ∈ A
    · have hω : MemLp (h ω) 2 (volume.restrict Ω) := (hmemA_iff ω).mp hωA
      rw [Set.piecewise_eq_of_mem _ _ _ hωA]
      dsimp only [Function.comp_def, E_Lp]
      have hΦω : Φ ω = hω.toLp (h ω) := dite_eq_left hω
      rw [hΦω]
      exact unrestrictedEnergy_congr_ae E (MemLp.coeFn_toLp hω).symm
    · have hω : ¬ MemLp (h ω) 2 (volume.restrict Ω) := fun h' => hωA ((hmemA_iff ω).mpr h')
      rw [Set.piecewise_eq_of_notMem _ _ _ hωA]
      exact unrestrictedEnergy_eq_top_of_not_memLp2 E hf hω
  rw [hpw]
  exact Measurable.piecewise hA_meas (hE_meas.comp hΦ_meas) measurable_const

/-- **Exact measurability of `quasiRough E Ω (h ω)` for continuous sample paths on an open
finite-measure patch** (given `FractionalSobolevData` and `QuasiRepresentativeInput`). -/
theorem measurable_quasiRough_of_continuousOn {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (Q : QuasiRepresentativeInput)
    {Ω : Set R2} (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {W : Type*} [MeasurableSpace W] {h : W → R2 → ℝ}
    (hmeas : Measurable (Function.uncurry h))
    (hcont : ∀ ω : W, ContinuousOn (h ω) (closure Ω)) :
    Measurable (fun ω : W => quasiRough E Ω (h ω)) := by
  have heq : (fun ω : W => quasiRough E Ω (h ω)) =
      (fun ω : W => unrestrictedEnergy E Ω (h ω)) :=
    funext fun ω => open_trace_energy Q E ho (hcont ω)
  rw [heq]
  exact measurable_unrestrictedEnergy D ho.measurableSet hp hf hmeas

namespace Paper

/-- **Theorem 4(b)(iii) with genuine measurability and Bochner expectation:**
For any jointly measurable random surface `h : W → R2 → ℝ` satisfying the structure-function
lower bound on `[l, δ]`:
1. `ω ↦ unrestrictedEnergy E Ω (h ω)` is **measurable** (`Measurable`), and satisfies the
   exact expected-energy lower bound with factor `2^(-2H) c`.
2. If `Ω` is open and each sample path `h ω` is continuous on `closure Ω` (given
   `QuasiRepresentativeInput`), then `ω ↦ quasiRough E Ω (h ω)` is **measurable** (`Measurable`),
   satisfies the exact Lebesgue expectation bound, AND when finite and integrable obeys the
   Bochner expectation bound `(shellCost ...).toReal ≤ (∫ ω, (quasiRough E Ω (h ω)).toReal ∂P) / volume.real Ω`. -/
theorem thm_4b_random_measurable {E c H δ l : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω : Set R2} (hm : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (hc : 0 < c) (hH : 0 < H) (hl : 0 < l) (hlδ : 2 * l ≤ δ)
    {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    {h : W → R2 → ℝ} (hmeas : Measurable (Function.uncurry h))
    (hs : ∀ x y : R2, l ≤ ‖x - y‖ → ‖x - y‖ ≤ δ →
      ENNReal.ofReal (c * ‖x - y‖ ^ (2 * H)) ≤ ∫⁻ ω, ENNReal.ofReal ((h ω x - h ω y) ^ 2) ∂P) :
    Measurable (fun ω => unrestrictedEnergy E Ω (h ω)) ∧
    shellCost E (c * 2 ^ (-(2 * H))) H δ l Ω ≤
      (∫⁻ ω, unrestrictedEnergy E Ω (h ω) ∂P) / volume Ω ∧
    (QuasiRepresentativeInput → IsOpen Ω → (∀ ω, ContinuousOn (h ω) (closure Ω)) →
      Measurable (fun ω => quasiRough E Ω (h ω)) ∧
      shellCost E (c * 2 ^ (-(2 * H))) H δ l Ω ≤
        (∫⁻ ω, quasiRough E Ω (h ω) ∂P) / volume Ω ∧
      ((∀ᵐ ω ∂P, quasiRough E Ω (h ω) ≠ ⊤) →
        Integrable (fun ω => (quasiRough E Ω (h ω)).toReal) P →
        (shellCost E (c * 2 ^ (-(2 * H))) H δ l Ω).toReal ≤
          (∫ ω, (quasiRough E Ω (h ω)).toReal ∂P) / volume.real Ω)) := by
  have hm_unres := measurable_unrestrictedEnergy D hm hp hf hmeas
  have hle_unres : shellCost E (c * 2 ^ (-(2 * H))) H δ l Ω ≤
      (∫⁻ ω, unrestrictedEnergy E Ω (h ω) ∂P) / volume Ω := by
    have hr := (shell_radius_iff hl hlδ (lastShell δ l)).mp le_rfl
    have hmin : l ≤ dyadicRadius δ (lastShell δ l + 1) := by
      rw [dyadicRadius, pow_succ, mul_inv_rev]
      unfold dyadicRadius at hr
      linarith
    have hton := theorem_4b_stationary_tonelli P hE hc.le hH (by linarith : 0 < δ)
      (lastShell δ l) hm hmeas (fun x y hxy => hs x y (hmin.trans hxy))
    have hmono : ∫⁻ ω, U_roughENN E Ω (h ω) ∂P ≤ ∫⁻ ω, unrestrictedEnergy E Ω (h ω) ∂P :=
      lintegral_mono fun ω => (rough_chain E hm (h ω)).1
    exact ENNReal.div_le_div_right (hton.trans hmono) _
  refine ⟨hm_unres, hle_unres, fun Q ho hcont => ?_⟩
  have hm_quasi := measurable_quasiRough_of_continuousOn D Q ho hp hf hmeas hcont
  have hle_quasi := thm_4b_random hm hE hc hH hl hlδ P hmeas hs
  refine ⟨hm_quasi, hle_quasi, fun hfin hint => ?_⟩
  have hlt_top : ∫⁻ ω, quasiRough E Ω (h ω) ∂P ≠ ⊤ := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    have h2 : ∫⁻ ω, ENNReal.ofReal (quasiRough E Ω (h ω)).toReal ∂P =
        ∫⁻ ω, quasiRough E Ω (h ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with ω hω
      exact ENNReal.ofReal_toReal hω
    rw [← h2, ← h1]
    exact ENNReal.ofReal_ne_top
  have hdiv_ne_top : (∫⁻ ω, quasiRough E Ω (h ω) ∂P) / volume Ω ≠ ⊤ :=
    ENNReal.div_ne_top hlt_top hp.ne'
  have htoReal := ENNReal.toReal_mono hdiv_ne_top hle_quasi
  have hint_eq : (∫⁻ ω, quasiRough E Ω (h ω) ∂P).toReal =
      ∫ ω, (quasiRough E Ω (h ω)).toReal ∂P := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    have h2 : ∫⁻ ω, ENNReal.ofReal (quasiRough E Ω (h ω)).toReal ∂P =
        ∫⁻ ω, quasiRough E Ω (h ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with ω hω
      exact ENNReal.ofReal_toReal hω
    rw [← h2, ← h1, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rw [ENNReal.toReal_div, hint_eq] at htoReal
  exact htoReal

end Paper
end AdhesionContactLaw
