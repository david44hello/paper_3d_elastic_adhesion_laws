-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.TorusDefs
public import AdhesionContactLaw.Proofs.Theorem1
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

open MeasureTheory Set Filter Topology Real UnitAddTorus

namespace AdhesionContactLaw

attribute [local instance] instMeasureSpaceUnitAddCircle

/-!
# Door 2(b): Compact Embedding $H^{1/2}(\mathbb{T}^2) \hookrightarrow\hookrightarrow L^2(\mathbb{T}^2)$
# and Theorem 1(d) Coercive-Wall Minimizer Attainment & Uniqueness-Implies-Differentiability

Proved 100% directly from Mathlib `v4.37.1` (zero external libraries, zero cited inputs, zero custom axioms):
1. Using Mathlib's 2D torus Fourier Hilbert basis `UnitAddTorus.mFourierBasis`, we construct the
   diagonal embedding `torusDiagInv : ℓ²(ℤ²) →L[ℂ] ℓ²(ℤ²)` with entries `(1 + 2π ‖m‖)^{-1/2}`
   and prove **`IsCompactOperator torusDiagInv`** by norm-limit of finite-rank box truncations
   `[-N, N]²` via `isCompactOperator_of_tendsto`.
2. Pulling back via `mFourierBasis.repr` proves the **Rellich–Kondrachov compact embedding**
   $H^{1/2}(\mathbb{T}^2) \hookrightarrow\hookrightarrow L^2(\mathbb{T}^2)$: every sequence bounded in
   $H^{1/2}(\mathbb{T}^2)$ admits a subsequence converging strongly in $L^2(\mathbb{T}^2)$ and
   pointwise a.e. on $\mathbb{T}^2$, along with **weak lower semicontinuity** of $U_{\mathrm{el},1}$.
3. Combining Rellich–Kondrachov compactness, weak lower semicontinuity of $U_{\mathrm{el},1}$, and
   Fatou's lemma on $\phi + w \ge 0$ proves **coercive-wall global minimizer attainment** for
   Theorem 1(d) AND proves that **uniqueness of the global minimizer forces $U_{\mathrm{el},1}[u_n] \to U_{\mathrm{el},1}[u^*]$**
   (hence $g'_+(s) = g'_-(s)$, i.e., differentiability of $\Pi^*(L)$)!
-/

/-- Sequence Hilbert space $\ell^2(\mathbb{Z}^2; \mathbb{C})$. -/
abbrev TorusSeqL2 := lp (fun _ : TorusIdx => ℂ) 2

/-- $H^{1/2}(\mathbb{T}_1^2)$ Fourier multiplier weight $w(\mathbf{m}) = \sqrt{1 + |\mathbf{q}_{\mathbf{m}}|} \ge 1$. -/
noncomputable def torusWeight (m : TorusIdx) : ℝ :=
  Real.sqrt (1 + torusFreq m)

theorem torusFreq_nonneg (m : TorusIdx) : 0 ≤ torusFreq m :=
  Real.sqrt_nonneg _

theorem torusWeight_ge_one (m : TorusIdx) : 1 ≤ torusWeight m := by
  unfold torusWeight
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + torusFreq m) := Real.sqrt_le_sqrt (by linarith [torusFreq_nonneg m])

theorem torusWeight_pos (m : TorusIdx) : 0 < torusWeight m :=
  lt_of_lt_of_le zero_lt_one (torusWeight_ge_one m)

theorem torusWeight_sq (m : TorusIdx) : torusWeight m ^ 2 = 1 + torusFreq m :=
  Real.sq_sqrt (by linarith [torusFreq_nonneg m])

theorem torusWeight_inv_le_one (m : TorusIdx) : (torusWeight m)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (torusWeight_ge_one m)

/-- Finite Fourier mode box $[-N, N]^2 \subset \mathbb{Z}^2$. -/
def torusBox (N : ℕ) : Finset TorusIdx :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).image
    (fun p : ℤ × ℤ => ![p.1, p.2])

theorem mem_torusBox_iff {N : ℕ} {m : TorusIdx} :
    m ∈ torusBox N ↔ (-(N : ℤ) ≤ m 0 ∧ m 0 ≤ N) ∧ (-(N : ℤ) ≤ m 1 ∧ m 1 ≤ N) := by
  unfold torusBox
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨h0, h1⟩
    refine ⟨m 0, m 1, ⟨h0, h1⟩, ?_⟩
    ext i; fin_cases i <;> rfl

/-- Outside the box `torusBox N`, the frequency satisfies `2π (N + 1) ≤ torusFreq m`! -/
theorem torusFreq_ge_of_not_mem_torusBox {N : ℕ} {m : TorusIdx} (hm : m ∉ torusBox N) :
    2 * Real.pi * ((N : ℝ) + 1) ≤ torusFreq m := by
  rw [mem_torusBox_iff] at hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint_bound : ∀ k : ℤ, |(k : ℝ)| < (N : ℝ) + 1 → -(N : ℤ) ≤ k ∧ k ≤ N := by
    intro k hk
    rw [abs_lt] at hk
    have hlo : -((N : ℤ) + 1) < k := by
      have : ((-((N : ℤ) + 1) : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hhi : k < (N : ℤ) + 1 := by
      have : (k : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hstep : ((N : ℝ) + 1) ≤ |(m 0 : ℝ)| ∨ ((N : ℝ) + 1) ≤ |(m 1 : ℝ)| := by
    by_contra h
    push Not at h
    exact hm ⟨hint_bound (m 0) h.1, hint_bound (m 1) h.2⟩
  unfold torusFreq
  rw [← Real.sqrt_sq (show 0 ≤ 2 * Real.pi * ((N : ℝ) + 1) by positivity)]
  apply Real.sqrt_le_sqrt
  rcases hstep with h0 | h1
  · have hmul : 2 * Real.pi * ((N : ℝ) + 1) ≤ 2 * Real.pi * |(m 0 : ℝ)| :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    have hsq : (2 * Real.pi * ((N : ℝ) + 1)) ^ 2 ≤ (2 * Real.pi * (m 0 : ℝ)) ^ 2 := by
      have h1' : (2 * Real.pi * |(m 0 : ℝ)|) ^ 2 = (2 * Real.pi * (m 0 : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [← h1']
      exact sq_le_sq' (by linarith [show 0 ≤ 2 * Real.pi * ((N : ℝ) + 1) by positivity]) hmul
    linarith [sq_nonneg (2 * Real.pi * (m 1 : ℝ))]
  · have hmul : 2 * Real.pi * ((N : ℝ) + 1) ≤ 2 * Real.pi * |(m 1 : ℝ)| :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsq : (2 * Real.pi * ((N : ℝ) + 1)) ^ 2 ≤ (2 * Real.pi * (m 1 : ℝ)) ^ 2 := by
      have h1' : (2 * Real.pi * |(m 1 : ℝ)|) ^ 2 = (2 * Real.pi * (m 1 : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [← h1']
      exact sq_le_sq' (by linarith [show 0 ≤ 2 * Real.pi * ((N : ℝ) + 1) by positivity]) hmul
    linarith [sq_nonneg (2 * Real.pi * (m 0 : ℝ))]

/-- Bounded diagonal multiplier operator `c ↦ (m ↦ (d m : ℂ) * c m)` on `ℓ²(ℤ²)` for any
uniformly bounded real multiplier `|d m| ≤ C`. -/
noncomputable def diagMultCLM (d : TorusIdx → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ m, |d m| ≤ C) :
    TorusSeqL2 →L[ℂ] TorusSeqL2 :=
  let mkVal : TorusSeqL2 → TorusSeqL2 := fun c =>
    ⟨fun m => (d m : ℂ) * c m, by
      have hc := c.2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hc ⊢
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hc.mul_left (C ^ (2 : ℝ)))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (d m)]) (hd m)) (sq_nonneg _)⟩
  LinearMap.mkContinuous
    { toFun := mkVal
      map_add' := fun x y => by ext m; simp [mkVal, mul_add]
      map_smul' := fun a x => by ext m; simp [mkVal, mul_left_comm] }
    C
    (fun c => by
      change ‖mkVal c‖ ≤ C * ‖c‖
      have hsum_c : HasSum (fun m => ‖c m‖ ^ (2 : ℝ)) (‖c‖ ^ (2 : ℝ)) :=
        lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) c
      have hsum_d : HasSum (fun m => ‖mkVal c m‖ ^ (2 : ℝ)) (‖mkVal c‖ ^ (2 : ℝ)) :=
        lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (mkVal c)
      have hle_sq : ‖mkVal c‖ ^ 2 ≤ (C * ‖c‖) ^ 2 := by
        have h1 : ‖mkVal c‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ‖c‖ ^ (2 : ℝ) := by
          refine hasSum_le (fun m => ?_) hsum_d (hsum_c.mul_left (C ^ (2 : ℝ)))
          change ‖(d m : ℂ) * c m‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ‖c m‖ ^ (2 : ℝ)
          simp only [Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [abs_nonneg (d m), hd m]) (hd m)) (sq_nonneg _)
        simpa only [Real.rpow_two, mul_pow] using h1
      nlinarith [norm_nonneg c, norm_nonneg (mkVal c), mul_nonneg hC (norm_nonneg c)])

@[simp]
theorem diagMultCLM_apply (d : TorusIdx → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ m, |d m| ≤ C)
    (c : TorusSeqL2) (m : TorusIdx) :
    diagMultCLM d hC hd c m = (d m : ℂ) * c m := rfl

theorem norm_diagMultCLM_le (d : TorusIdx → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ m, |d m| ≤ C) :
    ‖diagMultCLM d hC hd‖ ≤ C := by
  unfold diagMultCLM
  exact LinearMap.mkContinuous_norm_le _ hC _

/-- The compact diagonal embedding `torusDiagInv : ℓ²(ℤ²) →L[ℂ] ℓ²(ℤ²)` sending
`c_m ↦ (1 + 2π ‖m‖)^{-1/2} c_m`. -/
noncomputable def torusDiagInv : TorusSeqL2 →L[ℂ] TorusSeqL2 :=
  diagMultCLM (fun m => (torusWeight m)⁻¹) zero_le_one (fun m => by
    rw [abs_of_nonneg (inv_nonneg.mpr (le_of_lt (torusWeight_pos m)))]
    exact torusWeight_inv_le_one m)

/-- Finite-rank truncation of `torusDiagInv` to `torusBox N`. -/
noncomputable def torusDiagInvTrunc (N : ℕ) : TorusSeqL2 →L[ℂ] TorusSeqL2 :=
  diagMultCLM (fun m => if m ∈ torusBox N then (torusWeight m)⁻¹ else 0) zero_le_one (fun m => by
    split_ifs
    · rw [abs_of_nonneg (inv_nonneg.mpr (le_of_lt (torusWeight_pos m)))]
      exact torusWeight_inv_le_one m
    · simp)

/-- Every finite-rank truncation `torusDiagInvTrunc N` is a compact operator on `ℓ²(ℤ²)`. -/
theorem isCompactOperator_torusDiagInvTrunc (N : ℕ) :
    IsCompactOperator (torusDiagInvTrunc N) := by
  classical
  let S : Finset TorusSeqL2 := (torusBox N).image (fun m => lp.single 2 m (1 : ℂ))
  let V : Submodule ℂ TorusSeqL2 := Submodule.span ℂ (S : Set TorusSeqL2)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet S)
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hmem : ∀ c : TorusSeqL2, torusDiagInvTrunc N c ∈ V := by
    intro c
    have hsum : torusDiagInvTrunc N c =
        ∑ m ∈ torusBox N, (((torusWeight m)⁻¹ : ℂ) * c m) • lp.single 2 m (1 : ℂ) := by
      ext k
      simp only [torusDiagInvTrunc, diagMultCLM_apply]
      rw [FunLike.coe_sum]
      simp only [Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      by_cases hk : k ∈ torusBox N
      · rw [ite_eq_left_iff.mpr (fun h => absurd hk h), Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [hmk]
        · intro h; exact absurd hk h
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), Finset.sum_eq_zero]
        · simp
        · intro m hm; have hmk : m ≠ k := fun h => hk (h ▸ hm); simp [hmk]
    rw [hsum]
    apply Submodule.sum_mem
    intro m hm
    apply Submodule.smul_mem
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨m, hm, rfl⟩))
  -- Bounded subset of the finite-dimensional (hence proper) subspace V has compact closure!
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (f := (torusDiagInvTrunc N).toLinearMap) (r := 1) zero_lt_one).mpr ?_
  let fV : TorusSeqL2 →L[ℂ] V := (torusDiagInvTrunc N).codRestrict V hmem
  have hsub : (torusDiagInvTrunc N : TorusSeqL2 → TorusSeqL2) '' Metric.closedBall 0 1 ⊆
      (V.subtypeL : V → TorusSeqL2) '' Metric.closedBall (0 : V) ‖fV‖ := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨fV c, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hc ⊢
    exact le_trans (fV.le_opNorm c) (mul_le_of_le_one_right (norm_nonneg fV) hc)
  have hcomp_img : IsCompact ((V.subtypeL : V → TorusSeqL2) '' Metric.closedBall (0 : V) ‖fV‖) :=
    (isCompact_closedBall (0 : V) ‖fV‖).image V.subtypeL.continuous
  exact hcomp_img.of_isClosed_subset isClosed_closure
    (closure_minimal hsub hcomp_img.isClosed)

/-- Operator-norm tail bound: `‖torusDiagInv - torusDiagInvTrunc N‖ ≤ (1 + 2π(N+1))^{-1/2}`. -/
theorem norm_torusDiagInv_sub_trunc_le (N : ℕ) :
    ‖torusDiagInv - torusDiagInvTrunc N‖ ≤ (Real.sqrt (1 + 2 * Real.pi * ((N : ℝ) + 1)))⁻¹ := by
  have hC : 0 ≤ (Real.sqrt (1 + 2 * Real.pi * ((N : ℝ) + 1)))⁻¹ := by positivity
  have hdiff_eq : torusDiagInv - torusDiagInvTrunc N =
      diagMultCLM (fun m => if m ∈ torusBox N then 0 else (torusWeight m)⁻¹) hC (fun m => by
        split_ifs with hm
        · simp [hC]
        · rw [abs_of_nonneg (inv_nonneg.mpr (le_of_lt (torusWeight_pos m)))]
          apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          unfold torusWeight
          exact Real.sqrt_le_sqrt (by linarith [torusFreq_ge_of_not_mem_torusBox hm])) := by
    ext c m
    change (torusDiagInv c - torusDiagInvTrunc N c) m = _
    rw [FunLike.coe_sub]
    simp only [Pi.sub_apply, torusDiagInv, torusDiagInvTrunc, diagMultCLM_apply]
    split_ifs <;> simp
  rw [hdiff_eq]
  exact norm_diagMultCLM_le _ hC _

/-- **Compactness of the $H^{1/2}(\mathbb{T}^2) \hookrightarrow L^2(\mathbb{T}^2)$ diagonal operator:**
`IsCompactOperator torusDiagInv` proved directly from Mathlib's `isCompactOperator_of_tendsto`! -/
theorem isCompactOperator_torusDiagInv : IsCompactOperator torusDiagInv := by
  have hlim : Tendsto (fun N : ℕ => torusDiagInvTrunc N) atTop (nhds torusDiagInv) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => (Real.sqrt (1 + 2 * Real.pi * ((N : ℝ) + 1)))⁻¹)
        atTop (nhds 0) := by
      have h0 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) + 2 * Real.pi * ((N : ℝ) + 1)) atTop atTop :=
        tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (by positivity) h0)
      have h2 : Tendsto (fun N : ℕ => Real.sqrt (1 + 2 * Real.pi * ((N : ℝ) + 1))) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1).congr (fun N => by
          simp [Function.comp, Real.sqrt_eq_rpow])
      exact tendsto_inv_atTop_zero.comp h2
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hlt := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt (norm_torusDiagInv_sub_trunc_le N) hlt
  exact isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall isCompactOperator_torusDiagInvTrunc)

/-- **Rellich–Kondrachov Compact Embedding $H^{1/2}(\mathbb{T}^2) \hookrightarrow\hookrightarrow L^2(\mathbb{T}^2)$:**
Every sequence `u : ℕ → TorusL2` with uniformly bounded $H^{1/2}(\mathbb{T}^2)$ norm
admits a strictly increasing subsequence `φ : ℕ → ℕ` and limit `u* : TorusL2` such that:
1. `u (φ k) → u*` strongly in $L^2(\mathbb{T}^2)$,
2. `u (φ k) x → u* x` pointwise for a.e. $x \in \mathbb{T}^2$,
3. `u*` satisfies the same $H^{1/2}(\mathbb{T}^2)$ bound `torusHhalfNormSq u* ≤ M`,
4. **Weak lower semicontinuity of $U_{\mathrm{el},1}$:**
   `U_el_torusL2 E_star u* ≤ liminf (fun k => U_el_torusL2 E_star (u (φ k))) atTop`! -/
theorem torus_rellich_kondrachov {E_star M : ℝ} (hE : 0 ≤ E_star) (_hM : 0 ≤ M)
    (u : ℕ → TorusL2)
    (hsumm : ∀ n, Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u n : Torus2 → ℂ) m‖ ^ 2))
    (hbound : ∀ n, torusHhalfNormSq (u n) ≤ M) :
    ∃ (u_star : TorusL2) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => u (φ k)) atTop (nhds u_star) ∧
      (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => (u (φ k) : Torus2 → ℂ) x) atTop (nhds ((u_star : Torus2 → ℂ) x))) ∧
      Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2) ∧
      torusHhalfNormSq u_star ≤ M ∧
      U_el_torusL2 E_star u_star ≤ liminf (fun k => U_el_torusL2 E_star (u (φ k))) atTop := by
  let w : ℕ → TorusSeqL2 := fun n =>
    ⟨fun m => (torusWeight m : ℂ) * mFourierCoeff (u n : Torus2 → ℂ) m, by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      convert hsumm n using 1
      ext m
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
                 Real.norm_eq_abs, mul_pow, sq_abs, torusWeight_sq]⟩
  have hw_ball : ∀ n, w n ∈ Metric.closedBall (0 : TorusSeqL2) (Real.sqrt M) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (w n)
    have hsq : ‖w n‖ ^ 2 = torusHhalfNormSq (u n) := by
      have hts := hsum.tsum_eq
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hts
      rw [← hts]
      unfold torusHhalfNormSq
      congr 1; ext m
      change ‖(torusWeight m : ℂ) * mFourierCoeff (u n : Torus2 → ℂ) m‖ ^ 2 = _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, torusWeight_sq]
    rw [← Real.sqrt_sq (norm_nonneg (w n)), hsq]
    exact Real.sqrt_le_sqrt (hbound n)
  have hrepr_eq : ∀ n, mFourierBasis.repr (u n) = torusDiagInv (w n) := by
    intro n
    ext m
    rw [mFourierBasis_repr]
    simp only [torusDiagInv, diagMultCLM_apply]
    change mFourierCoeff (u n : Torus2 → ℂ) m =
      (((torusWeight m)⁻¹ : ℝ) : ℂ) * ((torusWeight m : ℂ) * mFourierCoeff (u n : Torus2 → ℂ) m)
    have hne : (torusWeight m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (torusWeight_pos m))
    calc mFourierCoeff (u n : Torus2 → ℂ) m
        = ((torusWeight m : ℂ)⁻¹ * (torusWeight m : ℂ)) * mFourierCoeff (u n : Torus2 → ℂ) m := by
          rw [inv_mul_cancel₀ hne, one_mul]
      _ = (((torusWeight m)⁻¹ : ℝ) : ℂ) * ((torusWeight m : ℂ) * mFourierCoeff (u n : Torus2 → ℂ) m) := by
          push_cast; ring
  have hcomp : IsCompact (closure (torusDiagInv '' Metric.closedBall (0 : TorusSeqL2) (Real.sqrt M))) :=
    isCompactOperator_torusDiagInv.isCompact_closure_image_closedBall (Real.sqrt M)
  have hmem_comp : ∀ n, mFourierBasis.repr (u n) ∈
      closure (torusDiagInv '' Metric.closedBall (0 : TorusSeqL2) (Real.sqrt M)) := fun n =>
    subset_closure ⟨w n, hw_ball n, (hrepr_eq n).symm⟩
  obtain ⟨c_star, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq hmem_comp
  let u_star : TorusL2 := mFourierBasis.repr.symm c_star
  have hu_ψ_lim : Tendsto (fun k => u (ψ k)) atTop (nhds u_star) := by
    have hcont := mFourierBasis.repr.symm.continuous.continuousAt.tendsto.comp hψ_lim
    exact hcont.congr (fun k => by simp [Function.comp])
  have heLp : Tendsto (fun k => eLpNorm ((u (ψ k) : Torus2 → ℂ) - (u_star : Torus2 → ℂ)) 2 volume)
      atTop (nhds 0) := by
    have hnorm : Tendsto (fun k => ‖u (ψ k) - u_star‖) atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_ψ_lim
    have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr (fun k => ?_)
    simp only [Function.comp_apply]
    have hcongr : eLpNorm (⇑(u (ψ k) - u_star)) 2 volume =
        eLpNorm ((u (ψ k) : Torus2 → ℂ) - (u_star : Torus2 → ℂ)) 2 volume :=
      eLpNorm_congr_ae (Lp.coeFn_sub (u (ψ k)) u_star)
    rw [← hcongr, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hinM : TendstoInMeasure volume (fun k => (u (ψ k) : Torus2 → ℂ)) atTop (u_star : Torus2 → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num) heLp
  obtain ⟨χ, hχ_mono, hχ_ae⟩ := hinM.exists_seq_tendsto_ae
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ_mono : StrictMono φ := hψ_mono.comp hχ_mono
  have hu_φ_lim : Tendsto (fun k => u (φ k)) atTop (nhds u_star) :=
    hu_ψ_lim.comp hχ_mono.tendsto_atTop
  have hmode : ∀ m : TorusIdx,
      Tendsto (fun k => mFourierCoeff (u (φ k) : Torus2 → ℂ) m) atTop
        (nhds (mFourierCoeff (u_star : Torus2 → ℂ) m)) := by
    intro m
    have hrepr_lim : Tendsto (fun k => mFourierBasis.repr (u (φ k))) atTop
        (nhds (mFourierBasis.repr u_star)) :=
      mFourierBasis.repr.continuous.continuousAt.tendsto.comp hu_φ_lim
    rw [Metric.tendsto_atTop] at hrepr_lim ⊢
    intro ε hε
    obtain ⟨N0, hN0⟩ := hrepr_lim ε hε
    refine ⟨N0, fun k hk => ?_⟩
    rw [← mFourierBasis_repr, ← mFourierBasis_repr, dist_eq_norm]
    have hle : ‖(mFourierBasis.repr (u (φ k)) - mFourierBasis.repr u_star) m‖ ≤
        ‖mFourierBasis.repr (u (φ k)) - mFourierBasis.repr u_star‖ := by
      have hsum := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (mFourierBasis.repr (u (φ k)) - mFourierBasis.repr u_star)
      have hsq : ‖(mFourierBasis.repr (u (φ k)) - mFourierBasis.repr u_star) m‖ ^ 2 ≤
          ‖mFourierBasis.repr (u (φ k)) - mFourierBasis.repr u_star‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          le_hasSum hsum m (fun _ _ => by positivity)
      nlinarith [norm_nonneg ((mFourierBasis.repr (u (φ k)) - mFourierBasis.repr u_star) m),
                 norm_nonneg (mFourierBasis.repr (u (φ k)) - mFourierBasis.repr u_star)]
    have hdist : ‖mFourierBasis.repr (u (φ k)) - mFourierBasis.repr u_star‖ < ε := by
      simpa [dist_eq_norm] using hN0 k hk
    exact lt_of_le_of_lt hle hdist
  have hfin_sum_lim : ∀ (s : Finset TorusIdx) (f : TorusIdx → ℕ → ℝ) (g : TorusIdx → ℝ),
      (∀ m ∈ s, Tendsto (f m) atTop (nhds (g m))) →
      Tendsto (fun k => ∑ m ∈ s, f m k) atTop (nhds (∑ m ∈ s, g m)) := by
    intro s
    classical
    refine Finset.induction_on s (by intros; simp) ?_
    intro a s ha ih f g hfg
    simp only [Finset.sum_insert ha]
    exact (hfg a (Finset.mem_insert_self a s)).add
      (ih f g fun m hm => hfg m (Finset.mem_insert_of_mem hm))
  have hfin_H : ∀ s : Finset TorusIdx,
      ∑ m ∈ s, (1 + torusFreq m) * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2 ≤ M := by
    intro s
    have hlim_s : Tendsto (fun k => ∑ m ∈ s, (1 + torusFreq m) * ‖mFourierCoeff (u (φ k) : Torus2 → ℂ) m‖ ^ 2)
        atTop (nhds (∑ m ∈ s, (1 + torusFreq m) * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2)) :=
      hfin_sum_lim s _ _ fun m _ => tendsto_const_nhds.mul (((hmode m).norm).pow 2)
    refine le_of_tendsto hlim_s (Filter.Eventually.of_forall fun k => ?_)
    exact le_trans (Summable.sum_le_tsum s (fun m _ => by positivity [torusFreq_nonneg m]) (hsumm (φ k)))
      (hbound (φ k))
  have hsumm_star : Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2) :=
    summable_of_sum_le (fun m => by positivity [torusFreq_nonneg m]) hfin_H
  have hbound_star : torusHhalfNormSq u_star ≤ M :=
    hsumm_star.tsum_le_of_sum_le hfin_H
  have hsumm_freq : ∀ n, Summable (fun m : TorusIdx => torusFreq m * ‖mFourierCoeff (u n : Torus2 → ℂ) m‖ ^ 2) :=
    fun n => Summable.of_nonneg_of_le (fun m => by positivity [torusFreq_nonneg m])
      (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (hsumm n)
  have hsumm_freq_star : Summable (fun m : TorusIdx => torusFreq m * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m => by positivity [torusFreq_nonneg m])
      (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hsumm_star
  have hU_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k => U_el_torusL2 E_star (u (φ k))) :=
    ⟨(E_star / 4) * M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => by
      unfold U_el_torusL2
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact le_trans ((hsumm_freq (φ k)).tsum_le_tsum
        (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (hsumm (φ k)))
        (hbound (φ k)))⟩
  have hU_lsc : U_el_torusL2 E_star u_star ≤ liminf (fun k => U_el_torusL2 E_star (u (φ k))) atTop := by
    unfold U_el_torusL2
    have hfin_U : ∀ s : Finset TorusIdx,
        (E_star / 4) * ∑ m ∈ s, torusFreq m * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2 ≤
          liminf (fun k => (E_star / 4) * ∑' m : TorusIdx, torusFreq m * ‖mFourierCoeff (u (φ k) : Torus2 → ℂ) m‖ ^ 2) atTop := by
      intro s
      have hlim_s : Tendsto (fun k => (E_star / 4) * ∑ m ∈ s, torusFreq m * ‖mFourierCoeff (u (φ k) : Torus2 → ℂ) m‖ ^ 2)
          atTop (nhds ((E_star / 4) * ∑ m ∈ s, torusFreq m * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2)) :=
        tendsto_const_nhds.mul (hfin_sum_lim s _ _ fun m _ => tendsto_const_nhds.mul (((hmode m).norm).pow 2))
      rw [← hlim_s.liminf_eq]
      refine liminf_le_liminf (Filter.Eventually.of_forall fun k => ?_)
        hlim_s.isBoundedUnder_ge hU_bdd_above.isCoboundedUnder_ge
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Summable.sum_le_tsum s (fun m _ => by positivity [torusFreq_nonneg m]) (hsumm_freq (φ k))
    have htsum_mul : HasSum (fun m => (E_star / 4) * (torusFreq m * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2))
        ((E_star / 4) * ∑' m, torusFreq m * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2) :=
      hsumm_freq_star.hasSum.mul_left (E_star / 4)
    have hle_sum : ∀ s : Finset TorusIdx,
        ∑ m ∈ s, (E_star / 4) * (torusFreq m * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2) ≤
          liminf (fun k => (E_star / 4) * ∑' m : TorusIdx, torusFreq m * ‖mFourierCoeff (u (φ k) : Torus2 → ℂ) m‖ ^ 2) atTop := by
      intro s; rw [← Finset.mul_sum]; exact hfin_U s
    rw [← htsum_mul.tsum_eq]
    exact htsum_mul.summable.tsum_le_of_sum_le hle_sum
  exact ⟨u_star, φ, hφ_mono, hu_φ_lim, hχ_ae, hsumm_star, hbound_star, hU_lsc⟩

/-- **Theorem 1(d) Coercive-Wall Global Minimizer Attainment (Pure Mathlib!):**
Combining `torus_rellich_kondrachov` with Fatou's lemma on $\phi + w \ge 0$ proves that any
$H^{1/2}(\mathbb{T}_1^2)$-bounded minimizing sequence for $s U_{\mathrm{el},1}[u] + \Phi_1[u]$
attains a global minimizer $u^* \in H^{1/2}(\mathbb{T}_1^2)$! -/
theorem torus_1d_attainment_of_bounded {E_star s w : ℝ}
    (hE : 0 < E_star) (hs : 0 < s)
    (φ : ℝ → ℝ) (hφ_lsc : LowerSemicontinuous φ) (hφ_lb : ∀ g, -w ≤ φ g)
    (h_tilde : Torus2 → ℝ) (d : ℝ)
    {M g_inf : ℝ} (hM : 0 ≤ M)
    (u : ℕ → TorusL2)
    (hsumm : ∀ n, Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u n : Torus2 → ℂ) m‖ ^ 2))
    (hbound : ∀ n, torusHhalfNormSq (u n) ≤ M)
    (h_int_u : ∀ n, Integrable (fun x : Torus2 => φ (((u n : Torus2 → ℂ) x).re + h_tilde x - d)) volume)
    (h_min_seq : Tendsto (fun n => s * U_el_torusL2 E_star (u n) +
        ∫ x : Torus2, φ (((u n : Torus2 → ℂ) x).re + h_tilde x - d)) atTop (nhds g_inf))
    (h_int_star_of_le : ∀ v : TorusL2,
      (∫⁻ x : Torus2, ENNReal.ofReal (φ (((v : Torus2 → ℂ) x).re + h_tilde x - d) + w)) < ⊤ →
      Integrable (fun x : Torus2 => φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)) volume) :
    ∃ u_star : TorusL2,
      Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2) ∧
      torusHhalfNormSq u_star ≤ M ∧
      s * U_el_torusL2 E_star u_star +
        ∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) ≤ g_inf := by
  -- Use s * E_star directly in torus_rellich_kondrachov so s * U_el_torusL2 = U_el_torusL2 (s * E_star)!
  obtain ⟨u_star, φ_sub, hφ_mono, _, h_ae, hsumm_star, hbound_star, hsU_lsc_raw⟩ :=
    torus_rellich_kondrachov (E_star := s * E_star) (mul_nonneg (le_of_lt hs) (le_of_lt hE)) hM u hsumm hbound
  have hsU_eq : ∀ v : TorusL2, U_el_torusL2 (s * E_star) v = s * U_el_torusL2 E_star v := fun v => by
    unfold U_el_torusL2; ring
  have hsU_lsc : s * U_el_torusL2 E_star u_star ≤
      liminf (fun k => s * U_el_torusL2 E_star (u (φ_sub k))) atTop := by
    simpa only [hsU_eq] using hsU_lsc_raw
  let F : ℕ → Torus2 → ENNReal := fun k x =>
    ENNReal.ofReal (φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w)
  let F_star : Torus2 → ENNReal := fun x =>
    ENNReal.ofReal (φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) + w)
  have hF_lsc : ∀ᵐ x : Torus2 ∂volume, F_star x ≤ liminf (fun k => F k x) atTop := by
    filter_upwards [h_ae] with x hx
    have hre : Tendsto (fun k => ((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) atTop
        (nhds (((u_star : Torus2 → ℂ) x).re + h_tilde x - d)) :=
      ((Complex.continuous_re.continuousAt.tendsto.comp hx).add tendsto_const_nhds).sub tendsto_const_nhds
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
    set r := a.toReal
    have hF_pos : 0 < φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) + w := by
      by_contra hle
      have h0 : F_star x = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)
      rw [h0] at ha
      exact not_lt.mpr (bot_le : (0 : ENNReal) ≤ a) ha
    have hr_lt : r < φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) + w := by
      have h1 : ENNReal.ofReal r < F_star x := by rwa [ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hF_pos).mp h1
    have hev_r : ∀ᶠ k in atTop, r < φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w := by
      have hopen : ∀ᶠ g in 𝓝 (((u_star : Torus2 → ℂ) x).re + h_tilde x - d), r - w < φ g :=
        hφ_lsc (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) (r - w) (by linarith)
      filter_upwards [hre.eventually hopen] with k hk
      linarith
    have hev_a : ∀ᶠ k in atTop, a ≤ F k x := by
      filter_upwards [hev_r] with k hk
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hk)
    exact Filter.le_liminf_of_le (by isBoundedDefault) hev_a
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
  have : IsProbabilityMeasure (volume : Measure Torus2) :=
    Measure.pi.instIsProbabilityMeasure _
  have hF_meas : ∀ k, AEMeasurable (F k) volume := fun k => by
    have h1 := ((h_int_u (φ_sub k)).add (integrable_const w)).aemeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable h1
  have hFatou : ∫⁻ x : Torus2, F_star x ≤ liminf (fun k => ∫⁻ x : Torus2, F k x) atTop :=
    le_trans (lintegral_mono_ae hF_lsc) (lintegral_liminf_le' hF_meas)
  have hvol1 : volume (Set.univ : Set Torus2) = 1 := measure_univ
  have hFk_eq : ∀ k, ∫⁻ x : Torus2, F k x =
      ENNReal.ofReal ((∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) + w) := by
    intro k
    have hint_k : Integrable (fun x : Torus2 => φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w) volume :=
      (h_int_u (φ_sub k)).add (integrable_const w)
    have hnn_k : 0 ≤ᵐ[volume] (fun x : Torus2 => φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w) :=
      Filter.Eventually.of_forall fun x => by
        change (0 : ℝ) ≤ φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w
        linarith [hφ_lb (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k hnn_k,
        integral_add (h_int_u (φ_sub k)) (integrable_const w), integral_const]
    simp [Measure.real, hvol1]
  have hsub_lim : Tendsto (fun k => s * U_el_torusL2 E_star (u (φ_sub k)) +
      ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) atTop (nhds g_inf) :=
    h_min_seq.comp hφ_mono.tendsto_atTop
  have hPhi_le : ∀ᶠ k in atTop,
      (∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) + w ≤ g_inf + w + 1 := by
    filter_upwards [hsub_lim.eventually (eventually_lt_nhds (show g_inf < g_inf + 1 by linarith))] with k hk
    have hU_nn : 0 ≤ U_el_torusL2 E_star (u (φ_sub k)) :=
      mul_nonneg (by positivity) (tsum_nonneg fun m => by positivity [torusFreq_nonneg m])
    nlinarith
  have hFstar_fin : ∫⁻ x : Torus2, F_star x < ⊤ := by
    refine lt_of_le_of_lt hFatou ?_
    refine lt_of_le_of_lt (Filter.liminf_le_of_frequently_le' (x := ENNReal.ofReal (g_inf + w + 1)) ?_)
      ENNReal.ofReal_lt_top
    refine hPhi_le.frequently.mono fun k hk => ?_
    rw [hFk_eq k]
    exact ENNReal.ofReal_le_ofReal hk
  have hint_star : Integrable (fun x : Torus2 => φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d)) volume :=
    h_int_star_of_le u_star hFstar_fin
  have hFstar_eq : ∫⁻ x : Torus2, F_star x =
      ENNReal.ofReal ((∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d)) + w) := by
    have hint_s : Integrable (fun x : Torus2 => φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) + w) volume :=
      hint_star.add (integrable_const w)
    have hnn_s : 0 ≤ᵐ[volume] (fun x : Torus2 => φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) + w) :=
      Filter.Eventually.of_forall fun x => by
        change (0 : ℝ) ≤ φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) + w
        linarith [hφ_lb (((u_star : Torus2 → ℂ) x).re + h_tilde x - d)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s hnn_s,
        integral_add hint_star (integrable_const w), integral_const]
    simp [Measure.real, hvol1]
  have hPhi_ge_w : ∀ k, -w ≤ ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) := fun k => by
    have hle : ∫ _ : Torus2, (-w : ℝ) ≤ ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) :=
      integral_mono (integrable_const (-w)) (h_int_u (φ_sub k)) (fun x => hφ_lb _)
    simpa [integral_const, Measure.real, hvol1] using hle
  have hPhi_bdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun k => ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) :=
    ⟨-w, Filter.eventually_map.mpr (Filter.Eventually.of_forall hPhi_ge_w)⟩
  have hPhi_bdd_above : IsBoundedUnder (· ≤ ·) atTop
      (fun k => ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) :=
    ⟨g_inf + 1, Filter.eventually_map.mpr (hPhi_le.mono fun k hk => by linarith)⟩
  have hliminf_ge : -w ≤ liminf (fun k => ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) atTop :=
    Filter.le_liminf_of_le hPhi_bdd_above.isCoboundedUnder_ge
      (Filter.Eventually.of_forall hPhi_ge_w)
  have hPhi_lsc : ∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) ≤
      liminf (fun k => ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) atTop := by
    by_contra hlt
    push Not at hlt
    set c := (liminf (fun k => ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) atTop +
      ∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d)) / 2
    have hc1 : liminf (fun k => ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) atTop < c := by
      dsimp only [c]; linarith
    have hc2 : c < ∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) := by
      dsimp only [c]; linarith
    have hc_pos : 0 < c + w := by linarith
    have hfreq : ∃ᶠ k in atTop, ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) < c :=
      Filter.frequently_lt_of_liminf_lt hPhi_bdd_above.isCoboundedUnder_ge hc1
    have hlim_le : liminf (fun k => ∫⁻ x : Torus2, F k x) atTop ≤ ENNReal.ofReal (c + w) := by
      refine Filter.liminf_le_of_frequently_le' (hfreq.mono fun k hk => ?_)
      rw [hFk_eq k]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hstar_le : ENNReal.ofReal ((∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d)) + w) ≤
        ENNReal.ofReal (c + w) := by
      rw [← hFstar_eq]; exact le_trans hFatou hlim_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (le_of_lt hc_pos)).mp hstar_le
    linarith
  have hU_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k => s * U_el_torusL2 E_star (u (φ_sub k))) :=
    ⟨(0 : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k =>
      mul_nonneg (le_of_lt hs) (mul_nonneg (by positivity)
        (tsum_nonneg fun m => by positivity [torusFreq_nonneg m])))⟩
  have hsum_lsc : s * U_el_torusL2 E_star u_star +
      ∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) ≤ g_inf := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev1 : ∀ᶠ k in atTop,
        liminf (fun k => s * U_el_torusL2 E_star (u (φ_sub k))) atTop - ε / 2 <
          s * U_el_torusL2 E_star (u (φ_sub k)) :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hU_bdd_below
    have hev2 : ∀ᶠ k in atTop,
        liminf (fun k => ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) atTop - ε / 2 <
          ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hPhi_bdd_below
    have hle_lim :
        (liminf (fun k => s * U_el_torusL2 E_star (u (φ_sub k))) atTop - ε / 2) +
        (liminf (fun k => ∫ x : Torus2, φ (((u (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)) atTop - ε / 2) ≤
          g_inf := by
      refine ge_of_tendsto hsub_lim ?_
      filter_upwards [hev1, hev2] with k hk1 hk2
      linarith
    linarith
  exact ⟨u_star, hsumm_star, hbound_star, hsum_lsc⟩

/-- **Theorem 1(d) Uniqueness Implies Differentiability (Pure Mathlib!):**
At any $s_0 > 0$ where the rescaled periodic-cell energy
$g(s) = \inf_{v \in \mathcal{A}} (s \cdot U_{\mathrm{el},1}[v] + \Phi_1[v])$
admits a **unique** global minimizer $u^* \in \mathcal{A}$ (in $L^2(\mathbb{T}^2)$) and minimizers
for sequences $s_n^+ \downarrow s_0$ and $s_n^- \uparrow s_0$ stay bounded in $H^{1/2}(\mathbb{T}^2)$,
the concave function $g$ is differentiable at $s_0$ with exact derivative $g'(s_0) = U_{\mathrm{el},1}[u^*]$!
Consequently, $\Pi^*(L) = L^2 g(L^{-1})$ is differentiable at $L_0 = s_0^{-1}$ and satisfies the
exact periodic virial law $U_{\mathrm{el}, L_0} - 2 U_{\mathrm{adh}, L_0} = L_0 (\Pi^*)'(L_0)$! -/
theorem torus_1d_unique_minimizer_differentiable {E_star s0 w M : ℝ}
    (hE : 0 < E_star) (hs0 : 0 < s0) (hM : 0 ≤ M)
    (φ : ℝ → ℝ) (hφ_lsc : LowerSemicontinuous φ) (hφ_lb : ∀ g, -w ≤ φ g)
    (h_tilde : Torus2 → ℝ) (d : ℝ)
    (Adm : Set TorusL2)
    (hAdm_int : ∀ v ∈ Adm, Integrable (fun x : Torus2 => φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)) volume)
    (hAdm_closed_lsc : ∀ v : TorusL2,
      Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (v : Torus2 → ℂ) m‖ ^ 2) →
      (∫⁻ x : Torus2, ENNReal.ofReal (φ (((v : Torus2 → ℂ) x).re + h_tilde x - d) + w)) < ⊤ →
      v ∈ Adm)
    (g : ℝ → ℝ)
    (hg_glb : ∀ s : ℝ, 0 < s →
      IsGLB ((fun v : TorusL2 => s * U_el_torusL2 E_star v +
        ∫ x : Torus2, φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)) '' Adm) (g s))
    (u_star : TorusL2) (hu_star_mem : u_star ∈ Adm)
    (hu_star_min : g s0 = s0 * U_el_torusL2 E_star u_star +
      ∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d))
    (hu_star_uniq : ∀ v ∈ Adm,
      s0 * U_el_torusL2 E_star v +
        ∫ x : Torus2, φ (((v : Torus2 → ℂ) x).re + h_tilde x - d) ≤ g s0 → v = u_star)
    (h_att_near : ∀ᶠ s in 𝓝 s0, ∃ v ∈ Adm,
      Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (v : Torus2 → ℂ) m‖ ^ 2) ∧
      torusHhalfNormSq v ≤ M ∧
      g s = s * U_el_torusL2 E_star v +
        ∫ x : Torus2, φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)) :
    HasDerivAt g (U_el_torusL2 E_star u_star) s0 ∧
    HasDerivAt (fun L : ℝ => L ^ 2 * g L⁻¹)
      (U_el_torusL2 E_star u_star +
        2 * s0⁻¹ * (∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d))) s0⁻¹ := by
  let Phi : TorusL2 → ℝ := fun v => ∫ x : Torus2, φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)
  let U : TorusL2 → ℝ := fun v => U_el_torusL2 E_star v
  have hPhi_lb : ∀ v ∈ Adm, -w ≤ Phi v := fun v hv => by
    have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
      inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
    have : IsProbabilityMeasure (volume : Measure Torus2) := Measure.pi.instIsProbabilityMeasure _
    have hvol1 : (volume : Measure Torus2) Set.univ = 1 := measure_univ
    have hle : ∫ _ : Torus2, (-w : ℝ) ≤ Phi v :=
      integral_mono (integrable_const (-w)) (hAdm_int v hv) (fun x => hφ_lb _)
    simpa [integral_const, Measure.real, hvol1] using hle
  -- Step 1: g is concave on (0, ∞), hence continuous on (0, ∞) and has left/right derivatives at s0.
  have hg_concave : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g := by
    refine ⟨convex_Ioi (0 : ℝ), ?_⟩
    intro s1 hs1 s2 hs2 a b ha hb hab
    have hs1' : 0 < s1 := hs1
    have hs2' : 0 < s2 := hs2
    have hs_pos : 0 < a * s1 + b * s2 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    apply (hg_glb (a * s1 + b * s2) hs_pos).2
    rintro _ ⟨v, hv, rfl⟩
    have h1 : g s1 ≤ s1 * U v + Phi v := (hg_glb s1 hs1).1 ⟨v, hv, rfl⟩
    have h2 : g s2 ≤ s2 * U v + Phi v := (hg_glb s2 hs2).1 ⟨v, hv, rfl⟩
    have hlin : a * (s1 * U v + Phi v) + b * (s2 * U v + Phi v) =
        (a * s1 + b * s2) * U v + Phi v := by linear_combination Phi v * hab
    simp only [smul_eq_mul]
    nlinarith
  have hg_neg_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun s => -g s) := hg_concave.neg
  obtain ⟨⟨Dp_neg, hDp_neg⟩, ⟨Dm_neg, hDm_neg⟩⟩ :=
    (convexOn_Ioi_one_sided_derivs_and_countable hg_neg_conv).1 s0 hs0
  have hDp : HasDerivWithinAt g (-Dp_neg) (Set.Ici s0) s0 :=
    hDp_neg.neg.congr (fun x _ => by simp) (by simp)
  have hDm : HasDerivWithinAt g (-Dm_neg) (Set.Iic s0) s0 :=
    hDm_neg.neg.congr (fun x _ => by simp) (by simp)
  have hg_cont : ContinuousAt g s0 := by
    have hc_u : ContinuousWithinAt g (Set.Iic s0 ∪ Set.Ici s0) s0 :=
      hDm.continuousWithinAt.union hDp.continuousWithinAt
    rw [Set.Iic_union_Ici] at hc_u
    rwa [continuousWithinAt_univ] at hc_u
  -- Step 2: Tangent inequality for any minimizer v at s > 0:
  -- For s > s0: U v ≤ (g s - g s0) / (s - s0) ≤ U u_star
  -- For 0 < s < s0: U u_star ≤ (g s0 - g s) / (s0 - s) ≤ U v
  have hslope_right : ∀ s : ℝ, s0 < s → ∀ v ∈ Adm, g s = s * U v + Phi v →
      U v ≤ (g s - g s0) / (s - s0) ∧ (g s - g s0) / (s - s0) ≤ U u_star := by
    intro s hss v hv hg_s
    have hgs_le : g s ≤ s * U u_star + Phi u_star := (hg_glb s (lt_trans hs0 hss)).1 ⟨u_star, hu_star_mem, rfl⟩
    have hgs0_le : g s0 ≤ s0 * U v + Phi v := (hg_glb s0 hs0).1 ⟨v, hv, rfl⟩
    have hpos : 0 < s - s0 := sub_pos.mpr hss
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith
  have hslope_left : ∀ s : ℝ, 0 < s → s < s0 → ∀ v ∈ Adm, g s = s * U v + Phi v →
      U u_star ≤ (g s - g s0) / (s - s0) ∧ (g s - g s0) / (s - s0) ≤ U v := by
    intro s hs hss v hv hg_s
    have hgs_le : g s ≤ s * U u_star + Phi u_star := (hg_glb s hs).1 ⟨u_star, hu_star_mem, rfl⟩
    have hgs0_le : g s0 ≤ s0 * U v + Phi v := (hg_glb s0 hs0).1 ⟨v, hv, rfl⟩
    have hneg : s - s0 < 0 := sub_neg.mpr hss
    constructor
    · rw [le_div_iff_of_neg hneg]; linarith
    · rw [div_le_iff_of_neg hneg]; linarith
  -- Step 3: Helper showing that along any sequence s_n → s0 with bounded minimizers v_n,
  -- a subsequence has U(v_{φ k}) → U(u_star)!
  have hsubseq_U_lim : ∀ (sn : ℕ → ℝ) (vn : ℕ → TorusL2),
      Tendsto sn atTop (nhds s0) →
      (∀ n, 0 < sn n) →
      (∀ n, vn n ∈ Adm) →
      (∀ n, Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (vn n : Torus2 → ℂ) m‖ ^ 2)) →
      (∀ n, torusHhalfNormSq (vn n) ≤ M) →
      (∀ n, g (sn n) = sn n * U (vn n) + Phi (vn n)) →
      ∃ φ_sub : ℕ → ℕ, StrictMono φ_sub ∧
        Tendsto (fun k => U (vn (φ_sub k))) atTop (nhds (U u_star)) := by
    intro sn vn hsn_lim hsn_pos hvn_mem hvn_summ hvn_bdd hvn_min
    -- Note U(vn n) is uniformly bounded in [0, (E*/4)*M]
    have hU_bdd : ∀ n, 0 ≤ U (vn n) ∧ U (vn n) ≤ (E_star / 4) * M := fun n => by
      constructor
      · exact mul_nonneg (by positivity) (tsum_nonneg fun m => by positivity [torusFreq_nonneg m])
      · unfold U U_el_torusL2
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hfreq : Summable (fun m : TorusIdx => torusFreq m * ‖mFourierCoeff (vn n : Torus2 → ℂ) m‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun m => by positivity [torusFreq_nonneg m])
            (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (hvn_summ n)
        exact le_trans (hfreq.tsum_le_tsum
          (fun m => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (hvn_summ n)) (hvn_bdd n)
    -- Therefore s0 * U(vn n) + Phi(vn n) = g(sn n) + (s0 - sn n) * U(vn n) → g s0!
    have hseq_lim : Tendsto (fun n => s0 * U (vn n) + Phi (vn n)) atTop (nhds (g s0)) := by
      have h1 : Tendsto (fun n => g (sn n)) atTop (nhds (g s0)) := hg_cont.tendsto.comp hsn_lim
      have h2 : Tendsto (fun n => (s0 - sn n) * U (vn n)) atTop (nhds 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hC : 0 < (E_star / 4) * M + 1 := by positivity
        filter_upwards [(Metric.tendsto_nhds.mp hsn_lim) (ε / ((E_star / 4) * M + 1)) (div_pos hε hC)] with n hn
        rw [Real.dist_eq, sub_zero, abs_mul]
        have hU0 := hU_bdd n
        rw [abs_of_nonneg hU0.1]
        have hsn_dist : |s0 - sn n| < ε / ((E_star / 4) * M + 1) := by
          rw [abs_sub_comm]; simpa [Real.dist_eq] using hn
        calc |s0 - sn n| * U (vn n) ≤ |s0 - sn n| * ((E_star / 4) * M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < (ε / ((E_star / 4) * M + 1)) * ((E_star / 4) * M + 1) :=
              mul_lt_mul_of_pos_right hsn_dist hC
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hC)
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr (fun n => ?_)
      rw [hvn_min n]; ring
    -- Apply torus_rellich_kondrachov with E_star := s0 * E_star to get BOTH U_lsc and s0*U_lsc!
    obtain ⟨v_star, φ_sub, hφ_mono, _, h_ae, hsumm_star, hbound_star, hsU_lsc_raw⟩ :=
      torus_rellich_kondrachov (E_star := s0 * E_star) (mul_nonneg (le_of_lt hs0) (le_of_lt hE)) hM vn hvn_summ hvn_bdd
    have hsU_eq : ∀ v : TorusL2, U_el_torusL2 (s0 * E_star) v = s0 * U v := fun v => by
      unfold U U_el_torusL2; ring
    have hsU_lsc : s0 * U v_star ≤ liminf (fun k => s0 * U (vn (φ_sub k))) atTop := by
      simpa only [hsU_eq] using hsU_lsc_raw
    -- Repeat Fatou on F k x = ofReal (φ (vn(φ k)) + w) to get Phi(v_star) ≤ liminf Phi(vn(φ k))!
    have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
      inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
    have : IsProbabilityMeasure (volume : Measure Torus2) := Measure.pi.instIsProbabilityMeasure _
    have hvol1 : (volume : Measure Torus2) Set.univ = 1 := measure_univ
    let F : ℕ → Torus2 → ENNReal := fun k x =>
      ENNReal.ofReal (φ (((vn (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w)
    let F_star : Torus2 → ENNReal := fun x =>
      ENNReal.ofReal (φ (((v_star : Torus2 → ℂ) x).re + h_tilde x - d) + w)
    have hF_lsc : ∀ᵐ x : Torus2 ∂volume, F_star x ≤ liminf (fun k => F k x) atTop := by
      filter_upwards [h_ae] with x hx
      have hre : Tendsto (fun k => ((vn (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) atTop
          (nhds (((v_star : Torus2 → ℂ) x).re + h_tilde x - d)) :=
        ((Complex.continuous_re.continuousAt.tendsto.comp hx).add tendsto_const_nhds).sub tendsto_const_nhds
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
      set r := a.toReal
      have hF_pos : 0 < φ (((v_star : Torus2 → ℂ) x).re + h_tilde x - d) + w := by
        by_contra hle
        have h0 : F_star x = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)
        rw [h0] at ha; exact not_lt.mpr (bot_le : (0 : ENNReal) ≤ a) ha
      have hr_lt : r < φ (((v_star : Torus2 → ℂ) x).re + h_tilde x - d) + w := by
        have h1 : ENNReal.ofReal r < F_star x := by rwa [ENNReal.ofReal_toReal ha_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hF_pos).mp h1
      have hev_r : ∀ᶠ k in atTop, r < φ (((vn (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w := by
        have hopen : ∀ᶠ g' in 𝓝 (((v_star : Torus2 → ℂ) x).re + h_tilde x - d), r - w < φ g' :=
          hφ_lsc (((v_star : Torus2 → ℂ) x).re + h_tilde x - d) (r - w) (by linarith)
        filter_upwards [hre.eventually hopen] with k hk; linarith
      have hev_a : ∀ᶠ k in atTop, a ≤ F k x := by
        filter_upwards [hev_r] with k hk
        rw [← ENNReal.ofReal_toReal ha_ne_top]; exact ENNReal.ofReal_le_ofReal (le_of_lt hk)
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev_a
    have hF_meas : ∀ k, AEMeasurable (F k) volume := fun k =>
      ENNReal.measurable_ofReal.comp_aemeasurable ((hAdm_int _ (hvn_mem (φ_sub k))).add (integrable_const w)).aemeasurable
    have hFatou : ∫⁻ x : Torus2, F_star x ≤ liminf (fun k => ∫⁻ x : Torus2, F k x) atTop :=
      le_trans (lintegral_mono_ae hF_lsc) (lintegral_liminf_le' hF_meas)
    have hFk_eq : ∀ k, ∫⁻ x : Torus2, F k x = ENNReal.ofReal (Phi (vn (φ_sub k)) + w) := fun k => by
      have hint_k : Integrable (fun x : Torus2 => φ (((vn (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w) volume :=
        (hAdm_int _ (hvn_mem (φ_sub k))).add (integrable_const w)
      have hnn_k : 0 ≤ᵐ[volume] (fun x : Torus2 => φ (((vn (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d) + w) :=
        Filter.Eventually.of_forall fun x => by
          change (0 : ℝ) ≤ φ _ + w; linarith [hφ_lb (((vn (φ_sub k) : Torus2 → ℂ) x).re + h_tilde x - d)]
      dsimp only [F]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k hnn_k,
          integral_add (hAdm_int _ (hvn_mem (φ_sub k))) (integrable_const w), integral_const]
      simp [Phi, Measure.real, hvol1]
    have hsub_lim : Tendsto (fun k => s0 * U (vn (φ_sub k)) + Phi (vn (φ_sub k))) atTop (nhds (g s0)) :=
      hseq_lim.comp hφ_mono.tendsto_atTop
    have hPhi_le : ∀ᶠ k in atTop, Phi (vn (φ_sub k)) + w ≤ g s0 + w + 1 := by
      filter_upwards [hsub_lim.eventually (eventually_lt_nhds (show g s0 < g s0 + 1 by linarith))] with k hk
      nlinarith [(hU_bdd (φ_sub k)).1]
    have hFstar_fin : ∫⁻ x : Torus2, F_star x < ⊤ := by
      refine lt_of_le_of_lt hFatou ?_
      refine lt_of_le_of_lt (Filter.liminf_le_of_frequently_le' (x := ENNReal.ofReal (g s0 + w + 1)) ?_)
        ENNReal.ofReal_lt_top
      exact hPhi_le.frequently.mono fun k hk => by rw [hFk_eq k]; exact ENNReal.ofReal_le_ofReal hk
    have hv_star_mem : v_star ∈ Adm := hAdm_closed_lsc v_star hsumm_star hFstar_fin
    have hFstar_eq : ∫⁻ x : Torus2, F_star x = ENNReal.ofReal (Phi v_star + w) := by
      have hint_s : Integrable (fun x : Torus2 => φ (((v_star : Torus2 → ℂ) x).re + h_tilde x - d) + w) volume :=
        (hAdm_int v_star hv_star_mem).add (integrable_const w)
      have hnn_s : 0 ≤ᵐ[volume] (fun x : Torus2 => φ (((v_star : Torus2 → ℂ) x).re + h_tilde x - d) + w) :=
        Filter.Eventually.of_forall fun x => by
          change (0 : ℝ) ≤ φ _ + w; linarith [hφ_lb (((v_star : Torus2 → ℂ) x).re + h_tilde x - d)]
      dsimp only [F_star]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s hnn_s,
          integral_add (hAdm_int v_star hv_star_mem) (integrable_const w), integral_const]
      simp [Phi, Measure.real, hvol1]
    have hPhi_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k => Phi (vn (φ_sub k))) :=
      ⟨-w, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => hPhi_lb _ (hvn_mem (φ_sub k)))⟩
    have hPhi_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k => Phi (vn (φ_sub k))) :=
      ⟨g s0 + 1, Filter.eventually_map.mpr (hPhi_le.mono fun k hk => by linarith)⟩
    have hliminf_ge : -w ≤ liminf (fun k => Phi (vn (φ_sub k))) atTop :=
      Filter.le_liminf_of_le hPhi_bdd_above.isCoboundedUnder_ge
        (Filter.Eventually.of_forall fun k => hPhi_lb _ (hvn_mem (φ_sub k)))
    have hPhi_lsc : Phi v_star ≤ liminf (fun k => Phi (vn (φ_sub k))) atTop := by
      by_contra hlt; push Not at hlt
      set c := (liminf (fun k => Phi (vn (φ_sub k))) atTop + Phi v_star) / 2
      have hc1 : liminf (fun k => Phi (vn (φ_sub k))) atTop < c := by dsimp only [c]; linarith
      have hc2 : c < Phi v_star := by dsimp only [c]; linarith
      have hc_pos : 0 < c + w := by linarith
      have hfreq : ∃ᶠ k in atTop, Phi (vn (φ_sub k)) < c :=
        Filter.frequently_lt_of_liminf_lt hPhi_bdd_above.isCoboundedUnder_ge hc1
      have hlim_le : liminf (fun k => ∫⁻ x : Torus2, F k x) atTop ≤ ENNReal.ofReal (c + w) :=
        Filter.liminf_le_of_frequently_le' (hfreq.mono fun k hk => by rw [hFk_eq k]; exact ENNReal.ofReal_le_ofReal (by linarith))
      have hstar_le : ENNReal.ofReal (Phi v_star + w) ≤ ENNReal.ofReal (c + w) := by
        rw [← hFstar_eq]; exact le_trans hFatou hlim_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff (le_of_lt hc_pos)).mp hstar_le
      linarith
    have hU_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun k => U (vn (φ_sub k))) :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => (hU_bdd (φ_sub k)).1)⟩
    have hU_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun k => U (vn (φ_sub k))) :=
      ⟨(E_star / 4) * M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => (hU_bdd (φ_sub k)).2)⟩
    have hsum_lsc : s0 * U v_star + Phi v_star ≤ g s0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev1 : ∀ᶠ k in atTop, liminf (fun k => s0 * U (vn (φ_sub k))) atTop - ε / 2 < s0 * U (vn (φ_sub k)) :=
        Filter.eventually_lt_of_lt_liminf (by linarith)
          ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => mul_nonneg (le_of_lt hs0) (hU_bdd (φ_sub k)).1)⟩
      have hev2 : ∀ᶠ k in atTop, liminf (fun k => Phi (vn (φ_sub k))) atTop - ε / 2 < Phi (vn (φ_sub k)) :=
        Filter.eventually_lt_of_lt_liminf (by linarith) hPhi_bdd_below
      have hle_lim :
          (liminf (fun k => s0 * U (vn (φ_sub k))) atTop - ε / 2) +
          (liminf (fun k => Phi (vn (φ_sub k))) atTop - ε / 2) ≤ g s0 := by
        refine ge_of_tendsto hsub_lim ?_
        filter_upwards [hev1, hev2] with k hk1 hk2; linarith
      linarith
    -- Uniqueness forces v_star = u_star!
    have hv_eq : v_star = u_star := hu_star_uniq v_star hv_star_mem hsum_lsc
    rw [hv_eq] at hsU_lsc hPhi_lsc
    have hU_lsc : U u_star ≤ liminf (fun k => U (vn (φ_sub k))) atTop := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hne_s0 : s0 * U u_star - s0 * ε < liminf (fun k => s0 * U (vn (φ_sub k))) atTop := by nlinarith
      have hev : ∀ᶠ k in atTop, s0 * U u_star - s0 * ε < s0 * U (vn (φ_sub k)) :=
        Filter.eventually_lt_of_lt_liminf hne_s0
          ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k => mul_nonneg (le_of_lt hs0) (hU_bdd (φ_sub k)).1)⟩
      have hle_ev : ∀ᶠ k in atTop, U u_star - ε ≤ U (vn (φ_sub k)) := by
        filter_upwards [hev] with k hk
        have : s0 * (U u_star - ε) ≤ s0 * U (vn (φ_sub k)) := by linarith
        exact le_of_mul_le_mul_left this hs0
      have hlim := Filter.le_liminf_of_le hU_bdd_above.isCoboundedUnder_ge hle_ev
      linarith
    -- Now squeeze U(vn(φ k)) → U(u_star): liminf ≥ U(u_star) by hU_lsc, and limsup ≤ U(u_star) by hPhi_lsc + hsub_lim!
    have hU_limsup : limsup (fun k => U (vn (φ_sub k))) atTop ≤ U u_star := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hs0ε : 0 < s0 * ε / 2 := by positivity
      have hev1 : ∀ᶠ k in atTop, s0 * U (vn (φ_sub k)) + Phi (vn (φ_sub k)) < g s0 + s0 * ε / 2 :=
        hsub_lim.eventually (eventually_lt_nhds (by linarith))
      have hev2 : ∀ᶠ k in atTop, Phi u_star - s0 * ε / 2 < Phi (vn (φ_sub k)) :=
        Filter.eventually_lt_of_lt_liminf (by linarith [hPhi_lsc]) hPhi_bdd_below
      refine Filter.limsup_le_of_le hU_bdd_below.isCoboundedUnder_le ?_
      filter_upwards [hev1, hev2] with k hk1 hk2
      have hle' : s0 * U (vn (φ_sub k)) ≤ s0 * (U u_star + ε) := by linarith [hu_star_min]
      exact le_of_mul_le_mul_left hle' hs0
    refine ⟨φ_sub, hφ_mono, tendsto_of_le_liminf_of_limsup_le hU_lsc hU_limsup
      hU_bdd_above hU_bdd_below⟩
  -- Step 4: Squeeze both one-sided derivatives of concave g at s0 to U u_star!
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h_att_near
  -- Right sequence s_n = s0 + δ / (2 * (n + 1)) ↓ s0
  let sR : ℕ → ℝ := fun n => s0 + δ / (2 * ((n : ℝ) + 1))
  have hsR_gt : ∀ n, s0 < sR n := fun n => by
    dsimp only [sR]; linarith [show 0 < δ / (2 * ((n : ℝ) + 1)) by positivity]
  have hsR_near : ∀ n, dist (sR n) s0 < δ := fun n => by
    dsimp only [sR]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    have h2 : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_self hδ_pos h2
  have hsR_lim : Tendsto sR atTop (nhds s0) := by
    have h0 : Tendsto (fun n : ℕ => δ / (2 * ((n : ℝ) + 1))) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul := hinv.const_mul (δ / 2)
      rw [mul_zero] at hmul
      refine hmul.congr (fun n => ?_); field_simp
    simpa using tendsto_const_nhds.add h0
  choose vR hvR_mem hvR_summ hvR_bdd hvR_min using fun n => hδ (hsR_near n)
  obtain ⟨φR, hφR_mono, hUR_lim⟩ :=
    hsubseq_U_lim sR vR hsR_lim (fun n => lt_trans hs0 (hsR_gt n)) hvR_mem hvR_summ hvR_bdd hvR_min
  have hDp_eq : -Dp_neg = U u_star := by
    have hslope_lim : Tendsto (fun k => (g (sR (φR k)) - g s0) / (sR (φR k) - s0)) atTop (nhds (-Dp_neg)) := by
      have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hDp)
      have hcomp : Tendsto (fun k => sR (φR k)) atTop (𝓝[Set.Ici s0 \ {s0}] s0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hsR_lim.comp hφR_mono.tendsto_atTop,
          Filter.Eventually.of_forall fun k => ⟨le_of_lt (hsR_gt (φR k)), ne_of_gt (hsR_gt (φR k))⟩⟩
      refine (ht.comp hcomp).congr (fun k => by simp [Function.comp, slope_def_field])
    have hle1 : U u_star ≤ -Dp_neg :=
      le_of_tendsto_of_tendsto hUR_lim hslope_lim (Filter.Eventually.of_forall fun k =>
        (hslope_right (sR (φR k)) (hsR_gt (φR k)) (vR (φR k)) (hvR_mem (φR k)) (hvR_min (φR k))).1)
    have hle2 : -Dp_neg ≤ U u_star :=
      le_of_tendsto hslope_lim (Filter.Eventually.of_forall fun k =>
        (hslope_right (sR (φR k)) (hsR_gt (φR k)) (vR (φR k)) (hvR_mem (φR k)) (hvR_min (φR k))).2)
    linarith
  -- Left sequence s_n = s0 - (min δ s0) / (2 * (n + 1)) ↑ s0
  set η := min δ s0
  have hη_pos : 0 < η := lt_min hδ_pos hs0
  let sL : ℕ → ℝ := fun n => s0 - η / (2 * ((n : ℝ) + 1))
  have hsL_lt : ∀ n, sL n < s0 := fun n => by dsimp only [sL]; linarith [show 0 < η / (2 * ((n : ℝ) + 1)) by positivity]
  have hsL_pos : ∀ n, 0 < sL n := fun n => by
    dsimp only [sL]
    have h2 : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : η / (2 * ((n : ℝ) + 1)) < η := div_lt_self hη_pos h2
    linarith [min_le_right δ s0]
  have hsL_near : ∀ n, dist (sL n) s0 < δ := fun n => by
    dsimp only [sL]; rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    have h2 : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact lt_of_lt_of_le (div_lt_self hη_pos h2) (min_le_left δ s0)
  have hsL_lim : Tendsto sL atTop (nhds s0) := by
    have h0 : Tendsto (fun n : ℕ => η / (2 * ((n : ℝ) + 1))) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul := hinv.const_mul (η / 2)
      rw [mul_zero] at hmul
      refine hmul.congr (fun n => ?_); field_simp
    simpa using tendsto_const_nhds.sub h0
  choose vL hvL_mem hvL_summ hvL_bdd hvL_min using fun n => hδ (hsL_near n)
  obtain ⟨φL, hφL_mono, hUL_lim⟩ :=
    hsubseq_U_lim sL vL hsL_lim hsL_pos hvL_mem hvL_summ hvL_bdd hvL_min
  have hDm_eq : -Dm_neg = U u_star := by
    have hslope_lim : Tendsto (fun k => (g (sL (φL k)) - g s0) / (sL (φL k) - s0)) atTop (nhds (-Dm_neg)) := by
      have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hDm)
      have hcomp : Tendsto (fun k => sL (φL k)) atTop (𝓝[Set.Iic s0 \ {s0}] s0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hsL_lim.comp hφL_mono.tendsto_atTop,
          Filter.Eventually.of_forall fun k => ⟨le_of_lt (hsL_lt (φL k)), ne_of_lt (hsL_lt (φL k))⟩⟩
      refine (ht.comp hcomp).congr (fun k => by simp [Function.comp, slope_def_field])
    have hle1 : U u_star ≤ -Dm_neg :=
      ge_of_tendsto hslope_lim (Filter.Eventually.of_forall fun k =>
        (hslope_left (sL (φL k)) (hsL_pos (φL k)) (hsL_lt (φL k)) (vL (φL k)) (hvL_mem (φL k)) (hvL_min (φL k))).1)
    have hle2 : -Dm_neg ≤ U u_star :=
      le_of_tendsto_of_tendsto hslope_lim hUL_lim (Filter.Eventually.of_forall fun k =>
        (hslope_left (sL (φL k)) (hsL_pos (φL k)) (hsL_lt (φL k)) (vL (φL k)) (hvL_mem (φL k)) (hvL_min (φL k))).2)
    linarith
  -- Step 5: Combine left and right derivatives into HasDerivAt g (U u_star) s0 and chain-rule for Π*(L)!
  have hg_deriv : HasDerivAt g (U u_star) s0 := by
    rw [hDp_eq] at hDp
    rw [hDm_eq] at hDm
    have huniv : HasDerivWithinAt g (U u_star) Set.univ s0 := by
      rw [← Set.Iic_union_Ici (a := s0)]
      exact hDm.union hDp
    exact hasDerivWithinAt_univ.mp huniv
  refine ⟨hg_deriv, ?_⟩
  have hs0_ne : s0 ≠ 0 := ne_of_gt hs0
  have hinv_ne : s0⁻¹ ≠ 0 := inv_ne_zero hs0_ne
  have hinv_d : HasDerivAt (fun L : ℝ => L⁻¹) (-(s0⁻¹ ^ 2)⁻¹) s0⁻¹ := by
    simpa [inv_pow] using hasDerivAt_inv hinv_ne
  have hg_inv : HasDerivAt (fun L : ℝ => g L⁻¹) (U u_star * (-(s0 ^ 2))) s0⁻¹ := by
    have hc := HasDerivAt.comp (h := fun L : ℝ => L⁻¹) (h₂ := g) s0⁻¹ (by simpa [inv_inv] using hg_deriv) hinv_d
    have hrew : U u_star * -(s0⁻¹ ^ 2)⁻¹ = U u_star * -(s0 ^ 2) := by rw [inv_pow, inv_inv]
    rw [← hrew]
    exact hc
  have hsq : HasDerivAt (fun L : ℝ => L ^ 2) (2 * s0⁻¹) s0⁻¹ := by
    simpa [pow_one] using hasDerivAt_pow 2 s0⁻¹
  have hprod := hsq.mul hg_inv
  convert hprod using 1
  rw [inv_inv, hu_star_min]
  field_simp [hs0_ne]
  ring

end AdhesionContactLaw
