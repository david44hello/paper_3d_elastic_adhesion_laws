-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.MeasurableEnergy
public import AdhesionContactLaw.Proofs.PatchScaling
public import AdhesionContactLaw.Proofs.SharpCurve
public import AdhesionContactLaw.Proofs.DistributionalRadial
public import AdhesionContactLaw.Paper.FlatPunch
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

namespace AdhesionContactLaw

/-!
# Theorem 1(c): Sharp-JKR Two-Parameter Scaling, Explicit $C^1$ Curve Construction,
# Harmonic Extension & Shifted Origin (Covering Singular $\alpha \le 1$ & Distributional Profiles!)

Derives the two-parameter pullback identity $\mathcal{E}(\lambda_1, \lambda_2) = \lambda_1 \varphi(\lambda_2/\lambda_1)$,
constructs the $C^1$ trace-extension curve $w(r) = w_1 + \int_1^r t^{-1} \mathrm{dilateH}(t^{-1}, g)\,dt$
in $\dot{H}^{1/2}$ (`Proofs/SharpCurve.lean`), constructs the Hilbert-space harmonic extension
$T_1 = P_{K_\Omega^\perp}$, derives the $C^1$ profile derivative and its traction pairing
$B_{\mathrm{el}}(u_0, g_{\mathrm{ext}})$ with FULL trace identification $u_0|_\Omega = d - h$,
$g_{\mathrm{ext}}|_\Omega = r_h$, minimal energy $U_{\mathrm{el}}[u_0] = \varphi(1)$, and actual
area `volume.real Ω` for EVERY shifted origin $x_0 \in \mathbb{R}^2$:
- `thm_1c_general_Hhalf`: derives the ray identity from the distributional derivative by Friedrichs approximation
  (the ACL-on-rays characterization of distributional radial derivatives);
- `thm_1c_shifted_from_Hhalf_profile`: proves `RayACProperty` unconditionally for every
  $h \in C^0(U) \cap C^1(U \setminus \{p_0\})$ with ARBITRARY singular point $p_0 \in \mathbb{R}^2$
  and ARBITRARY origin $x_0 \in \mathbb{R}^2$ (covering shifted cones $h(x) = |x|$ at every $x_0$!);
- `thm_1c_homogeneous_complete` (in `Subcritical.lean`): covers every positively $\alpha$-homogeneous
  profile ($\alpha > 0$) without any `w`, `w'`, or `C¹(ℝ²)` hypothesis.
-/

/-- Actual two-parameter Dirichlet minimum on $\lambda_1 \Omega$ with profile $h(\lambda_2^{-1} \cdot)$. -/
noncomputable def E_twoParam (E : ℝ) (Ω : Set R2) (h : R2 → ℝ) (d lam1 lam2 : ℝ) : ℝ :=
  sInf (traceValues E (lam1 • Ω) (fun x => h (lam2⁻¹ • x)) d)

/-- Fixed-domain pullback Dirichlet minimum on $\Omega$ with profile $h(r^{-1} \cdot)$. -/
noncomputable def E_pullback (E : ℝ) (Ω : Set R2) (h : R2 → ℝ) (d r : ℝ) : ℝ :=
  sInf (traceValues E Ω (fun x => h (r⁻¹ • x)) d)

/-- **Exact two-parameter pullback identity (Theorem 1(c), Steps 1–2):**
For any open patch $\Omega$ and all $\lambda_1, \lambda_2 > 0$,
$\mathcal{E}(\lambda_1, \lambda_2) = \lambda_1 \cdot \varphi(\lambda_2 / \lambda_1)$. -/
theorem E_twoParam_eq_mul_pullback {E : ℝ} (_hE : 0 < E) {Ω : Set R2} (ho : IsOpen Ω)
    (h : R2 → ℝ) (d : ℝ) {lam1 lam2 : ℝ} (h1 : 0 < lam1) (_h2 : 0 < lam2) :
    E_twoParam E Ω h d lam1 lam2 = lam1 * E_pullback E Ω h d (lam2 / lam1) := by
  have hto : IsOpen (lam1 • Ω) := (Homeomorph.smulOfNeZero lam1 h1.ne').isOpenMap Ω ho
  have hset : traceValues E (lam1 • Ω) (fun x => h (lam2⁻¹ • x)) d =
      lam1 • traceValues E Ω (fun x => h ((lam2 / lam1)⁻¹ • x)) d := by
    ext y
    simp only [Set.mem_smul_set, smul_eq_mul, traceValues, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, ht, rfl⟩
      let w : R2 → ℝ := dilate lam1 v
      have hw : FiniteField w := (dilation_motion h1).finite hv
      have htw : ∀ᵐ x ∂volume.restrict Ω, w x = d - h ((lam2 / lam1)⁻¹ • x) := by
        apply (ae_restrict_iff' ho.measurableSet).mpr
        filter_upwards [(Measure.quasiMeasurePreserving_smul volume h1.ne').ae
          ((ae_restrict_iff' hto.measurableSet).mp ht)] with x hx hmem
        have hx' := hx (Set.smul_mem_smul_set hmem)
        change v (lam1 • x) = d - h ((lam2 / lam1)⁻¹ • x)
        rw [hx']
        congr 2
        rw [inv_div, smul_smul, div_eq_mul_inv, mul_comm lam1 lam2⁻¹]
      refine ⟨U_el E w, ⟨w, hw, htw, rfl⟩, ?_⟩
      rw [U_el_dilate E v h1]
      field_simp [h1.ne']
    · rintro ⟨_, ⟨w, hw, htw, rfl⟩, rfl⟩
      let v : R2 → ℝ := dilate lam1⁻¹ w
      have hv : FiniteField v := (dilation_motion (inv_pos.mpr h1)).finite hw
      have htv : ∀ᵐ x ∂volume.restrict (lam1 • Ω), v x = d - h (lam2⁻¹ • x) := by
        apply (ae_restrict_iff' hto.measurableSet).mpr
        filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr h1).ne').ae
          ((ae_restrict_iff' ho.measurableSet).mp htw)] with x hx hmem
        obtain ⟨z, hz, rfl⟩ := hmem
        simp only [inv_smul_smul₀ h1.ne'] at hx
        change w (lam1⁻¹ • (lam1 • z)) = d - h (lam2⁻¹ • (lam1 • z))
        rw [inv_smul_smul₀ h1.ne', hx hz]
        congr 2
        rw [inv_div, smul_smul, div_eq_mul_inv, mul_comm lam1 lam2⁻¹]
      refine ⟨v, hv, htv, ?_⟩
      rw [U_el_dilate E w (inv_pos.mpr h1), inv_inv]
  unfold E_twoParam E_pullback
  rw [hset, Real.sInf_smul_of_nonneg h1.le]
  simp [smul_eq_mul]

/-- Closed subspace $K_\Omega = \{u \in \dot{H}^{1/2} : u = 0 \text{ a.e. on }\Omega\}$. -/
noncomputable def zeroOnSubspace {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤) :
    Submodule ℝ HdotHalf :=
  (HdotHalf.restrictLp2CLM D hf).ker

theorem zeroOnSubspace_isClosed {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤) :
    IsClosed (zeroOnSubspace D hf : Set HdotHalf) :=
  (HdotHalf.restrictLp2CLM D hf).isClosed_ker

/-- **Bounded linear $\dot{H}^{1/2}$-harmonic extension operator $T_1 = I - P_{K_\Omega}$:**
projects every $w \in \dot{H}^{1/2}(\mathbb{R}^2)$ onto the unique minimal-energy field
agreeing with $w$ a.e. on $\Omega$. -/
noncomputable def harmonicExt {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤) :
    HdotHalf →L[ℝ] HdotHalf := by
  haveI : CompleteSpace HdotHalf := HdotHalf.completeSpace_HdotHalf D
  haveI : CompleteSpace (zeroOnSubspace D hf) :=
    (zeroOnSubspace_isClosed D hf).completeSpace_coe
  exact ContinuousLinearMap.id ℝ HdotHalf - (zeroOnSubspace D hf).starProjection

theorem harmonicExt_sub_mem_ker {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤) (w : HdotHalf) :
    w - harmonicExt D hf w ∈ zeroOnSubspace D hf := by
  have : CompleteSpace HdotHalf := HdotHalf.completeSpace_HdotHalf D
  have : CompleteSpace (zeroOnSubspace D hf) :=
    (zeroOnSubspace_isClosed D hf).completeSpace_coe
  have heq : w - harmonicExt D hf w = (zeroOnSubspace D hf).starProjection w := by
    change w - (w - (zeroOnSubspace D hf).starProjection w) = _
    exact sub_sub_cancel _ _
  rw [heq]
  exact (zeroOnSubspace D hf).starProjection_apply_mem w

theorem harmonicExt_orth_ker {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤)
    (w : HdotHalf) {z : HdotHalf} (hz : z ∈ zeroOnSubspace D hf) :
    inner ℝ (harmonicExt D hf w) z = 0 := by
  have : CompleteSpace HdotHalf := HdotHalf.completeSpace_HdotHalf D
  have : CompleteSpace (zeroOnSubspace D hf) :=
    (zeroOnSubspace_isClosed D hf).completeSpace_coe
  have heq : harmonicExt D hf w = w - (zeroOnSubspace D hf).starProjection w := rfl
  rw [heq]
  exact Submodule.starProjection_inner_eq_zero w z hz

theorem harmonicExt_same_trace {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤) (w : HdotHalf) :
    (HdotHalf.toLp4 (harmonicExt D hf w) : R2 → ℝ) =ᵐ[volume.restrict Ω]
      (HdotHalf.toLp4 w : R2 → ℝ) := by
  have hker : HdotHalf.restrictLp2CLM D hf (w - harmonicExt D hf w) = 0 :=
    harmonicExt_sub_mem_ker D hf w
  have heq : HdotHalf.restrictLp2CLM D hf (harmonicExt D hf w) =
      HdotHalf.restrictLp2CLM D hf w := by
    rw [map_sub, sub_eq_zero] at hker; exact hker.symm
  have hcoe : (HdotHalf.restrictLp2CLM D hf (harmonicExt D hf w) : R2 → ℝ) =ᵐ[volume.restrict Ω]
      (HdotHalf.restrictLp2CLM D hf w : R2 → ℝ) := by rw [heq]
  filter_upwards [HdotHalf.restrictLp2CLM_coeFn D hf (harmonicExt D hf w),
    HdotHalf.restrictLp2CLM_coeFn D hf w, hcoe] with x h1 h2 h3
  rw [← h1, h3, h2]

theorem harmonicExt_inner_eq {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤) (u v : HdotHalf) :
    inner ℝ (harmonicExt D hf u) (harmonicExt D hf v) = inner ℝ (harmonicExt D hf u) v := by
  have h0 : inner ℝ (harmonicExt D hf u) (v - harmonicExt D hf v) = 0 :=
    harmonicExt_orth_ker D hf u (harmonicExt_sub_mem_ker D hf v)
  rw [inner_sub_right] at h0
  linarith

theorem harmonicExt_isLeast {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤)
    {g : R2 → ℝ} (w : HdotHalf)
    (hw_tr : (HdotHalf.toLp4 w : R2 → ℝ) =ᵐ[volume.restrict Ω] g) :
    IsLeast (traceValues E Ω (fun x => -g x) 0) ((E / 4) * ‖harmonicExt D hf w‖ ^ 2) := by
  let u := harmonicExt D hf w
  have hu_field : FiniteField (HdotHalf.reprFunc u) :=
    ⟨HdotHalf.reprFunc_measurable u, HdotHalf.reprFunc_memLp u,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable u)
        (HdotHalf.reprFunc_ae_eq u)⟩
  have hu_tr : ∀ᵐ x ∂volume.restrict Ω, HdotHalf.reprFunc u x = 0 - -g x := by
    filter_upwards [ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq u),
      harmonicExt_same_trace D hf w, hw_tr] with x h1 h2 h3
    rw [h1, h2, h3]; ring
  have hu_val : U_el E (HdotHalf.reprFunc u) = (E / 4) * ‖u‖ ^ 2 :=
    HdotHalf.U_el_eq_of_ae_toLp4 hE.le (HdotHalf.reprFunc_ae_eq u)
  refine ⟨⟨HdotHalf.reprFunc u, hu_field, hu_tr, hu_val⟩, ?_⟩
  rintro _ ⟨v_fn, hv_field, hv_tr, rfl⟩
  obtain ⟨v, hv⟩ := HdotHalf.exists_HdotHalf_of_func hv_field.1 hv_field.2.1 hv_field.2.2
  have hv_val : U_el E v_fn = (E / 4) * ‖v‖ ^ 2 :=
    HdotHalf.U_el_eq_of_ae_toLp4 hE.le hv.symm
  rw [hv_val]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hdiff_ker : v - u ∈ zeroOnSubspace D hf := by
    change HdotHalf.restrictLp2CLM D hf (v - u) = 0
    apply Lp.ext
    filter_upwards [HdotHalf.restrictLp2CLM_coeFn D hf (v - u),
      Lp.coeFn_zero ℝ 2 (volume.restrict Ω),
      ae_restrict_of_ae (HdotHalf.toLp4_sub v u ▸ Lp.coeFn_sub (HdotHalf.toLp4 v) (HdotHalf.toLp4 u)),
      ae_restrict_of_ae hv, hv_tr, harmonicExt_same_trace D hf w, hw_tr] with x h1 h0 hsub hv' htrv htr_u htr_w
    simp only [Pi.sub_apply] at hsub
    have hzero : ((0 : Lp ℝ 2 (volume.restrict Ω)) : R2 → ℝ) x = 0 := h0
    rw [h1, hzero, hsub, hv', htrv, htr_u, htr_w]; ring
  have h0 : inner ℝ u (v - u) = 0 := harmonicExt_orth_ker D hf w hdiff_ker
  have hpyth : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖v - u‖ ^ 2 := by
    have : v = u + (v - u) := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real, h0]; ring
  linarith [sq_nonneg ‖v - u‖]

/-- **Hilbert-space $C^1$ profile derivative of `E_pullback` (discharges P6, P7, P8):**
For any curve $r \mapsto w(r) \in \dot{H}^{1/2}$ extending $d - h(r^{-1}\cdot)$ on $\Omega$
that is differentiable near $1$ with continuous derivative $w'$ at $1$, the fixed-domain
pullback energy $\varphi(r) = \mathrm{E\_pullback}(E, \Omega, h, d, r)$ is differentiable
near $1$ with derivative $\varphi'(r) = \frac{E^*}{2}\langle T_1 w(r), w'(r)\rangle$,
continuous at $r = 1$, and equal to $B_{\mathrm{el}}(T_1 w(1), w'(1))$ at $r = 1$! -/
theorem E_pullback_hasDerivAt {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hf : volume Ω < ⊤)
    {h : R2 → ℝ} {d : ℝ} {w w' : ℝ → HdotHalf}
    (hw_tr : ∀ᶠ r in 𝓝 (1 : ℝ),
      (HdotHalf.toLp4 (w r) : R2 → ℝ) =ᵐ[volume.restrict Ω] fun x => d - h (r⁻¹ • x))
    (hw_deriv : ∀ᶠ r in 𝓝 (1 : ℝ), HasDerivAt w (w' r) r)
    (hw'_cont : ContinuousAt w' 1) :
    (∀ᶠ r in 𝓝 (1 : ℝ),
      HasDerivAt (E_pullback E Ω h d) ((E / 2) * inner ℝ (harmonicExt D hf (w r)) (w' r)) r) ∧
    ContinuousAt (fun r => (E / 2) * inner ℝ (harmonicExt D hf (w r)) (w' r)) 1 ∧
    (E / 2) * inner ℝ (harmonicExt D hf (w 1)) (w' 1) =
      B_el E (HdotHalf.reprFunc (harmonicExt D hf (w 1))) (HdotHalf.reprFunc (w' 1)) := by
  let T := harmonicExt D hf
  have hval : ∀ᶠ r in 𝓝 (1 : ℝ), E_pullback E Ω h d r = (E / 4) * ‖T (w r)‖ ^ 2 := by
    filter_upwards [hw_tr] with r hr
    have hleast := harmonicExt_isLeast D hf (g := fun x => d - h (r⁻¹ • x)) (w r) hr
    have hset : traceValues E Ω (fun x => h (r⁻¹ • x)) d =
        traceValues E Ω (fun x => -(d - h (r⁻¹ • x))) 0 := by
      unfold traceValues
      congr 1; ext v; simp only [zero_sub, neg_neg]
    unfold E_pullback
    rw [hset]
    exact hleast.csInf_eq
  have hderiv_near : ∀ᶠ r in 𝓝 (1 : ℝ),
      HasDerivAt (E_pullback E Ω h d) ((E / 2) * inner ℝ (T (w r)) (w' r)) r := by
    filter_upwards [hw_deriv, hval.eventually_nhds] with r hr_d hr_val
    have hTw : HasDerivAt (fun s => T (w s)) (T (w' r)) r := T.hasFDerivAt.comp_hasDerivAt r hr_d
    have hsq : HasDerivAt (fun s => (E / 4) * ‖T (w s)‖ ^ 2)
        ((E / 4) * (2 * inner ℝ (T (w r)) (T (w' r)))) r :=
      (hTw.norm_sq).const_mul (E / 4)
    have hsq' : HasDerivAt (fun s => (E / 4) * ‖T (w s)‖ ^ 2)
        ((E / 2) * inner ℝ (T (w r)) (w' r)) r := by
      convert hsq using 1
      have hinner := harmonicExt_inner_eq D hf (w r) (w' r)
      change (E / 2) * inner ℝ (harmonicExt D hf (w r)) (w' r) =
        (E / 4) * (2 * inner ℝ (harmonicExt D hf (w r)) (harmonicExt D hf (w' r)))
      rw [hinner]
      ring
    exact hsq'.congr_of_eventuallyEq hr_val
  have hw_cont : ContinuousAt w 1 := hw_deriv.self_of_nhds.continuousAt
  have hcont_d : ContinuousAt (fun r => (E / 2) * inner ℝ (T (w r)) (w' r)) 1 :=
    continuousAt_const.mul ((T.continuous.continuousAt.comp hw_cont).inner hw'_cont)
  have hB_eq : (E / 2) * inner ℝ (T (w 1)) (w' 1) =
      B_el E (HdotHalf.reprFunc (T (w 1))) (HdotHalf.reprFunc (w' 1)) := by
    exact (HdotHalf.B_el_eq_inner_of_ae_toLp4 hE (HdotHalf.reprFunc_measurable _)
      (HdotHalf.reprFunc_measurable _) (HdotHalf.reprFunc_ae_eq _) (HdotHalf.reprFunc_ae_eq _)).symm
  exact ⟨hderiv_near, hcont_d, hB_eq⟩

/-- **Trace identification of the profile curve derivative:**
If $h \in C^1(\mathbb{R}^2)$, $\Omega \subset \mathbb{R}^2$ is bounded and measurable, and
$w : \mathbb{R} \to \dot{H}^{1/2}$ is differentiable at $r = 1$ with trace
$w(r)|_\Omega = d - h(r^{-1} \mathbf{x})$ for $r$ near $1$, then the trace of the derivative
$w'(1)$ on $\Omega$ equals $\mathbf{x} \cdot \nabla h(\mathbf{x})$ almost everywhere! -/
theorem trace_deriv_eq_radial_grad {E d : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω : Set R2} (hm : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)
    {h : R2 → ℝ} (hh : ContDiff ℝ 1 h)
    {w : ℝ → HdotHalf} {w₁ : HdotHalf}
    (hw_tr : ∀ᶠ r in 𝓝 (1 : ℝ),
      (HdotHalf.toLp4 (w r) : R2 → ℝ) =ᵐ[volume.restrict Ω] fun x => d - h (r⁻¹ • x))
    (hw_deriv : HasDerivAt w w₁ 1) :
    HdotHalf.reprFunc w₁ =ᵐ[volume.restrict Ω] fun x => fderiv ℝ h x x := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  let R_op := HdotHalf.restrictLp2CLM D hf
  have hR_deriv : HasDerivAt (fun r => R_op (w r)) (R_op w₁) 1 :=
    R_op.hasFDerivAt.comp_hasDerivAt 1 hw_deriv
  -- Bound ‖fderiv ℝ h‖ on a closed ball containing Ω
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : R2)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩ_ball : Ω ⊆ Metric.closedBall (0 : R2) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hcd_cont : Continuous (fun y : R2 => ‖fderiv ℝ h y‖) :=
    (hh.continuous_fderiv one_ne_zero).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : R2) R).exists_bound_of_continuousOn hcd_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ y ∈ Metric.closedBall (0 : R2) R, ‖fderiv ℝ h y‖ ≤ M := fun y hy => by
    have h1 := hM₀ y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M₀ 0)
  -- Sequence r_n = 1 + 1 / (n + 2) → 1
  let rn : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 2)
  have hrn_tend : Tendsto rn atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n => ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      ring
    simpa [rn] using tendsto_const_nhds.add hinv
  have hrn_gt1 : ∀ n : ℕ, 1 < rn n := fun n => by
    unfold rn; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hdiff_tend : Tendsto (fun n : ℕ => (rn n - 1)⁻¹ • (R_op (w (rn n)) - R_op (w 1)))
      atTop (𝓝 (R_op w₁)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hR_deriv
    have hmem : ∀ n : ℕ, rn n ≠ 1 := fun n => (hrn_gt1 n).ne'
    have ht := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
      (Eventually.of_forall hmem))
    exact ht.congr fun n => by simp [slope_def_module]
  -- Define the radial gradient target g(x) = fderiv ℝ h x x in L²(Ω)
  let g : R2 → ℝ := fun x => fderiv ℝ h x x
  have hg_cont : Continuous g := (hh.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hg_memLp : MemLp g 2 (volume.restrict Ω) := by
    refine MemLp.of_bound hg_cont.aestronglyMeasurable (M * R) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hxB : x ∈ Metric.closedBall (0 : R2) R := hΩ_ball hx
    have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
    calc ‖g x‖ = ‖fderiv ℝ h x x‖ := rfl
      _ ≤ ‖fderiv ℝ h x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * R := mul_le_mul (hM_bound x hxB) hx_le (norm_nonneg _) hM_nn
  -- Difference quotients q_n(x) = (rn n - 1)⁻¹ * (h x - h ((rn n)⁻¹ • x))
  let qn : ℕ → R2 → ℝ := fun n x => (rn n - 1)⁻¹ * (h x - h ((rn n)⁻¹ • x))
  have hqn_bound : ∀ n : ℕ, ∀ x ∈ Ω, ‖qn n x‖ ≤ M * R := by
    intro n x hx
    have hxB : x ∈ Metric.closedBall (0 : R2) R := hΩ_ball hx
    have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
    have hrn_pos : 0 < rn n := lt_trans zero_lt_one (hrn_gt1 n)
    have hinv_le1 : (rn n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hrn_gt1 n).le
    have hinv_nn : 0 ≤ (rn n)⁻¹ := (inv_pos.mpr hrn_pos).le
    have hrxB : (rn n)⁻¹ • x ∈ Metric.closedBall (0 : R2) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hinv_nn]
      calc (rn n)⁻¹ * ‖x‖ ≤ 1 * R := mul_le_mul hinv_le1 hx_le (norm_nonneg _) zero_le_one
        _ = R := one_mul R
    have hmvt : ‖h x - h ((rn n)⁻¹ • x)‖ ≤ M * ‖x - (rn n)⁻¹ • x‖ :=
      (convex_closedBall (0 : R2) R).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hh.differentiable one_ne_zero y) hM_bound hrxB hxB
    have hsub_x : x - (rn n)⁻¹ • x = (1 - (rn n)⁻¹) • x := by rw [sub_smul, one_smul]
    have h1sub : 0 ≤ 1 - (rn n)⁻¹ := sub_nonneg.mpr hinv_le1
    have hfac_le : (rn n - 1)⁻¹ * (1 - (rn n)⁻¹) ≤ 1 := by
      have hne : rn n - 1 ≠ 0 := sub_ne_zero.mpr (hrn_gt1 n).ne'
      have heq : (rn n - 1)⁻¹ * (1 - (rn n)⁻¹) = (rn n)⁻¹ := by
        field_simp [hne, hrn_pos.ne']
      rw [heq]; exact hinv_le1
    unfold qn
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hrn_gt1 n).le))]
    calc (rn n - 1)⁻¹ * ‖h x - h ((rn n)⁻¹ • x)‖
        ≤ (rn n - 1)⁻¹ * (M * ‖x - (rn n)⁻¹ • x‖) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (sub_nonneg.mpr (hrn_gt1 n).le))
      _ = ((rn n - 1)⁻¹ * (1 - (rn n)⁻¹)) * (M * ‖x‖) := by
          rw [hsub_x, norm_smul, Real.norm_of_nonneg h1sub]; ring
      _ ≤ 1 * (M * R) := mul_le_mul hfac_le
          (mul_le_mul_of_nonneg_left hx_le hM_nn) (by positivity) zero_le_one
      _ = M * R := one_mul _
  have hqn_tend : ∀ x : R2, Tendsto (fun n => qn n x) atTop (𝓝 (g x)) := by
    intro x
    have hinv_d : HasDerivAt (fun r : ℝ => r⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hsmul_d : HasDerivAt (fun r : ℝ => r⁻¹ • x) ((-1 : ℝ) • x) 1 :=
      hinv_d.smul_const x
    have hcomp_d : HasDerivAt (fun r : ℝ => h (r⁻¹ • x)) (fderiv ℝ h x ((-1 : ℝ) • x)) 1 := by
      have h1 : HasFDerivAt h (fderiv ℝ h x) ((1 : ℝ)⁻¹ • x) := by
        simpa using (hh.differentiable one_ne_zero x).hasFDerivAt
      exact h1.comp_hasDerivAt (1 : ℝ) hsmul_d
    have hneg_d : HasDerivAt (fun r : ℝ => d - h (r⁻¹ • x)) (fderiv ℝ h x x) 1 := by
      have h1 := hcomp_d.const_sub d
      convert h1 using 1
      rw [map_smul, neg_one_smul, neg_neg]
    have hslope := hasDerivAt_iff_tendsto_slope.mp hneg_d
    have ht := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
      (Eventually.of_forall fun n => (hrn_gt1 n).ne'))
    exact ht.congr fun n => by
      simp only [Function.comp_def, slope_def_field, inv_one, one_smul, qn]
      ring
  -- Dominated convergence: ∫_Ω (qn n x - g x)^2 → 0
  have hint_sq_tend : Tendsto (fun n => ∫ x in Ω, (qn n x - g x) ^ 2) atTop (𝓝 0) := by
    have hzero : ∫ _x in Ω, (0 : ℝ) = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * M * R) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro n
      have hcont_n : Continuous (fun x : R2 => (qn n x - g x) ^ 2) := by
        unfold qn
        exact ((continuous_const.mul (hh.continuous.sub
          (hh.continuous.comp (continuous_const_smul ((rn n)⁻¹))))).sub hg_cont).pow 2
      exact hcont_n.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem hm] with x hx
      have h1 : ‖qn n x‖ ≤ M * R := hqn_bound n x hx
      have h2 : ‖g x‖ ≤ M * R := by
        have hxB : x ∈ Metric.closedBall (0 : R2) R := hΩ_ball hx
        have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
        calc ‖g x‖ ≤ ‖fderiv ℝ h x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * R := mul_le_mul (hM_bound x hxB) hx_le (norm_nonneg _) hM_nn
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h3 : |qn n x - g x| ≤ 2 * M * R := by
        calc |qn n x - g x| ≤ |qn n x| + |g x| := abs_sub _ _
          _ = ‖qn n x‖ + ‖g x‖ := rfl
          _ ≤ M * R + M * R := add_le_add h1 h2
          _ = 2 * M * R := by ring
      nlinarith [abs_nonneg (qn n x - g x), sq_abs (qn n x - g x)]
    · filter_upwards with x
      have h := (hqn_tend x).sub_const (g x)
      rw [sub_self] at h
      simpa using h.pow 2
  -- Show R_op w₁ = hg_memLp.toLp g in L²(Ω) by L² norm convergence!
  have hnorm_zero : ‖R_op w₁ - hg_memLp.toLp g‖ = 0 := by
    have hR_ae : ∀ᶠ n in atTop,
        ((rn n - 1)⁻¹ • (R_op (w (rn n)) - R_op (w 1)) : R2 → ℝ) =ᵐ[volume.restrict Ω] qn n := by
      have h1_tr : (HdotHalf.toLp4 (w 1) : R2 → ℝ) =ᵐ[volume.restrict Ω] fun x => d - h x := by
        simpa [inv_one, one_smul] using hw_tr.self_of_nhds
      filter_upwards [hrn_tend.eventually hw_tr] with n hn_tr
      have hsub_ae := Lp.coeFn_sub (R_op (w (rn n))) (R_op (w 1))
      have hsmul_ae := Lp.coeFn_smul ((rn n - 1)⁻¹) (R_op (w (rn n)) - R_op (w 1))
      have hR_n := HdotHalf.restrictLp2CLM_coeFn D hf (w (rn n))
      have hR_1 := HdotHalf.restrictLp2CLM_coeFn D hf (w 1)
      filter_upwards [hsmul_ae, hsub_ae, hR_n, hR_1, hn_tr, h1_tr] with x _ _ h3 h4 h5 h6
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [h3, h4, h5, h6]
      unfold qn; ring
    have hnorm_tend_0 : Tendsto (fun n => ‖(rn n - 1)⁻¹ • (R_op (w (rn n)) - R_op (w 1)) -
        hg_memLp.toLp g‖ ^ 2) atTop (𝓝 0) := by
      refine hint_sq_tend.congr' ?_
      filter_upwards [hR_ae] with n hnae
      set d_n : Lp ℝ 2 (volume.restrict Ω) :=
        (rn n - 1)⁻¹ • (R_op (w (rn n)) - R_op (w 1)) - hg_memLp.toLp g
      have hsq : ‖d_n‖ ^ 2 = ∫ x in Ω, (d_n x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; ext x; simp [sq]
      rw [hsq]
      refine integral_congr_ae ?_
      have hsub1 := Lp.coeFn_sub ((rn n - 1)⁻¹ • (R_op (w (rn n)) - R_op (w 1))) (hg_memLp.toLp g)
      have hsm1 := Lp.coeFn_smul ((rn n - 1)⁻¹) (R_op (w (rn n)) - R_op (w 1))
      have hsub2 := Lp.coeFn_sub (R_op (w (rn n))) (R_op (w 1))
      filter_upwards [hsub1, hsm1, hsub2, hnae, hg_memLp.coeFn_toLp] with x h1 h2 h3 hna hga
      have hdx : d_n x = qn n x - g x := by
        dsimp only [d_n]
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, hga]
        exact congrArg (· - g x) hna
      rw [hdx]
    have hnorm_tend_target : Tendsto (fun n => ‖(rn n - 1)⁻¹ • (R_op (w (rn n)) - R_op (w 1)) -
        hg_memLp.toLp g‖ ^ 2) atTop (𝓝 (‖R_op w₁ - hg_memLp.toLp g‖ ^ 2)) :=
      ((hdiff_tend.sub tendsto_const_nhds).norm).pow 2
    have hsq0 : ‖R_op w₁ - hg_memLp.toLp g‖ ^ 2 = 0 :=
      tendsto_nhds_unique hnorm_tend_target hnorm_tend_0
    exact sq_eq_zero_iff.mp hsq0
  have hLp_eq : R_op w₁ = hg_memLp.toLp g := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  have h1 := HdotHalf.reprFunc_ae_eq w₁
  have h2 := HdotHalf.restrictLp2CLM_coeFn D hf w₁
  have h3 := hg_memLp.coeFn_toLp
  rw [hLp_eq] at h2
  filter_upwards [ae_restrict_of_ae h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, ← hx2, hx3]

namespace Paper

/-- **Theorem 1(c) — Sharp-JKR Contact Virial Law (given C¹ trace-extension curve $w(r)$ and
cited fixed-profile Hadamard boundary derivative):**
Derives the two-parameter profile derivative, its traction pairing identification, and its
joint continuity from the Hilbert-space harmonic extension $T_1 = P_{K_\Omega^\perp}$
and pullback $\mathcal{E}(\lambda_1, \lambda_2) = \lambda_1 \varphi(\lambda_2/\lambda_1)$,
identifies the trace $w'(1)|_\Omega = +\mathbf{x}\cdot\nabla h(\mathbf{x})$ a.e. when $h \in C^1$,
and pairs with the cited fixed-profile Hadamard–Irwin–Griffith boundary derivative to prove:
$U_{\mathrm{el}}(\Omega; h, d) - B_{\mathrm{el}}(u_0, w'(1)) = \int_{\partial\Omega} G_{\mathrm{loc}}(s) (x \cdot \hat{n}(s))\,d\mu_B$
(where $w'(1) = +\mathbf{x}\cdot\nabla h$ on $\Omega$, so $-B_{\mathrm{el}}(u_0, w'(1)) = -\langle p, \mathbf{x}\cdot\nabla h\rangle$).
Applying the same theorem to the translated patch $\Omega - x_0$ and profile $h(\cdot + x_0)$
gives the shifted-origin identity for every $x_0 \in \mathbb{R}^2$. -/
theorem thm_1c_sharp_jkr_complete {B : Type*} [MeasurableSpace B]
    {E w_adh A d : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω : Set R2} (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    {h : R2 → ℝ} {w w' : ℝ → HdotHalf}
    (hw_tr : ∀ᶠ r in 𝓝 (1 : ℝ),
      (HdotHalf.toLp4 (w r) : R2 → ℝ) =ᵐ[volume.restrict Ω] fun x => d - h (r⁻¹ • x))
    (hw_deriv : ∀ᶠ r in 𝓝 (1 : ℝ), HasDerivAt w (w' r) r)
    (hw'_cont : ContinuousAt w' 1)
    (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hHadamard : HasDerivAt (fun lam1 => E_twoParam E Ω h d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) 1) :
    let u₀ := HdotHalf.reprFunc (harmonicExt D hf (w 1))
    E_pullback E Ω h d 1 - B_el E u₀ (HdotHalf.reprFunc (w' 1)) =
      ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB ∧
    ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB = 2 * w_adh * A) →
      E_pullback E Ω h d 1 - B_el E u₀ (HdotHalf.reprFunc (w' 1)) = 2 * w_adh * A) ∧
    ((∀ s : B, G_loc s = w_adh) →
      ((1 / 2) * ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = A) →
      E_pullback E Ω h d 1 - B_el E u₀ (HdotHalf.reprFunc (w' 1)) = 2 * w_adh * A) ∧
    (Bornology.IsBounded Ω → ContDiff ℝ 1 h →
      HdotHalf.reprFunc (w' 1) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ h x x) := by
  intro u₀
  obtain ⟨hφ_deriv, hφ'_cont, hB_eq⟩ := E_pullback_hasDerivAt D hf hw_tr hw_deriv hw'_cont
  let φ' : ℝ → ℝ := fun r => (E / 2) * inner ℝ (harmonicExt D hf (w r)) (w' r)
  -- Step 1: Diagonal derivative d/dλ|_{λ=1} E_twoParam(λ, λ) = E_pullback(1)
  have hdiag : HasDerivAt (fun lam => E_twoParam E Ω h d lam lam) (E_pullback E Ω h d 1) 1 := by
    have hd : HasDerivAt (fun lam : ℝ => lam * E_pullback E Ω h d 1) (E_pullback E Ω h d 1) 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (E_pullback E Ω h d 1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with lam hlam
    rw [E_twoParam_eq_mul_pullback hE ho h d hlam hlam, div_self hlam.ne']
  -- Step 2: For lam near 1, MVT on s ↦ E_twoParam(lam, s) between 1 and lam gives
  -- (E_twoParam(lam, lam) - E_twoParam(lam, 1)) / (lam - 1) = φ'(ξ_lam / lam) → φ'(1)!
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hφ_deriv
  set η := min (1 / 2) (δ / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hprofile_slope : Tendsto
      (fun lam : ℝ => (E_twoParam E Ω h d lam lam - E_twoParam E Ω h d lam 1) / (lam - 1))
      (𝓝[≠] 1) (𝓝 (φ' 1)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp hφ'_cont ε hε
    set ρ := min η (min (1 / 4) (δ' / 4))
    refine ⟨ρ, lt_min hη_pos (lt_min (by norm_num) (by positivity)), fun lam hlam_ne hlam_dist => ?_⟩
    have hlam_pos : 0 < lam := by
      rw [Real.dist_eq, abs_lt] at hlam_dist
      have : ρ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hratio_close : ∀ s ∈ Set.uIcc (1 : ℝ) lam, dist (s / lam) 1 < min δ δ' := by
      intro s hs
      have hlam_ge : 3 / 4 < lam := by
        rw [Real.dist_eq, abs_lt] at hlam_dist
        have : ρ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have hs_dist : |s - lam| ≤ |1 - lam| := by
        rcases le_total 1 lam with h1l | hl1
        · rw [Set.uIcc_of_le h1l] at hs
          rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
          linarith [hs.1]
        · rw [Set.uIcc_of_ge hl1] at hs
          rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
          linarith [hs.2]
      rw [Real.dist_eq, show s / lam - 1 = (s - lam) / lam by field_simp [hlam_pos.ne'],
        abs_div, abs_of_pos hlam_pos]
      have h1 : |s - lam| / lam ≤ |lam - 1| / (3 / 4) := by
        rw [abs_sub_comm 1 lam] at hs_dist
        exact div_le_div₀ (abs_nonneg _) hs_dist (by norm_num) hlam_ge.le
      have h2 : |lam - 1| < ρ := by simpa [Real.dist_eq] using hlam_dist
      have hρ_le_δ : ρ ≤ δ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hρ_le_δ' : ρ ≤ δ' / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact lt_min (by linarith [h1, h2, hρ_le_δ]) (by linarith [h1, h2, hρ_le_δ'])
    have hs_pos_on : ∀ s ∈ Set.uIcc (1 : ℝ) lam, 0 < s := by
      intro s hs
      have hlam_ge : 3 / 4 < lam := by
        rw [Real.dist_eq, abs_lt] at hlam_dist
        have : ρ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      rcases le_total 1 lam with h1l | hl1
      · rw [Set.uIcc_of_le h1l] at hs; linarith [hs.1]
      · rw [Set.uIcc_of_ge hl1] at hs; linarith [hs.1]
    have hderiv_s : ∀ s ∈ Set.uIcc (1 : ℝ) lam,
        HasDerivAt (fun z => E_twoParam E Ω h d lam z) (φ' (s / lam)) s := by
      intro s hs
      have hsr : dist (s / lam) 1 < δ := lt_of_lt_of_le (hratio_close s hs) (min_le_left _ _)
      have hφs := hδ hsr
      have hdiv_d : HasDerivAt (fun z : ℝ => z / lam) (1 / lam) s :=
        (hasDerivAt_id' s).div_const lam
      have hcomp := (hφs.comp s hdiv_d).const_mul lam
      have hlocal : (fun z => E_twoParam E Ω h d lam z) =ᶠ[𝓝 s]
          fun z => lam * E_pullback E Ω h d (z / lam) := by
        filter_upwards [Ioi_mem_nhds (hs_pos_on s hs)] with z hz
        exact E_twoParam_eq_mul_pullback hE ho h d hlam_pos hz
      have hval_d : lam * (φ' (s / lam) * (1 / lam)) = φ' (s / lam) := by
        field_simp [hlam_pos.ne']
      rw [hval_d] at hcomp
      exact hcomp.congr_of_eventuallyEq hlocal
    -- Apply 1D MVT on [min 1 lam, max 1 lam]
    have hlt_or_gt : (1 : ℝ) < lam ∨ lam < 1 := lt_or_gt_of_ne (Ne.symm hlam_ne)
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ : ∃ ξ ∈ Set.uIcc (1 : ℝ) lam,
        φ' (ξ / lam) = (E_twoParam E Ω h d lam lam - E_twoParam E Ω h d lam 1) / (lam - 1) := by
      rcases hlt_or_gt with h1l | hl1
      · obtain ⟨ξ, hξI, hξe⟩ := exists_hasDerivAt_eq_slope (fun z => E_twoParam E Ω h d lam z)
          (fun s => φ' (s / lam)) h1l
          (fun s hs => (hderiv_s s (Set.uIcc_of_le h1l.le ▸ hs)).continuousAt.continuousWithinAt)
          (fun s hs => hderiv_s s (Set.uIcc_of_le h1l.le ▸ Set.Ioo_subset_Icc_self hs))
        exact ⟨ξ, Set.uIcc_of_le h1l.le ▸ Set.Ioo_subset_Icc_self hξI, hξe⟩
      · obtain ⟨ξ, hξI, hξe⟩ := exists_hasDerivAt_eq_slope (fun z => E_twoParam E Ω h d lam z)
          (fun s => φ' (s / lam)) hl1
          (fun s hs => (hderiv_s s (Set.uIcc_of_ge hl1.le ▸ hs)).continuousAt.continuousWithinAt)
          (fun s hs => hderiv_s s (Set.uIcc_of_ge hl1.le ▸ Set.Ioo_subset_Icc_self hs))
        refine ⟨ξ, Set.uIcc_of_ge hl1.le ▸ Set.Ioo_subset_Icc_self hξI, ?_⟩
        rw [hξe]
        have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam_ne
        have hne' : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam_ne)
        field_simp [hne, hne']
        ring
    rw [← hξ_slope]
    exact hδ' (lt_of_lt_of_le (hratio_close ξ hξ_mem) (min_le_right _ _))
  -- Step 3: Add boundary slope + profile slope = diagonal slope
  have hdiag_slope : Tendsto
      (fun lam : ℝ => (E_twoParam E Ω h d lam lam - E_twoParam E Ω h d 1 1) / (lam - 1))
      (𝓝[≠] 1) (𝓝 (E_pullback E Ω h d 1)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hdiag
    exact h.congr fun lam => by simp [slope_def_field]
  have hbdry_slope : Tendsto
      (fun lam : ℝ => (E_twoParam E Ω h d lam 1 - E_twoParam E Ω h d 1 1) / (lam - 1))
      (𝓝[≠] 1) (𝓝 (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hHadamard
    exact h.congr fun lam => by simp [slope_def_field]
  have hsum_slope : Tendsto
      (fun lam : ℝ => (E_twoParam E Ω h d lam lam - E_twoParam E Ω h d 1 1) / (lam - 1))
      (𝓝[≠] 1) (𝓝 (φ' 1 + ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB)) := by
    refine (hprofile_slope.add hbdry_slope).congr fun lam => ?_
    ring
  have heq : E_pullback E Ω h d 1 =
      φ' 1 + ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB :=
    tendsto_nhds_unique hdiag_slope hsum_slope
  have hmain : E_pullback E Ω h d 1 - B_el E u₀ (HdotHalf.reprFunc (w' 1)) =
      ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB := by
    have hφ1 : φ' 1 = B_el E u₀ (HdotHalf.reprFunc (w' 1)) := hB_eq
    linarith
  refine ⟨hmain, fun hstat => hmain.trans hstat, fun hGw hdiv => ?_, fun hbdd hh => ?_⟩
  · rw [hmain]
    simp_rw [hGw, integral_const_mul]
    have hA2 : ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = 2 * A := by linarith
    rw [hA2]; ring
  · exact trace_deriv_eq_radial_grad D ho.measurableSet hbdd hf hh hw_tr hw_deriv.self_of_nhds

/-- **Theorem 1(c) at an arbitrary shifted origin $x_0 \in \mathbb{R}^2$ (discharges P9):**
Translating $\Omega_{x_0} = \Omega - x_0$ and $h_{x_0}(y) = h(y + x_0)$ preserves the
Dirichlet energy identically by translation invariance of $\dot{H}^{1/2}(\mathbb{R}^2)$,
yielding the shifted-origin sharp-JKR virial identity for every $x_0 \in \mathbb{R}^2$. -/
theorem thm_1c_shifted_origin {B : Type*} [MeasurableSpace B]
    {E w_adh A d : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω : Set R2} (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    (x₀ : R2) {h : R2 → ℝ} {w w' : ℝ → HdotHalf}
    (hw_tr : ∀ᶠ r in 𝓝 (1 : ℝ),
      (HdotHalf.toLp4 (w r) : R2 → ℝ) =ᵐ[volume.restrict ((fun x : R2 => x - x₀) '' Ω)]
        fun y => d - h (r⁻¹ • y + x₀))
    (hw_deriv : ∀ᶠ r in 𝓝 (1 : ℝ), HasDerivAt w (w' r) r)
    (hw'_cont : ContinuousAt w' 1)
    (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hHadamard : HasDerivAt
      (fun lam1 => E_twoParam E ((fun x : R2 => x - x₀) '' Ω) (fun y => h (y + x₀)) d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1) :
    let Ω₀ := (fun x : R2 => x - x₀) '' Ω
    let h₀ := fun y : R2 => h (y + x₀)
    have hΩ₀_fin : volume Ω₀ < ⊤ := by
      have heq : Ω₀ = (fun x : R2 => x + (-x₀)) '' Ω := by ext y; simp [Ω₀, sub_eq_add_neg]
      rw [heq]
      have hpre : ((fun x : R2 => x + (-x₀)) '' Ω) = (fun y : R2 => y + x₀) ⁻¹' Ω := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rwa [← hxy, add_assoc, neg_add_cancel, add_zero],
               fun hy => ⟨y + x₀, hy, by abel⟩⟩
      rw [hpre, (measurePreserving_add_right (volume : Measure R2) x₀).measure_preimage_emb
        (MeasurableEquiv.addRight x₀).measurableEmbedding]
      exact hf
    let u₀ := HdotHalf.reprFunc (harmonicExt D hΩ₀_fin (w 1))
    E_pullback E Ω₀ h₀ d 1 = E_pullback E Ω h d 1 ∧
    E_pullback E Ω h d 1 - B_el E u₀ (HdotHalf.reprFunc (w' 1)) =
      ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB ∧
    ((∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB = 2 * w_adh * A) →
      E_pullback E Ω h d 1 - B_el E u₀ (HdotHalf.reprFunc (w' 1)) = 2 * w_adh * A) ∧
    (Bornology.IsBounded Ω → ContDiff ℝ 1 h →
      HdotHalf.reprFunc (w' 1) =ᵐ[volume.restrict Ω₀] fun y => fderiv ℝ h (y + x₀) y) := by
  intro Ω₀ h₀ hΩ₀_fin u₀
  have hΩ₀_open : IsOpen Ω₀ :=
    (Homeomorph.subRight x₀).isOpenMap Ω ho
  have htr_eq : E_pullback E Ω₀ h₀ d 1 = E_pullback E Ω h d 1 := by
    have hset : traceValues E Ω₀ (fun y => h₀ ((1 : ℝ)⁻¹ • y)) d =
        traceValues E Ω (fun x => h ((1 : ℝ)⁻¹ • x)) d := by
      ext z
      simp only [traceValues, Set.mem_ofPred_eq, inv_one, one_smul]
      constructor
      · rintro ⟨v, hv, ht, rfl⟩
        let v' : R2 → ℝ := fun x => v (x + (-x₀))
        have hv' : FiniteField v' := (translation_motion (-x₀)).finite hv
        refine ⟨v', hv', ?_, ?_⟩
        · apply (ae_restrict_iff' ho.measurableSet).mpr
          filter_upwards [(measurePreserving_sub_right (volume : Measure R2) x₀).quasiMeasurePreserving.ae
            ((ae_restrict_iff' hΩ₀_open.measurableSet).mp ht)] with x hx hxΩ
          have hmem : x - x₀ ∈ Ω₀ := ⟨x, hxΩ, rfl⟩
          simpa [v', h₀, sub_eq_add_neg, add_assoc] using hx hmem
        · have heq : v' = fun x => v (x - x₀) := by ext x; simp [v', sub_eq_add_neg]
          rw [heq]
          change (U_elENN E (fun x => v (x - x₀))).toReal = (U_elENN E v).toReal
          rw [U_elENN_translate_comp]
      · rintro ⟨v, hv, ht, rfl⟩
        let v' : R2 → ℝ := fun y => v (y + x₀)
        have hv' : FiniteField v' := (translation_motion x₀).finite hv
        refine ⟨v', hv', ?_, ?_⟩
        · apply (ae_restrict_iff' hΩ₀_open.measurableSet).mpr
          filter_upwards [(measurePreserving_add_right (volume : Measure R2) x₀).quasiMeasurePreserving.ae
            ((ae_restrict_iff' ho.measurableSet).mp ht)] with y hy hyΩ₀
          obtain ⟨x, hxΩ, rfl⟩ := hyΩ₀
          simpa [v', h₀, sub_add_cancel] using hy (by simpa [sub_add_cancel] using hxΩ)
        · have heq : v' = fun y => v (y - (-x₀)) := by ext y; simp [v', sub_neg_eq_add]
          rw [heq]
          change (U_elENN E (fun y => v (y - (-x₀)))).toReal = (U_elENN E v).toReal
          rw [U_elENN_translate_comp]
    unfold E_pullback
    rw [hset]
  have h1c := thm_1c_sharp_jkr_complete (w_adh := w_adh) (A := A) D hΩ₀_open hΩ₀_fin
    hw_tr hw_deriv hw'_cont μB (fun s => pos s - x₀) normal G_loc hHadamard
  rw [htr_eq] at h1c
  refine ⟨htr_eq, h1c.1, h1c.2.1, fun hbdd hh => ?_⟩
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : R2)
    rw [Metric.isBounded_iff_subset_closedBall (0 : R2)]
    refine ⟨R + ‖x₀‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hsub_le : ‖x - x₀‖ ≤ R + ‖x₀‖ := by linarith [norm_sub_le x x₀]
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub_le
  have hh₀ : ContDiff ℝ 1 h₀ := hh.comp (contDiff_id.add contDiff_const)
  have htr := h1c.2.2.2 hΩ₀_bdd hh₀
  filter_upwards [htr] with y hy
  rw [hy]
  have hfd : fderiv ℝ h₀ y = fderiv ℝ h (y + x₀) := by
    have h1 : HasFDerivAt (fun z : R2 => z + x₀) (ContinuousLinearMap.id ℝ R2) y :=
      (hasFDerivAt_id y).add_const x₀
    have h2 : HasFDerivAt h (fderiv ℝ h (y + x₀)) (y + x₀) :=
      (hh.differentiable one_ne_zero (y + x₀)).hasFDerivAt
    have h3 : HasFDerivAt h₀ ((fderiv ℝ h (y + x₀)).comp (ContinuousLinearMap.id ℝ R2)) y :=
      h2.comp y h1
    simpa using h3.fderiv
  rw [hfd]

/-- Exact translation invariance of the bilinear form `B_el`:
$B_{\mathrm{el}}(u(\cdot - x_0), v(\cdot - x_0)) = B_{\mathrm{el}}(u, v)$. -/
theorem B_el_translate_comp (E : ℝ) (x₀ : R2) (u v : R2 → ℝ) :
    B_el E (fun x => u (x - x₀)) (fun x => v (x - x₀)) = B_el E u v := by
  unfold B_el
  congr 1
  have hinner : ∀ x : R2,
      (∫ y : R2, ((u (x - x₀) - u (y - x₀)) * (v (x - x₀) - v (y - x₀))) / ‖x - y‖ ^ 3) =
      ∫ y : R2, ((u (x - x₀) - u y) * (v (x - x₀) - v y)) / ‖(x - x₀) - y‖ ^ 3 := by
    intro x
    have h := integral_sub_right_eq_self (μ := (volume : Measure R2))
      (fun y : R2 => ((u (x - x₀) - u y) * (v (x - x₀) - v y)) / ‖(x - x₀) - y‖ ^ 3) x₀
    convert h using 2; ext y
    have : (x - x₀) - (y - x₀) = x - y := by abel
    rw [this]
  simp_rw [hinner]
  exact integral_sub_right_eq_self (μ := (volume : Measure R2))
    (fun x : R2 => ∫ y : R2, ((u x - u y) * (v x - v y)) / ‖x - y‖ ^ 3) x₀

/-- **Theorem 1(c) — Unified Shifted-Origin Sharp-JKR Virial Law for General $H^{1/2}(U)$ Profiles
with ACL-on-Rays Distributional Radial Derivative `r_h` (FULL trace & minimal-energy identification!):**
Works for EVERY shifted origin $x_0 \in \mathbb{R}^2$ and EVERY profile $h \in H^{1/2}(U)$ with
radial derivative $r_h \in H^{1/2}(U)$ satisfying `RayACProperty Ω x₀ h r_h`:
returns the ACTUAL equilibrium displacement $u_0$ (`FiniteField u₀`, $u_0 = d - h$ a.e. on $\Omega$,
$U_{\mathrm{el}}[u_0] = \varphi(1)$) and extension $g_{\mathrm{ext}}$ (`FiniteField g_ext`,
$g_{\mathrm{ext}} = r_h$ a.e. on $\Omega$) satisfying the sharp-JKR virial identity with actual
area `volume.real Ω`! -/
theorem thm_1c_of_rays {B : Type*} [MeasurableSpace B]
    {E w_adh d : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω U : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)
    (x₀ : R2) (hU : IsOpen U) (hU_fin : volume U < ⊤) (hsub : closure Ω ⊆ U)
    (X₀ : ExtensionInput ((fun x : R2 => x - x₀) '' U))
    {h r_h : R2 → ℝ}
    (hh_L2 : MemLp h 2 (volume.restrict U)) (hh_gag : gagliardoEnergyENN U h < ⊤)
    (hrh_meas : Measurable r_h)
    (hrh_L2 : MemLp r_h 2 (volume.restrict U)) (hrh_gag : gagliardoEnergyENN U r_h < ⊤)
    (hray : RayACProperty Ω x₀ h r_h)
    (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hHadamard : HasDerivAt
      (fun lam1 => E_twoParam E ((fun x : R2 => x - x₀) '' Ω) (fun y => h (y + x₀)) d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1) :
    ∃ (u₀ g_ext : R2 → ℝ),
      FiniteField u₀ ∧ FiniteField g_ext ∧
      (∀ᵐ x ∂volume.restrict Ω, u₀ x = d - h x) ∧
      (∀ᵐ x ∂volume.restrict Ω, g_ext x = r_h x) ∧
      U_el E u₀ = E_pullback E Ω h d 1 ∧
      E_pullback E Ω h d 1 - B_el E u₀ g_ext =
        ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB ∧
      ((∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB = 2 * w_adh * volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) ∧
      ((∀ s : B, G_loc s = w_adh) →
        ((1 / 2) * ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) := by
  let Ω₀ : Set R2 := (fun x : R2 => x - x₀) '' Ω
  let U₀ : Set R2 := (fun x : R2 => x - x₀) '' U
  let h₀ : R2 → ℝ := fun y => h (y + x₀)
  let r₀ : R2 → ℝ := fun y => r_h (y + x₀)
  have hΩ₀_open : IsOpen Ω₀ := (Homeomorph.subRight x₀).isOpenMap Ω ho
  have hU₀_open : IsOpen U₀ := (Homeomorph.subRight x₀).isOpenMap U hU
  have hpre_eq : ∀ S : Set R2, ((fun x : R2 => x - x₀) '' S) = (fun y : R2 => y + x₀) ⁻¹' S := by
    intro S; ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ => by rwa [← hxy, sub_add_cancel], fun hy => ⟨y + x₀, hy, add_sub_cancel_right y x₀⟩⟩
  have hvol_eq : ∀ S : Set R2, volume ((fun x : R2 => x - x₀) '' S) = volume S := fun S => by
    rw [hpre_eq S]
    exact (measurePreserving_add_right (volume : Measure R2) x₀).measure_preimage_emb
      (MeasurableEquiv.addRight x₀).measurableEmbedding S
  have hΩ₀_fin : volume Ω₀ < ⊤ := by rw [hvol_eq]; exact hf
  have hU₀_fin : volume U₀ < ⊤ := by rw [hvol_eq]; exact hU_fin
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := by
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : R2)
    rw [Metric.isBounded_iff_subset_closedBall (0 : R2)]
    refine ⟨R + ‖x₀‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    simpa [Metric.mem_closedBall, dist_zero_right] using (norm_sub_le x x₀).trans (by linarith)
  have hsub₀ : closure Ω₀ ⊆ U₀ := by
    have hcl : closure Ω₀ = (fun x : R2 => x - x₀) '' closure Ω :=
      (Homeomorph.subRight x₀).image_closure Ω |>.symm
    rw [hcl]; exact Set.image_mono hsub
  have hmp_U : MeasurePreserving (fun y : R2 => y + x₀) (volume.restrict U₀) (volume.restrict U) := by
    rw [show U₀ = (fun y : R2 => y + x₀) ⁻¹' U from hpre_eq U]
    exact (measurePreserving_add_right (volume : Measure R2) x₀).restrict_preimage hU.measurableSet
  have hgag_shift : ∀ f : R2 → ℝ, gagliardoEnergyENN U₀ (fun y => f (y + x₀)) = gagliardoEnergyENN U f := fun f => by
    unfold gagliardoEnergyENN
    have hinner : ∀ x : R2,
        (∫⁻ y in U₀, ENNReal.ofReal ((f (x + x₀) - f (y + x₀)) ^ 2 / ‖x - y‖ ^ 3)) =
        ∫⁻ y in U, ENNReal.ofReal ((f (x + x₀) - f y) ^ 2 / ‖(x + x₀) - y‖ ^ 3) := by
      intro x
      have h := hmp_U.lintegral_comp_emb (MeasurableEquiv.addRight x₀).measurableEmbedding
        (fun y : R2 => ENNReal.ofReal ((f (x + x₀) - f y) ^ 2 / ‖(x + x₀) - y‖ ^ 3))
      convert h using 2; ext y
      simp only [show (x + x₀) - (y + x₀) = x - y by abel]
    simp_rw [hinner]
    exact hmp_U.lintegral_comp_emb (MeasurableEquiv.addRight x₀).measurableEmbedding
      (fun x : R2 => ∫⁻ y in U, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ 3))
  have hh₀_L2 : MemLp h₀ 2 (volume.restrict U₀) := hh_L2.comp_measurePreserving hmp_U
  have hh₀_gag : gagliardoEnergyENN U₀ h₀ < ⊤ := by rw [hgag_shift h]; exact hh_gag
  have hr₀_meas : Measurable r₀ := hrh_meas.comp (measurable_id.add measurable_const)
  have hr₀_L2 : MemLp r₀ 2 (volume.restrict U₀) := hrh_L2.comp_measurePreserving hmp_U
  have hr₀_gag : gagliardoEnergyENN U₀ r₀ < ⊤ := by rw [hgag_shift r_h]; exact hrh_gag
  obtain ⟨w, w', hw_tr, hw_deriv, hw'_cont, hw'1_tr⟩ :=
    exists_C1_trace_curve D hΩ₀_open hΩ₀_bdd hΩ₀_fin hU₀_open hsub₀ X₀
      hh₀_L2 hh₀_gag hr₀_meas hr₀_L2 hr₀_gag hU₀_fin hray
  have h1c := thm_1c_sharp_jkr_complete (w_adh := w_adh) (A := volume.real Ω) D hΩ₀_open hΩ₀_fin
    hw_tr hw_deriv hw'_cont μB (fun s => pos s - x₀) normal G_loc hHadamard
  let uH := harmonicExt D hΩ₀_fin (w 1)
  let u_c := HdotHalf.reprFunc uH
  let g_c := HdotHalf.reprFunc (w' 1)
  have huc_fin : FiniteField u_c :=
    ⟨HdotHalf.reprFunc_measurable uH, HdotHalf.reprFunc_memLp uH,
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable uH)
        (HdotHalf.reprFunc_ae_eq uH)⟩
  have hgc_fin : FiniteField g_c :=
    ⟨HdotHalf.reprFunc_measurable (w' 1), HdotHalf.reprFunc_memLp (w' 1),
      HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable (w' 1))
        (HdotHalf.reprFunc_ae_eq (w' 1))⟩
  -- Shift u_c and g_c back to the original coordinates on Ω!
  let u₀ : R2 → ℝ := fun x => u_c (x - x₀)
  let g_ext : R2 → ℝ := fun x => g_c (x - x₀)
  have hu₀_fin : FiniteField u₀ := by
    have heq : u₀ = translate (-x₀) u_c := by ext x; simp [u₀, translate, sub_eq_add_neg]
    rw [heq]; exact (translation_motion (-x₀)).finite huc_fin
  have hg_fin : FiniteField g_ext := by
    have heq : g_ext = translate (-x₀) g_c := by ext x; simp [g_ext, translate, sub_eq_add_neg]
    rw [heq]; exact (translation_motion (-x₀)).finite hgc_fin
  have huc_tr : ∀ᵐ y ∂volume.restrict Ω₀, u_c y = d - h₀ y := by
    have h1 := hw_tr.self_of_nhds
    simp only [inv_one, one_smul] at h1
    filter_upwards [ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq uH),
      harmonicExt_same_trace D hΩ₀_fin (w 1), h1] with y hy1 hy2 hy3
    dsimp only [u_c]; rw [hy1, hy2, hy3]
  have hu₀_tr : ∀ᵐ x ∂volume.restrict Ω, u₀ x = d - h x := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [(measurePreserving_sub_right (volume : Measure R2) x₀).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hΩ₀_open.measurableSet).mp huc_tr)] with x hx hxΩ
    simpa [u₀, h₀, sub_add_cancel] using hx ⟨x, hxΩ, rfl⟩
  have hg_tr : ∀ᵐ x ∂volume.restrict Ω, g_ext x = r_h x := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [(measurePreserving_sub_right (volume : Measure R2) x₀).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hΩ₀_open.measurableSet).mp hw'1_tr)] with x hx hxΩ
    simpa [g_ext, r₀, sub_add_cancel] using hx ⟨x, hxΩ, rfl⟩
  have htr_eq : E_pullback E Ω₀ h₀ d 1 = E_pullback E Ω h d 1 := by
    have hset : traceValues E Ω₀ (fun y => h₀ ((1 : ℝ)⁻¹ • y)) d =
        traceValues E Ω (fun x => h ((1 : ℝ)⁻¹ • x)) d := by
      ext z; simp only [traceValues, Set.mem_ofPred_eq, inv_one, one_smul]
      constructor
      · rintro ⟨v, hv, ht, rfl⟩
        let v' : R2 → ℝ := fun x => v (x + (-x₀))
        have hv' : FiniteField v' := (translation_motion (-x₀)).finite hv
        refine ⟨v', hv', ?_, ?_⟩
        · apply (ae_restrict_iff' ho.measurableSet).mpr
          filter_upwards [(measurePreserving_sub_right (volume : Measure R2) x₀).quasiMeasurePreserving.ae
            ((ae_restrict_iff' hΩ₀_open.measurableSet).mp ht)] with x hx hxΩ
          simpa [v', h₀, sub_eq_add_neg, add_assoc] using hx ⟨x, hxΩ, rfl⟩
        · have heq : v' = fun x => v (x - x₀) := by ext x; simp [v', sub_eq_add_neg]
          rw [heq]; change (U_elENN E (fun x => v (x - x₀))).toReal = (U_elENN E v).toReal
          rw [U_elENN_translate_comp]
      · rintro ⟨v, hv, ht, rfl⟩
        let v' : R2 → ℝ := fun y => v (y + x₀)
        have hv' : FiniteField v' := (translation_motion x₀).finite hv
        refine ⟨v', hv', ?_, ?_⟩
        · apply (ae_restrict_iff' hΩ₀_open.measurableSet).mpr
          filter_upwards [(measurePreserving_add_right (volume : Measure R2) x₀).quasiMeasurePreserving.ae
            ((ae_restrict_iff' ho.measurableSet).mp ht)] with y hy hyΩ₀
          obtain ⟨x, hxΩ, rfl⟩ := hyΩ₀
          simpa [v', h₀, sub_add_cancel] using hy (by simpa [sub_add_cancel] using hxΩ)
        · have heq : v' = fun y => v (y - (-x₀)) := by ext y; simp [v', sub_neg_eq_add]
          rw [heq]; change (U_elENN E (fun y => v (y - (-x₀)))).toReal = (U_elENN E v).toReal
          rw [U_elENN_translate_comp]
    unfold E_pullback; rw [hset]
  have hU_eq : U_el E u₀ = E_pullback E Ω h d 1 := by
    have hUc_eq : U_el E u_c = E_pullback E Ω₀ h₀ d 1 := by
      have h1 := hw_tr.self_of_nhds
      have hleast := harmonicExt_isLeast D hΩ₀_fin (g := fun y => d - h₀ ((1 : ℝ)⁻¹ • y)) (w 1) h1
      have hset : traceValues E Ω₀ (fun y => h₀ ((1 : ℝ)⁻¹ • y)) d =
          traceValues E Ω₀ (fun y => -(d - h₀ ((1 : ℝ)⁻¹ • y))) 0 := by
        unfold traceValues; congr 1; ext v; simp only [zero_sub, neg_neg]
      have hE_eq : E_pullback E Ω₀ h₀ d 1 = (E / 4) * ‖uH‖ ^ 2 := by
        unfold E_pullback; rw [hset]; exact hleast.csInf_eq
      rw [hE_eq]
      exact HdotHalf.U_el_eq_of_ae_toLp4 hE.le (HdotHalf.reprFunc_ae_eq uH)
    have hU_tr : U_el E u₀ = U_el E u_c := by
      change (U_elENN E (fun x => u_c (x - x₀))).toReal = (U_elENN E u_c).toReal
      rw [U_elENN_translate_comp]
    rw [hU_tr, hUc_eq, htr_eq]
  have hB_tr : B_el E u₀ g_ext = B_el E u_c g_c := B_el_translate_comp E x₀ u_c g_c
  refine ⟨u₀, g_ext, hu₀_fin, hg_fin, hu₀_tr, hg_tr, hU_eq, ?_, ?_, ?_⟩
  · rw [← htr_eq, hB_tr]; exact h1c.1
  · intro hG; rw [← htr_eq, hB_tr]; exact h1c.2.1 hG
  · intro hGw hdiv; rw [← htr_eq, hB_tr]; exact h1c.2.2.1 hGw hdiv

/-- Theorem 1(c) with the distributional radial derivative, in coordinates
centered at x₀. The only extra approximation input is the general
first-order Friedrichs lemma. The ray identity is a conclusion. -/
theorem thm_1c_general_Hhalf {B : Type*} [MeasurableSpace B]
    {E w_adh d : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω U : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)
    (x₀ : R2) (hU : IsOpen U) (hU_fin : volume U < ⊤) (hsub : closure Ω ⊆ U)
    (X₀ : ExtensionInput ((fun x : R2 => x - x₀) '' U))
    {h r_h : R2 → ℝ}
    (hh_L2 : MemLp h 2 (volume.restrict U)) (hh_gag : gagliardoEnergyENN U h < ⊤)
    (hrh_meas : Measurable r_h)
    (hrh_L2 : MemLp r_h 2 (volume.restrict U)) (hrh_gag : gagliardoEnergyENN U r_h < ⊤)
    (A : FriedrichsRadial) (hr : ShiftedRadial U x₀ h r_h)
    (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hHadamard : HasDerivAt
      (fun lam1 => E_twoParam E ((fun x : R2 => x - x₀) '' Ω) (fun y => h (y + x₀)) d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1) :
    ∃ (u₀ g_ext : R2 → ℝ),
      FiniteField u₀ ∧ FiniteField g_ext ∧
      (∀ᵐ x ∂volume.restrict Ω, u₀ x = d - h x) ∧
      (∀ᵐ x ∂volume.restrict Ω, g_ext x = r_h x) ∧
      U_el E u₀ = E_pullback E Ω h d 1 ∧
      E_pullback E Ω h d 1 - B_el E u₀ g_ext =
        ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB ∧
      ((∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB = 2 * w_adh * volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) ∧
      ((∀ s : B, G_loc s = w_adh) →
        ((1 / 2) * ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) := by
  exact thm_1c_of_rays (w_adh := w_adh) D ho hbdd hf x₀ hU hU_fin hsub X₀
    hh_L2 hh_gag hrh_meas hrh_L2 hrh_gag
    (shifted_ray_identity A ho hbdd x₀ hU hsub hh_L2 hrh_L2 hrh_meas hr)
    μB pos normal G_loc hHadamard

/-- **Theorem 1(c) — Shifted-Origin Sharp-JKR Virial Law for Any $h \in C^0(U) \cap C^1(U \setminus \{p_0\})$
with ARBITRARY Singular Point $p_0 \in \mathbb{R}^2$ and ARBITRARY Shifted Origin $x_0 \in \mathbb{R}^2$
(covers shifted cones $h(\mathbf{x}) = |\mathbf{x}|$ with $p_0 = 0 \in \Omega$ and ANY $x_0 \ne 0$!):** -/
theorem thm_1c_shifted_from_Hhalf_profile {B : Type*} [MeasurableSpace B]
    {E w_adh d : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω U : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)
    (x₀ p₀ : R2) (hU : IsOpen U) (hU_fin : volume U < ⊤) (hsub : closure Ω ⊆ U)
    (X₀ : ExtensionInput ((fun x : R2 => x - x₀) '' U))
    {h : R2 → ℝ}
    (hdiff : ∀ z ∈ U, z ≠ p₀ → DifferentiableAt ℝ h z)
    (hfderiv_cont : ContinuousOn (fderiv ℝ h) (U \ {p₀}))
    (hh_L2 : MemLp h 2 (volume.restrict U)) (hh_gag : gagliardoEnergyENN U h < ⊤)
    (hrh_meas : Measurable (fun x : R2 => fderiv ℝ h x (x - x₀)))
    (hrh_L2 : MemLp (fun x : R2 => fderiv ℝ h x (x - x₀)) 2 (volume.restrict U))
    (hrh_gag : gagliardoEnergyENN U (fun x : R2 => fderiv ℝ h x (x - x₀)) < ⊤)
    (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hHadamard : HasDerivAt
      (fun lam1 => E_twoParam E ((fun x : R2 => x - x₀) '' Ω) (fun y => h (y + x₀)) d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1) :
    ∃ (u₀ g_ext : R2 → ℝ),
      FiniteField u₀ ∧ FiniteField g_ext ∧
      (∀ᵐ x ∂volume.restrict Ω, u₀ x = d - h x) ∧
      (∀ᵐ x ∂volume.restrict Ω, g_ext x = fderiv ℝ h x (x - x₀)) ∧
      U_el E u₀ = E_pullback E Ω h d 1 ∧
      E_pullback E Ω h d 1 - B_el E u₀ g_ext =
        ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB ∧
      ((∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB = 2 * w_adh * volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) ∧
      ((∀ s : B, G_loc s = w_adh) →
        ((1 / 2) * ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) := by
  have hray : RayACProperty Ω x₀ h (fun x => fderiv ℝ h x (x - x₀)) := by
    unfold RayACProperty
    have h1 := ray_ftc_of_contDiffOffPoint ho hbdd hU hsub x₀ p₀ hdiff hfderiv_cont
    simpa only [add_sub_cancel_right] using h1
  exact thm_1c_of_rays (w_adh := w_adh) D ho hbdd hf x₀ hU hU_fin hsub X₀
    hh_L2 hh_gag hrh_meas hrh_L2 hrh_gag hray μB pos normal G_loc hHadamard

/-- **Theorem 1(c) — Origin-Centered Sharp-JKR Virial Law for $h \in C^0(U) \cap C^1(U \setminus \{0\})$**
(immediate specialization of `thm_1c_shifted_from_Hhalf_profile` to $x_0 = p_0 = 0$). -/
theorem thm_1c_from_Hhalf_profile {B : Type*} [MeasurableSpace B]
    {E w_adh d : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE)
    {Ω U : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)
    (hU : IsOpen U) (hU_fin : volume U < ⊤) (hsub : closure Ω ⊆ U) (X : ExtensionInput U)
    {h : R2 → ℝ}
    (hdiff : ∀ z ∈ U, z ≠ 0 → DifferentiableAt ℝ h z)
    (hfderiv_cont : ContinuousOn (fderiv ℝ h) (U \ {(0 : R2)}))
    (hh_L2 : MemLp h 2 (volume.restrict U)) (hh_gag : gagliardoEnergyENN U h < ⊤)
    (hrh_meas : Measurable (fun x : R2 => fderiv ℝ h x x))
    (hrh_L2 : MemLp (fun x : R2 => fderiv ℝ h x x) 2 (volume.restrict U))
    (hrh_gag : gagliardoEnergyENN U (fun x : R2 => fderiv ℝ h x x) < ⊤)
    (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hHadamard : HasDerivAt (fun lam1 => E_twoParam E Ω h d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) 1) :
    ∃ (u₀ g_ext : R2 → ℝ),
      FiniteField u₀ ∧ FiniteField g_ext ∧
      (∀ᵐ x ∂volume.restrict Ω, u₀ x = d - h x) ∧
      (∀ᵐ x ∂volume.restrict Ω, g_ext x = fderiv ℝ h x x) ∧
      U_el E u₀ = E_pullback E Ω h d 1 ∧
      E_pullback E Ω h d 1 - B_el E u₀ g_ext =
        ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB ∧
      ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB = 2 * w_adh * volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) ∧
      ((∀ s : B, G_loc s = w_adh) →
        ((1 / 2) * ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) := by
  have hsub0 : ∀ S : Set R2, ((fun x : R2 => x - (0 : R2)) '' S) = S := fun S => by simp
  have hX0 : ExtensionInput ((fun x : R2 => x - (0 : R2)) '' U) := by rwa [hsub0]
  have hHad0 : HasDerivAt
      (fun lam1 => E_twoParam E ((fun x : R2 => x - (0 : R2)) '' Ω) (fun y => h (y + (0 : R2))) d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s - (0 : R2)) (normal s) ∂μB) 1 := by
    simpa [hsub0] using hHadamard
  simpa only [sub_zero] using
    thm_1c_shifted_from_Hhalf_profile (w_adh := w_adh) D ho hbdd hf 0 0 hU hU_fin hsub hX0
      hdiff hfderiv_cont hh_L2 hh_gag (by simpa using hrh_meas) (by simpa using hrh_L2)
      (by simpa using hrh_gag) μB pos normal G_loc hHad0

end Paper
end AdhesionContactLaw
