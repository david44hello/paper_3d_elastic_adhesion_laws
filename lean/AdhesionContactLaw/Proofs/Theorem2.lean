module

public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-! ### Theorem 2a — Exact Ḣ^{1/2} Pythagorean Decomposition -/

/-- **Theorem 2a (Exact $\dot{H}^{1/2}$ Pythagorean Decomposition, eq. (2.1)):**
Given a symmetric bilinear energy form $B$ (with $U[v] = \frac{1}{2} B(v, v)$),
capacitary potential $v_\Omega$ with stiffness $K = B(v_\Omega, v_\Omega) > 0$,
zero-load displacement $u_0$ orthogonal to $v_\Omega$ via the capacitary mean height
$B(u_0, v_\Omega) = \int_\Omega (d_0 - h)\,\sigma_\Omega = 0$, and total field
$u = u_0 + (d - d_0) v_\Omega$ carrying tensile pull-off load $F_{\mathrm{pull}} = -B(u, v_\Omega)$:
1. $B(u_0, v_\Omega) = 0$ (exact $\dot{H}^{1/2}$-orthogonality).
2. $d = d_0 - F_{\mathrm{pull}} / K$.
3. $U[u] = U[u_0] + \frac{F_{\mathrm{pull}}^2}{2 K}$. -/
theorem theorem_2a_pythagoras {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V → V → ℝ)
    (hB_symm : ∀ x y : V, B x y = B y x)
    (hB_add_left : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hB_smul_left : ∀ (c : ℝ) (x y : V), B (c • x) y = c * B x y)
    {u0 vΩ : V} {K d d0 F_pull : ℝ}
    (hK_pos : 0 < K)
    (hK_eq : K = B vΩ vΩ)
    (horth : B u0 vΩ = 0)
    (hF : F_pull = -B (u0 + (d - d0) • vΩ) vΩ) :
    let u := u0 + (d - d0) • vΩ
    B u0 vΩ = 0 ∧
      d = d0 - F_pull / K ∧
      (1 / 2) * B u u = (1 / 2) * B u0 u0 + F_pull ^ 2 / (2 * K) := by
  intro u
  have hB_add_right : ∀ x y z : V, B x (y + z) = B x y + B x z := by
    intro x y z; rw [hB_symm, hB_add_left, hB_symm y x, hB_symm z x]
  have hB_smul_right : ∀ (c : ℝ) (x y : V), B x (c • y) = c * B x y := by
    intro c x y; rw [hB_symm, hB_smul_left, hB_symm y x]
  have hBu_v : B u vΩ = (d - d0) * K := by
    dsimp only [u]
    rw [hB_add_left, horth, zero_add, hB_smul_left, ← hK_eq]
  have hd_eq : d - d0 = -(F_pull / K) := by
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    rw [← neg_div, eq_div_iff hK_ne]
    linarith
  have hd_sol : d = d0 - F_pull / K := by linarith
  have hBuu : B u u = B u0 u0 + (d - d0) ^ 2 * K := by
    dsimp only [u]
    rw [hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_right,
        hB_smul_left, hB_smul_right, hB_symm vΩ u0, horth, ← hK_eq]
    ring
  refine ⟨horth, hd_sol, ?_⟩
  rw [hBuu, hd_eq]
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  field_simp [hK_ne]

/-! ### Theorem 2b — Exact Topological Flat-Punch Pull-Off Laws (h ≡ 0) -/

/-- **Theorem 2a (Exact $\dot{H}^{1/2}$ Pythagorean Decomposition — Proving Orthogonality from
the Capacitary Mean Height `d0 = (∫_Ω h dσ) / K`):**
Derives `B u0 vΩ = 0` directly from the Green pairing `B u0 vΩ = ∫_Ω (d0 - h) dσ` and the
definition of `d0`, then proves `d = d0 - F_pull / K` and
`(1/2) B u u = (1/2) B u0 u0 + F_pull^2 / (2 K)`. -/
theorem theorem_2a_pythagoras_from_mean {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V → V → ℝ)
    (hB_symm : ∀ x y : V, B x y = B y x)
    (hB_add_left : ∀ x y z : V, B (x + y) z = B x z + B y z)
    (hB_smul_left : ∀ (c : ℝ) (x y : V), B (c • x) y = c * B x y)
    {Ω : Set R2} {σ : Measure R2} {h : R2 → ℝ}
    {u0 vΩ : V} {K d F_pull : ℝ}
    (hK_pos : 0 < K)
    (hK_eq : K = B vΩ vΩ)
    (hK_sig : K = ∫ _ in Ω, (1 : ℝ) ∂σ)
    (h_int_1 : IntegrableOn (fun _ : R2 => (1 : ℝ)) Ω σ)
    (h_int_h : IntegrableOn h Ω σ)
    (hB_pair : B u0 vΩ = ∫ x in Ω, ((∫ y in Ω, h y ∂σ) / K - h x) ∂σ)
    (hF : F_pull = -B (u0 + (d - (∫ y in Ω, h y ∂σ) / K) • vΩ) vΩ) :
    let d0 := (∫ y in Ω, h y ∂σ) / K
    let u := u0 + (d - d0) • vΩ
    B u0 vΩ = 0 ∧
      d = d0 - F_pull / K ∧
      (1 / 2) * B u u = (1 / 2) * B u0 u0 + F_pull ^ 2 / (2 * K) := by
  intro d0 u
  have horth : B u0 vΩ = 0 := by
    have h_int_d0 : IntegrableOn (fun _ : R2 => d0) Ω σ := by
      have h := h_int_1.const_mul d0
      simp only [mul_one] at h
      exact h
    rw [hB_pair, integral_sub h_int_d0 h_int_h]
    have hconst : ∫ _ in Ω, d0 ∂σ = d0 * ∫ _ in Ω, (1 : ℝ) ∂σ := by
      rw [← integral_const_mul]; simp
    rw [hconst, ← hK_sig]
    dsimp only [d0]
    rw [div_mul_cancel₀ _ (ne_of_gt hK_pos), sub_self]
  exact theorem_2a_pythagoras B hB_symm hB_add_left hB_smul_left hK_pos hK_eq horth hF

/-- **Theorem 2b (Exact Topological Flat-Punch Pull-Off Laws, eqs. (2.2)–(2.5)):**
For a rigid flat punch ($h \equiv 0$, $U_{\mathrm{rough}} = 0$, $U_{\mathrm{el}} = F_{\mathrm{pull}}^2 / (2 K)$)
with $K > 0$, $w > 0$, $A > 0$, $F_{\mathrm{pull}} \ge 0$, and Hadamard–Kendall identity (2.2)
for every origin shift $\mathbf{x}_0 \in \mathbb{R}^2$:
1. Free-boundary JKR ($G_{\mathrm{loc}} \equiv w$ + 2D Divergence Theorem $\int (\mathbf{x}-\mathbf{x}_0)\cdot\hat{\mathbf{n}} = 2 A$):
   $F_{\mathrm{pull}} = F_{\mathrm{EB}}(w, K, A) = \sqrt{4 w K A}$; on circular disk $D_a$, $F_{\mathrm{EB}} = F_{\mathrm{Kendall}}(E^*, w, a)$.
2. Pinned flat punch ($0 \le G_{\mathrm{loc}} \le w$): for every $\mathbf{x}_0 \in \mathbb{R}^2$,
   $F_{\mathrm{pull}} \le \sqrt{4 w K A_+(\Omega; \mathbf{x}_0)}$, hence
   $F_{\mathrm{pull}} \le \inf_{\mathbf{x}_0 \in \mathbb{R}^2} \sqrt{4 w K A_+(\Omega; \mathbf{x}_0)}$.
3. Star-shaped punch ($(\mathbf{x} - \mathbf{x}_0)\cdot\hat{\mathbf{n}} \ge 0$ on $\partial\Omega$):
   $A_+(\Omega; \mathbf{x}_0) = A$ and $F_{\mathrm{pull}} \le F_{\mathrm{EB}}(w, K, A)$.
4. Strict inequality $F_{\mathrm{pull}} < F_{\mathrm{EB}}(w, K, A)$ whenever star-shaped and
   $\int_{\partial\Omega} (w - G_{\mathrm{loc}}(s))((\mathbf{x}-\mathbf{x}_0)\cdot\hat{\mathbf{n}}(s))\,ds > 0$
   (guaranteed on every non-circular strictly star-shaped $C^2$ punch by fractional Serrin rigidity). -/
theorem theorem_2b_flat_punch {B : Type*} [MeasurableSpace B] {μB : Measure B}
    {pos normal : B → R2} {G_loc : B → ℝ}
    {w K A F_pull : ℝ}
    (_hw : 0 < w) (hK : 0 < K) (hF : 0 ≤ F_pull)
    (hG_nn : ∀ s : B, 0 ≤ G_loc s)
    (h_hk : ∀ x0 : R2, F_pull ^ 2 / (2 * K) = ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB)
    (h_int_G : ∀ x0 : R2, Integrable (fun s : B => G_loc s * inner ℝ (pos s - x0) (normal s)) μB)
    (h_int_pos : ∀ x0 : R2, Integrable (fun s : B => max (inner ℝ (pos s - x0) (normal s)) 0) μB) :
    -- (1) Free-boundary equality
    ((∀ s : B, G_loc s = w) → (∃ x0 : R2, ∫ s : B, inner ℝ (pos s - x0) (normal s) ∂μB = 2 * A) →
      F_pull = F_EB w K A) ∧
    -- (2) Kendall disk identity
    (∀ (E_star a : ℝ), 0 ≤ E_star → 0 ≤ a →
      F_EB w (2 * E_star * a) (Real.pi * a ^ 2) = F_Kendall E_star w a) ∧
    -- (3) Universal pinned ceiling (pointwise & infimum over x0)
    ((∀ s : B, G_loc s ≤ w) →
      (∀ x0 : R2, F_pull ≤ Real.sqrt (4 * w * K * A_plus μB pos normal x0)) ∧
      F_pull ≤ sInf (Set.range (fun x0 : R2 => Real.sqrt (4 * w * K * A_plus μB pos normal x0)))) ∧
    -- (4) Star-shaped specialization & strict inequality
    ((∀ s : B, G_loc s ≤ w) →
      ∀ x0 : R2, (∀ s : B, 0 ≤ inner ℝ (pos s - x0) (normal s)) →
        (∫ s : B, inner ℝ (pos s - x0) (normal s) ∂μB = 2 * A) →
        A_plus μB pos normal x0 = A ∧
        F_pull ≤ F_EB w K A ∧
        (0 < ∫ s : B, (w - G_loc s) * inner ℝ (pos s - x0) (normal s) ∂μB →
          F_pull < F_EB w K A)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Free-boundary JKR
    rintro hGw ⟨x0, hdiv⟩
    have h1 := h_hk x0
    simp_rw [hGw] at h1
    rw [integral_const_mul, hdiv] at h1
    have hsq : F_pull ^ 2 = 4 * w * K * A := by
      have h2K : 2 * K ≠ 0 := by positivity
      have := congrArg (fun z => 2 * K * z) h1
      rw [mul_div_cancel₀ _ h2K] at this
      linarith
    unfold F_EB
    rw [← hsq, Real.sqrt_sq hF]
  · -- (2) Kendall disk value
    intro E_star a _ _
    unfold F_EB F_Kendall
    congr 1
    ring
  · -- (3) Universal pinned ceiling
    intro hGle
    have hpt : ∀ x0 : R2, F_pull ≤ Real.sqrt (4 * w * K * A_plus μB pos normal x0) := by
      intro x0
      have hle_int : ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB ≤
          ∫ s : B, w * max (inner ℝ (pos s - x0) (normal s)) 0 ∂μB := by
        apply integral_mono (h_int_G x0) ((h_int_pos x0).const_mul w)
        intro s
        have h1 : inner ℝ (pos s - x0) (normal s) ≤ max (inner ℝ (pos s - x0) (normal s)) 0 :=
          le_max_left _ _
        have h2 : G_loc s * inner ℝ (pos s - x0) (normal s) ≤
            G_loc s * max (inner ℝ (pos s - x0) (normal s)) 0 :=
          mul_le_mul_of_nonneg_left h1 (hG_nn s)
        have h3 : G_loc s * max (inner ℝ (pos s - x0) (normal s)) 0 ≤
            w * max (inner ℝ (pos s - x0) (normal s)) 0 :=
          mul_le_mul_of_nonneg_right (hGle s) (le_max_right _ _)
        exact le_trans h2 h3
      rw [← h_hk x0, integral_const_mul] at hle_int
      have hA_eq : w * ∫ s : B, max (inner ℝ (pos s - x0) (normal s)) 0 ∂μB =
          2 * w * A_plus μB pos normal x0 := by
        unfold A_plus; ring
      rw [hA_eq] at hle_int
      have hsq : F_pull ^ 2 ≤ 4 * w * K * A_plus μB pos normal x0 := by
        have hmul := mul_le_mul_of_nonneg_left hle_int (show 0 ≤ 2 * K by positivity)
        rw [mul_div_cancel₀ _ (show 2 * K ≠ 0 by positivity)] at hmul
        linarith
      rw [← Real.sqrt_sq hF]
      exact Real.sqrt_le_sqrt hsq
    refine ⟨hpt, ?_⟩
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x0, rfl⟩
    exact hpt x0
  · -- (4) Star-shaped punch & strict inequality
    intro hGle x0 hstar hdiv
    have hAplus : A_plus μB pos normal x0 = A := by
      unfold A_plus
      have hmax : ∀ s : B, max (inner ℝ (pos s - x0) (normal s)) 0 = inner ℝ (pos s - x0) (normal s) :=
        fun s => max_eq_left (hstar s)
      simp_rw [hmax, hdiv]
      ring
    have hF_le : F_pull ≤ F_EB w K A := by
      have h1 : F_pull ≤ Real.sqrt (4 * w * K * A_plus μB pos normal x0) := by
        have hle_int : ∫ s : B, G_loc s * inner ℝ (pos s - x0) (normal s) ∂μB ≤
            ∫ s : B, w * max (inner ℝ (pos s - x0) (normal s)) 0 ∂μB := by
          apply integral_mono (h_int_G x0) ((h_int_pos x0).const_mul w)
          intro s
          exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (hG_nn s))
            (mul_le_mul_of_nonneg_right (hGle s) (le_max_right _ _))
        rw [← h_hk x0, integral_const_mul] at hle_int
        have hA_eq : w * ∫ s : B, max (inner ℝ (pos s - x0) (normal s)) 0 ∂μB =
            2 * w * A_plus μB pos normal x0 := by unfold A_plus; ring
        rw [hA_eq] at hle_int
        have hsq : F_pull ^ 2 ≤ 4 * w * K * A_plus μB pos normal x0 := by
          have hmul := mul_le_mul_of_nonneg_left hle_int (show 0 ≤ 2 * K by positivity)
          rw [mul_div_cancel₀ _ (show 2 * K ≠ 0 by positivity)] at hmul
          linarith
        rw [← Real.sqrt_sq hF]
        exact Real.sqrt_le_sqrt hsq
      rwa [hAplus] at h1
    refine ⟨hAplus, hF_le, ?_⟩
    intro hgap_pos
    have hInt_norm : Integrable (fun s : B => inner ℝ (pos s - x0) (normal s)) μB := by
      have heq : (fun s : B => inner ℝ (pos s - x0) (normal s)) =
          (fun s : B => max (inner ℝ (pos s - x0) (normal s)) 0) := by
        ext s; exact (max_eq_left (hstar s)).symm
      rw [heq]; exact h_int_pos x0
    have hsub : ∫ s : B, (w - G_loc s) * inner ℝ (pos s - x0) (normal s) ∂μB =
        2 * w * A - F_pull ^ 2 / (2 * K) := by
      have hrew : ∀ s : B, (w - G_loc s) * inner ℝ (pos s - x0) (normal s) =
          w * inner ℝ (pos s - x0) (normal s) - G_loc s * inner ℝ (pos s - x0) (normal s) :=
        fun s => sub_mul _ _ _
      simp_rw [hrew]
      rw [integral_sub (hInt_norm.const_mul w) (h_int_G x0), integral_const_mul, hdiv, ← h_hk x0]
      ring
    have hsq_lt : F_pull ^ 2 < 4 * w * K * A := by
      have hlt : F_pull ^ 2 / (2 * K) < 2 * w * A := by linarith
      have hmul := mul_lt_mul_of_pos_left hlt (show 0 < 2 * K by positivity)
      rw [mul_div_cancel₀ _ (show 2 * K ≠ 0 by positivity)] at hmul
      linarith
    unfold F_EB
    rw [← Real.sqrt_sq hF]
    exact Real.sqrt_lt_sqrt (sq_nonneg F_pull) hsq_lt

/-! ### Theorem 2c — Exact Topological Separation for Pinned Hollow Annuli -/

/-- **Theorem 2c Parts (1)–(3) (Exact Annular Separation Equivalence & Outer-Rim Formula):**
For a pinned concentric flat annulus $\Omega_{b,a}$ ($0 < b < a$, $\rho = b/a \in (0, 1)$,
$A = \pi(a^2 - b^2)$) with $K > 0$, $w > 0$, $F_{\mathrm{pull}} \ge 0$,
Hadamard–Kendall balance $F_{\mathrm{pull}}^2 / (2 K) = 2\pi a^2 G_{\mathrm{out}} - 2\pi b^2 G_{\mathrm{in}}$,
detachment onset $\max(G_{\mathrm{out}}, G_{\mathrm{in}}) = w$, and smooth dimensionless stiffness
$\kappa(\rho) = K(\Omega_{\rho, 1})$ with $\tilde{K}(\rho) = \kappa(\rho) (1 - \rho^2)^{-1/2}$:
1. $F_{\mathrm{pull}} > F_{\mathrm{EB}}(w, K, A) \iff G_{\mathrm{out}} > G_{\mathrm{in}}$.
2. At outer-rim detachment ($G_{\mathrm{out}} > G_{\mathrm{in}}$):
   $F_{\mathrm{pull}} = \sqrt{4 w K (\pi a^2 - \pi b^2 G_{\mathrm{in}} / G_{\mathrm{out}})}$.
3. Derivative equivalence: if $G_{\mathrm{out}} = (\kappa(\rho) - \rho \kappa'(\rho)) / (4\pi a)$
   and $G_{\mathrm{in}} = -\kappa'(\rho) / (4\pi a \rho)$, then
   $\tilde{K}'(\rho) = \frac{4\pi a \rho (G_{\mathrm{out}} - G_{\mathrm{in}})}{(1 - \rho^2)^{3/2}}$,
   and consequently $G_{\mathrm{out}} > G_{\mathrm{in}} \iff \tilde{K}'(\rho) > 0$. -/
theorem theorem_2c_annulus_equiv {a b w K F_pull G_out G_in : ℝ}
    (hb : 0 < b) (hba : b < a) (hw : 0 < w) (hK : 0 < K) (hF : 0 ≤ F_pull)
    (_hG_in_nn : 0 ≤ G_in)
    (h_bal : F_pull ^ 2 / (2 * K) = 2 * Real.pi * a ^ 2 * G_out - 2 * Real.pi * b ^ 2 * G_in)
    (h_onset : max G_out G_in = w) :
    let A := Real.pi * (a ^ 2 - b ^ 2)
    (F_EB w K A < F_pull ↔ G_in < G_out) ∧
    (G_in < G_out →
      F_pull = Real.sqrt (4 * w * K * (Real.pi * a ^ 2 - Real.pi * b ^ 2 * (G_in / G_out)))) := by
  intro A
  have ha : 0 < a := lt_trans hb hba
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA_pos : 0 < A := by
    dsimp only [A]
    exact mul_pos hpi (by nlinarith)
  have hF2 : F_pull ^ 2 = 4 * Real.pi * K * (a ^ 2 * G_out - b ^ 2 * G_in) := by
    have hmul := congrArg (fun z => 2 * K * z) h_bal
    rw [mul_div_cancel₀ _ (show 2 * K ≠ 0 by positivity)] at hmul
    linarith
  have hFEB2 : F_EB w K A ^ 2 = 4 * w * K * A := by
    unfold F_EB
    exact Real.sq_sqrt (by positivity)
  constructor
  · -- Equivalence F_EB < F_pull ↔ G_in < G_out
    have hsq_iff : F_EB w K A < F_pull ↔ F_EB w K A ^ 2 < F_pull ^ 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) hF).symm
    rw [hsq_iff, hFEB2, hF2]
    dsimp only [A]
    constructor
    · intro hlt
      by_contra hle
      have hle' : G_out ≤ G_in := not_lt.mp hle
      have hG_in_eq : G_in = w := by rwa [max_eq_right hle'] at h_onset
      have hG_out_le : G_out ≤ w := by linarith
      have hdiff : a ^ 2 * G_out - b ^ 2 * w ≤ w * (a ^ 2 - b ^ 2) := by nlinarith
      have h4 : 0 < 4 * Real.pi * K := by positivity
      have : 4 * Real.pi * K * (a ^ 2 * G_out - b ^ 2 * w) ≤
          4 * Real.pi * K * (w * (a ^ 2 - b ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiff (le_of_lt h4)
      rw [hG_in_eq] at hlt
      linarith
    · intro hlt
      have hG_out_eq : G_out = w := by rwa [max_eq_left (le_of_lt hlt)] at h_onset
      rw [hG_out_eq]
      have h4 : 0 < 4 * Real.pi * K * b ^ 2 := by positivity
      have hdiff : 4 * Real.pi * K * (a ^ 2 * w - b ^ 2 * G_in) -
          4 * w * K * (Real.pi * (a ^ 2 - b ^ 2)) =
          4 * Real.pi * K * b ^ 2 * (w - G_in) := by ring
      have hwG : 0 < w - G_in := by linarith
      nlinarith
  · -- Outer-rim pull-off formula when G_in < G_out
    intro hlt
    have hG_out_eq : G_out = w := by rwa [max_eq_left (le_of_lt hlt)] at h_onset
    have hsq : F_pull ^ 2 = 4 * w * K * (Real.pi * a ^ 2 - Real.pi * b ^ 2 * (G_in / G_out)) := by
      rw [hF2, hG_out_eq]
      field_simp [ne_of_gt hw]
    rw [← hsq, Real.sqrt_sq hF]

/-- Theorem 2c Step 3 (Exact derivative of area-normalized annular stiffness $\tilde{K}(\rho)$):
For $\tilde{K}(\rho) = \kappa(\rho) (1 - \rho^2)^{-1/2}$ ($\rho \in (0, 1)$),
if $G_{\mathrm{out}} = (\kappa(\rho) - \rho \kappa'(\rho)) / (4\pi a)$ and
$G_{\mathrm{in}} = -\kappa'(\rho) / (4\pi a \rho)$, then
$\tilde{K}'(\rho) = \frac{4\pi a \rho (G_{\mathrm{out}} - G_{\mathrm{in}})}{(1 - \rho^2)^{3/2}}$,
and $G_{\mathrm{out}} > G_{\mathrm{in}} \iff \tilde{K}'(\rho) > 0$. -/
theorem theorem_2c_Ktilde_deriv {κ : ℝ → ℝ} {κ' a ρ G_out G_in : ℝ}
    (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκ : HasDerivAt κ κ' ρ)
    (hGout : G_out = (κ ρ - ρ * κ') / (4 * Real.pi * a))
    (hGin : G_in = -κ' / (4 * Real.pi * a * ρ)) :
    let K_tilde := fun r : ℝ => κ r * (1 - r ^ 2) ^ (-(1 / 2 : ℝ))
    HasDerivAt K_tilde
      (4 * Real.pi * a * ρ * (G_out - G_in) / (1 - ρ ^ 2) ^ (3 / 2 : ℝ)) ρ ∧
    (G_in < G_out ↔ 0 < deriv K_tilde ρ) := by
  intro K_tilde
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1m_ne : 1 - ρ ^ 2 ≠ 0 := ne_of_gt h1m
  have hbase : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-2 * ρ) ρ := by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ρ) ρ := by
      simpa [pow_one] using hasDerivAt_pow 2 ρ
    convert (hasDerivAt_const ρ (1 : ℝ)).sub hsq using 1
    ring
  have hpow : HasDerivAt (fun r : ℝ => (1 - r ^ 2) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ) - 1) * (-2 * ρ)) ρ := by
    convert hbase.rpow_const (Or.inl h1m_ne) using 1
    ring
  have hprod : HasDerivAt K_tilde
      (κ' * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) +
        κ ρ * ((-(1 / 2 : ℝ)) * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ) - 1) * (-2 * ρ))) ρ :=
    hκ.mul hpow
  have hderiv_val : κ' * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) +
      κ ρ * ((-(1 / 2 : ℝ)) * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ) - 1) * (-2 * ρ)) =
      4 * Real.pi * a * ρ * (G_out - G_in) / (1 - ρ ^ 2) ^ (3 / 2 : ℝ) := by
    have hnum : 4 * Real.pi * a * ρ * (G_out - G_in) = (1 - ρ ^ 2) * κ' + ρ * κ ρ := by
      rw [hGout, hGin]
      have h4 : 4 * Real.pi * a ≠ 0 := by positivity
      have hρne : ρ ≠ 0 := ne_of_gt hρ0
      field_simp [h4, hρne]
      ring
    rw [hnum]
    have hexp1 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hexp1, Real.rpow_neg (le_of_lt h1m), Real.rpow_neg (le_of_lt h1m)]
    have hpow_rel : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) = (1 - ρ ^ 2) * (1 - ρ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add h1m, Real.rpow_one]
    have hp12_ne : (1 - ρ ^ 2) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1m _)
    rw [hpow_rel]
    field_simp [h1m_ne, hp12_ne]
  have hD : HasDerivAt K_tilde
      (4 * Real.pi * a * ρ * (G_out - G_in) / (1 - ρ ^ 2) ^ (3 / 2 : ℝ)) ρ := by
    rwa [hderiv_val] at hprod
  refine ⟨hD, ?_⟩
  rw [hD.deriv]
  have hfac : 0 < 4 * Real.pi * a * ρ / (1 - ρ ^ 2) ^ (3 / 2 : ℝ) :=
    div_pos (by positivity) (Real.rpow_pos_of_pos h1m _)
  have hrew : 4 * Real.pi * a * ρ * (G_out - G_in) / (1 - ρ ^ 2) ^ (3 / 2 : ℝ) =
      (4 * Real.pi * a * ρ / (1 - ρ ^ 2) ^ (3 / 2 : ℝ)) * (G_out - G_in) := by ring
  rw [hrew, mul_pos_iff_of_pos_left hfac]
  exact ⟨fun h => sub_pos.mpr h, fun h => sub_pos.mp h⟩

/-! ### Theorem 2d — Exact Elastic Cross-Talk Deficit & Contact-Splitting Ceiling -/

/-- **Theorem 2d (Exact Elastic Cross-Talk Deficit & Energy-Balance Contact-Splitting Ceiling, eqs. (2.7)–(2.8)):**
For $N \ge 2$ disjoint islands $\Omega_1, \dots, \Omega_N$ with isolated stiffnesses $K_k$,
total stiffness $K(\Omega) = \sum_k \int_{\Omega_k} \sigma_\Omega$, and symmetric pairing identities
$K_k = \int_{\Omega_k} \sigma_\Omega + \sum_{j \ne k} \int_{\Omega_j} \sigma_\Omega v_{\Omega_k}$:
1. Exact cross-talk deficit:
   $\sum_{k} K_k - K(\Omega) = \sum_k \sum_{j \ne k} \int_{\Omega_j} \sigma_\Omega v_{\Omega_k} > 0$.
2. For $N \ge 2$ congruent circular fibrils of radius $a_1 = a_0 N^{-1/2}$ (total area $A = \pi a_0^2$,
   isolated stiffnesses $K_k = 2 E^* a_1$):
   $F_{\mathrm{EB}}(w, K(\Omega), A) < N^{1/4} F_{\mathrm{Kendall}}(E^*, w, a_0)$. -/
theorem theorem_2d_contact_splitting {N : ℕ} (hN : 2 ≤ N)
    {E_star w a0 K_total : ℝ} (hE : 0 < E_star) (hw : 0 < w) (ha0 : 0 < a0)
    (hK_pos : 0 ≤ K_total)
    {K_island : Fin N → ℝ} {self_charge : Fin N → ℝ} {cross : Fin N → Fin N → ℝ}
    (h_total : K_total = ∑ k : Fin N, self_charge k)
    (h_symm : ∀ k : Fin N, K_island k = self_charge k + ∑ j ∈ Finset.univ.erase k, cross k j)
    (h_cross_pos : ∀ k j : Fin N, j ≠ k → 0 < cross k j) :
    -- (1) Exact cross-talk deficit & strict subadditivity
    (∑ k : Fin N, K_island k) - K_total =
      ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, cross k j ∧
    K_total < ∑ k : Fin N, K_island k ∧
    -- (2) Congruent circular fibril N^{1/4} ceiling
    ((∀ k : Fin N, K_island k = 2 * E_star * (a0 * (N : ℝ) ^ (-(1 / 2 : ℝ)))) →
      F_EB w K_total (Real.pi * a0 ^ 2) < (N : ℝ) ^ ((1 / 4 : ℝ)) * F_Kendall E_star w a0) := by
  have hdeficit : (∑ k : Fin N, K_island k) - K_total =
      ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, cross k j := by
    rw [h_total]
    simp_rw [h_symm]
    rw [Finset.sum_add_distrib]
    ring
  have hN_pos : 0 < N := by omega
  have hdef_pos : 0 < ∑ k : Fin N, ∑ j ∈ Finset.univ.erase k, cross k j := by
    have h0 : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    have h1 : (⟨1, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)).erase ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]
    have hterm_pos : 0 < cross ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      h_cross_pos _ _ (by simp [Fin.ext_iff])
    have hinner_nn : ∀ k : Fin N, 0 ≤ ∑ j ∈ Finset.univ.erase k, cross k j := fun k =>
      Finset.sum_nonneg fun j hj => le_of_lt (h_cross_pos k j (Finset.ne_of_mem_erase hj))
    have h0_pos : 0 < ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), cross ⟨0, by omega⟩ j :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun j hj => le_of_lt (h_cross_pos _ j (Finset.ne_of_mem_erase hj))) h1)
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum (fun k _ => hinner_nn k) h0)
  have hsub : K_total < ∑ k : Fin N, K_island k := by linarith
  refine ⟨hdeficit, hsub, ?_⟩
  intro hcong
  have hsum_eq : ∑ k : Fin N, K_island k = 2 * E_star * a0 * (N : ℝ) ^ ((1 / 2 : ℝ)) := by
    simp_rw [hcong]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hpow : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ ((1 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNR_pos]
      norm_num
    calc
      (N : ℝ) * (2 * E_star * (a0 * (N : ℝ) ^ (-(1 / 2 : ℝ))))
          = 2 * E_star * a0 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 2 * E_star * a0 * (N : ℝ) ^ ((1 / 2 : ℝ)) := by rw [hpow]
  have hK_lt : K_total < 2 * E_star * a0 * (N : ℝ) ^ ((1 / 2 : ℝ)) := by rwa [hsum_eq] at hsub
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold F_EB F_Kendall
  have hN14_pos : 0 < (N : ℝ) ^ ((1 / 4 : ℝ)) := Real.rpow_pos_of_pos hNR_pos _
  have hrhs_sq : ((N : ℝ) ^ ((1 / 4 : ℝ)) * Real.sqrt (8 * Real.pi * E_star * w * a0 ^ 3)) ^ 2 =
      4 * w * (2 * E_star * a0 * (N : ℝ) ^ ((1 / 2 : ℝ))) * (Real.pi * a0 ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((N : ℝ) ^ ((1 / 4 : ℝ))) 2,
        ← Real.rpow_mul (le_of_lt hNR_pos)]
    norm_num
    ring
  rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hN14_pos) (Real.sqrt_nonneg _)), hrhs_sq]
  apply Real.sqrt_lt_sqrt (by positivity)
  have hfac : 0 < 4 * w * (Real.pi * a0 ^ 2) := by positivity
  nlinarith

end AdhesionContactLaw
