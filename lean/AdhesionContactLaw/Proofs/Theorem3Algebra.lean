module

public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Real

namespace AdhesionContactLaw

/-! ### Theorem 3a — Exact Nonnegative-Square Deficit Identity, Bound, Scale-Invariance, and Sphere Limit -/

/-- Exact JKR Virial Quadratic (Theorem 3a, eq. (3.1)):
Given Theorem 1c's boundary dilatation identity with Euler homogeneity `⟨p, x·∇h⟩ = α ⟨p, h⟩`,
Pythagorean decomposition `U_el = U_rough + F_pull^2 / (2 K)`, and linear load decomposition
`⟨p, h⟩ = -2 U_rough - F_pull d0`, we obtain
`(1 + 2α) U_rough + α F_pull d0 + F_pull^2 / (2 K) + D_dil = 2 w A`. -/
theorem thm3a_virial_quadratic {α w K A d0 U_rough F_pull D_dil_val U_el_val p_dot_h : ℝ}
    (h_virial : U_el_val - α * p_dot_h + D_dil_val = 2 * w * A)
    (h_pyth : U_el_val = U_rough + F_pull ^ 2 / (2 * K))
    (h_pair : -p_dot_h = 2 * U_rough + F_pull * d0) :
    (1 + 2 * α) * U_rough + α * F_pull * d0 + F_pull ^ 2 / (2 * K) + D_dil_val = 2 * w * A := by
  linear_combination h_virial - h_pyth - α * h_pair

/-- Exact Two-Term Nonnegative-Square Deficit Identity (Theorem 3a, eq. (3.2)):
Given the JKR virial quadratic (3.1) with `K > 0`, `α > 0`, `U_rough > 0`, and `α K d0 + S_α > 0`,
`B_alpha w α K A d0 U_rough - F_pull = ((F_pull - S_alpha)^2 + 2 K D_dil) / (2 (α K d0 + S_alpha))`. -/
theorem thm3a_nonneg_square_deficit {α w K A d0 U_rough F_pull D_dil_val : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hU : 0 < U_rough)
    (hden : 0 < α * K * d0 + S_alpha α K U_rough)
    (hquad : (1 + 2 * α) * U_rough + α * F_pull * d0 + F_pull ^ 2 / (2 * K) + D_dil_val = 2 * w * A) :
    B_alpha w α K A d0 U_rough - F_pull =
      ((F_pull - S_alpha α K U_rough) ^ 2 + 2 * K * D_dil_val) /
        (2 * (α * K * d0 + S_alpha α K U_rough)) := by
  unfold B_alpha
  have hS_sq : S_alpha α K U_rough ^ 2 = 2 * (1 + 2 * α) * K * U_rough := by
    unfold S_alpha
    exact Real.sq_sqrt (by positivity)
  have hK_ne : K ≠ 0 := ne_of_gt hK
  have hden_ne : α * K * d0 + S_alpha α K U_rough ≠ 0 := ne_of_gt hden
  have hmul : 2 * K * (2 * w * A) =
      2 * (1 + 2 * α) * K * U_rough + 2 * α * K * F_pull * d0 + F_pull ^ 2 + 2 * K * D_dil_val := by
    have := congrArg (fun x => 2 * K * x) hquad
    have hK2 : 2 * K * (F_pull ^ 2 / (2 * K)) = F_pull ^ 2 :=
      mul_div_cancel₀ _ (by positivity)
    linear_combination -this + hK2
  rw [eq_div_iff (by linarith : 2 * (α * K * d0 + S_alpha α K U_rough) ≠ 0)]
  have hdiv : 2 * w * K * A / (α * K * d0 + S_alpha α K U_rough) *
      (2 * (α * K * d0 + S_alpha α K U_rough)) = 2 * (2 * w * K * A) := by
    calc
      2 * w * K * A / (α * K * d0 + S_alpha α K U_rough) *
          (2 * (α * K * d0 + S_alpha α K U_rough))
          = 2 * (2 * w * K * A / (α * K * d0 + S_alpha α K U_rough) *
              (α * K * d0 + S_alpha α K U_rough)) := by ring
      _ = 2 * (2 * w * K * A) := by rw [div_mul_cancel₀ _ hden_ne]
  linear_combination hdiv + hmul - hS_sq

/-- Universal Patch-Wise JKR Pull-Off Inequality & Exact Equality Criterion (Theorem 3a, eq. (3.3)):
For any dilation-subcritical patch (`D_dil ≥ 0`), `F_pull ≤ B_alpha w α K A d0 U_rough`, with
equality if and only if `F_pull = S_alpha α K U_rough` and `D_dil = 0`. -/
theorem thm3a_bound_and_equality {α w K A d0 U_rough F_pull D_dil_val : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hU : 0 < U_rough)
    (hden : 0 < α * K * d0 + S_alpha α K U_rough)
    (hD : 0 ≤ D_dil_val)
    (hquad : (1 + 2 * α) * U_rough + α * F_pull * d0 + F_pull ^ 2 / (2 * K) + D_dil_val = 2 * w * A) :
    F_pull ≤ B_alpha w α K A d0 U_rough ∧
      (F_pull = B_alpha w α K A d0 U_rough ↔
        F_pull = S_alpha α K U_rough ∧ D_dil_val = 0) := by
  have hdef := thm3a_nonneg_square_deficit hα hK hU hden hquad
  have h2den : 0 < 2 * (α * K * d0 + S_alpha α K U_rough) := by linarith
  have hnum_nn : 0 ≤ (F_pull - S_alpha α K U_rough) ^ 2 + 2 * K * D_dil_val := by
    nlinarith [sq_nonneg (F_pull - S_alpha α K U_rough)]
  have hdiff_nn : 0 ≤ B_alpha w α K A d0 U_rough - F_pull := by
    rw [hdef]
    exact div_nonneg hnum_nn (le_of_lt h2den)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hzero : ((F_pull - S_alpha α K U_rough) ^ 2 + 2 * K * D_dil_val) /
        (2 * (α * K * d0 + S_alpha α K U_rough)) = 0 := by
      rw [← hdef, heq, sub_self]
    rw [div_eq_zero_iff] at hzero
    have hsum : (F_pull - S_alpha α K U_rough) ^ 2 + 2 * K * D_dil_val = 0 :=
      hzero.resolve_right (ne_of_gt h2den)
    have hsq0 : (F_pull - S_alpha α K U_rough) ^ 2 = 0 := by
      nlinarith [sq_nonneg (F_pull - S_alpha α K U_rough)]
    have hD0 : 2 * K * D_dil_val = 0 := by linarith
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0), ?_⟩
    exact (mul_eq_zero.mp hD0).resolve_left (by positivity)
  · rintro ⟨hF, hD0⟩
    have : B_alpha w α K A d0 U_rough - F_pull = 0 := by
      rw [hdef, hF, hD0]
      simp
    linarith

/-- Scale-invariance and $E^*$-independence of $\mathcal{B}_2(\Omega; \mathbf{H})$ at $\alpha = 2$
(Theorem 3a(3)): rescaling $\Omega \mapsto \lambda \Omega$ ($\lambda > 0$) and modulus $E^* \mapsto c E^*$
($c > 0$) leaves `B_alpha w 2` identically invariant. -/
theorem thm3a_alpha2_scale_and_modulus_invariant
    {w K A d0 U_rough lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    B_alpha w 2 (c * lam * K) (lam ^ 2 * A) (lam ^ 2 * d0) (c * lam ^ 5 * U_rough) =
      B_alpha w 2 K A d0 U_rough := by
  unfold B_alpha S_alpha
  have hcl : 0 < c * lam ^ 3 := by positivity
  have hsqrt : Real.sqrt (2 * (1 + 2 * 2) * (c * lam * K) * (c * lam ^ 5 * U_rough)) =
      (c * lam ^ 3) * Real.sqrt (2 * (1 + 2 * 2) * K * U_rough) := by
    have hrew : 2 * (1 + 2 * 2) * (c * lam * K) * (c * lam ^ 5 * U_rough) =
        (c * lam ^ 3) ^ 2 * (2 * (1 + 2 * 2) * K * U_rough) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hcl)]
  rw [hsqrt]
  have hne : c * lam ^ 3 ≠ 0 := ne_of_gt hcl
  calc
    2 * w * (c * lam * K) * (lam ^ 2 * A) /
        (2 * (c * lam * K) * (lam ^ 2 * d0) +
          c * lam ^ 3 * Real.sqrt (2 * (1 + 2 * 2) * K * U_rough))
        = ((c * lam ^ 3) * (2 * w * K * A)) /
          ((c * lam ^ 3) * (2 * K * d0 + Real.sqrt (2 * (1 + 2 * 2) * K * U_rough))) := by ring
    _ = 2 * w * K * A / (2 * K * d0 + Real.sqrt (2 * (1 + 2 * 2) * K * U_rough)) :=
          mul_div_mul_left _ _ hne

/-- Exact spherical JKR limit (Theorem 3a(3)):
For a sphere of radius `R > 0` on circular disk `D_a` (`a > 0`, `E_star > 0`),
`2 * K * d0 = S_2 = 4 E* a^3 / (3 R)` and `B_2 = (3/2) π w R`. -/
theorem thm3a_sphere_exact {E_star w R a : ℝ} (hE : 0 < E_star) (hR : 0 < R) (ha : 0 < a) :
    let K := 2 * E_star * a
    let A := Real.pi * a ^ 2
    let d0 := a ^ 2 / (3 * R)
    let U_rough := 4 * E_star * a ^ 5 / (45 * R ^ 2)
    2 * K * d0 = 4 * E_star * a ^ 3 / (3 * R) ∧
      S_alpha 2 K U_rough = 4 * E_star * a ^ 3 / (3 * R) ∧
      B_alpha w 2 K A d0 U_rough = (3 / 2) * Real.pi * w * R := by
  intro K A d0 U_rough
  have hS : S_alpha 2 K U_rough = 4 * E_star * a ^ 3 / (3 * R) := by
    unfold S_alpha
    have harg : 2 * (1 + 2 * 2) * K * U_rough = (4 * E_star * a ^ 3 / (3 * R)) ^ 2 := by
      dsimp only [K, U_rough]
      field_simp [ne_of_gt hR]
      ring
    rw [harg, Real.sqrt_sq (by positivity)]
  have h2Kd0 : 2 * K * d0 = 4 * E_star * a ^ 3 / (3 * R) := by
    dsimp only [K, d0]
    field_simp [ne_of_gt hR]
    ring
  refine ⟨h2Kd0, hS, ?_⟩
  unfold B_alpha
  rw [hS]
  dsimp only [K, A, d0]
  have hEne : E_star ≠ 0 := ne_of_gt hE
  have hRne : R ≠ 0 := ne_of_gt hR
  have hane : a ≠ 0 := ne_of_gt ha
  field_simp [hEne, hRne, hane]
  ring

/-! ### Corollary 1 — Exact Conical JKR Pull-Off (α = 1) -/

/-- Exact Conical JKR Virial Quadratic, Global Pull-Off Maximum, and Fixed-Patch Bound (Corollary 1):
For a rigid cone $h(r) = r \tan\theta$ on circular disk $D_a$ ($D_{\mathrm{dil}} = 0$):
1. Virial quadratic (3.1) becomes $(F_{\mathrm{pull}} + \frac{\pi}{2} E^* a^2 \tan\theta)^2 = 8\pi E^* w a^3$.
2. For every $a > 0$ satisfying the quadratic, $F_{\mathrm{pull}} \le \frac{54 w^2}{\pi E^* \tan^3\theta}$,
   with exact equality attained at $a_* = \frac{18 w}{\pi E^* \tan^2\theta}$, where $F_{\mathrm{pull}} = \frac{1}{3} S_1(D_{a_*})$.
3. The fixed-patch bound is $\mathcal{B}_1(D_a) = 4 w a / \tan\theta$. -/
theorem cor1_conical_jkr {E_star w t : ℝ} (hE : 0 < E_star) (hw : 0 < w) (ht : 0 < t) :
    (∀ (a F_pull : ℝ), 0 < a →
      let K := 2 * E_star * a
      let A := Real.pi * a ^ 2
      let d0 := (Real.pi / 4) * a * t
      let U_rough := (Real.pi ^ 2 / 48) * E_star * a ^ 3 * t ^ 2
      ((1 + 2 * 1) * U_rough + 1 * F_pull * d0 + F_pull ^ 2 / (2 * K) = 2 * w * A ↔
        (F_pull + (Real.pi / 2) * E_star * a ^ 2 * t) ^ 2 = 8 * Real.pi * E_star * w * a ^ 3)) ∧
    (∀ (a F_pull : ℝ), 0 < a →
      (F_pull + (Real.pi / 2) * E_star * a ^ 2 * t) ^ 2 = 8 * Real.pi * E_star * w * a ^ 3 →
      F_pull ≤ 54 * w ^ 2 / (Real.pi * E_star * t ^ 3)) ∧
    (let a_opt := 18 * w / (Real.pi * E_star * t ^ 2)
     let F_opt := 54 * w ^ 2 / (Real.pi * E_star * t ^ 3)
     let K_opt := 2 * E_star * a_opt
     let U_opt := (Real.pi ^ 2 / 48) * E_star * a_opt ^ 3 * t ^ 2
     0 < a_opt ∧
       (F_opt + (Real.pi / 2) * E_star * a_opt ^ 2 * t) ^ 2 = 8 * Real.pi * E_star * w * a_opt ^ 3 ∧
       F_opt = (1 / 3) * S_alpha 1 K_opt U_opt) ∧
    (∀ (a : ℝ), 0 < a →
      B_alpha w 1 (2 * E_star * a) (Real.pi * a ^ 2) ((Real.pi / 4) * a * t)
        ((Real.pi ^ 2 / 48) * E_star * a ^ 3 * t ^ 2) = 4 * w * a / t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hEne : E_star ≠ 0 := ne_of_gt hE
  have hpine : Real.pi ≠ 0 := ne_of_gt hpi
  have htne : t ≠ 0 := ne_of_gt ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: exact quadratic equivalence
    intro a F_pull ha
    dsimp only
    have hane : a ≠ 0 := ne_of_gt ha
    constructor
    · intro hq
      have hmul := congrArg (fun x => 4 * E_star * a * x) hq
      field_simp [hEne, hane] at hmul ⊢
      nlinarith
    · intro hsq
      have h4 : 4 * E_star * a ≠ 0 := by positivity
      apply mul_left_cancel₀ h4
      field_simp [hEne, hane]
      nlinarith
  · -- Part 2: global upper bound over all a > 0
    intro a F_pull ha hsq
    -- Write s = √a > 0, then F_pull + c1 s^4 ≤ √(c2) s^3 where √(c2) = √(8π E* w)
    -- Better: by AM-GM on 3 copies of (π/2 E* a^2 t)/3 and 1 copy of F_max,
    -- directly use the cubic factorization:
    -- Let y = (π E* t^2 / (18 w)) * a > 0; wait: √(8π E* w a^3) - (π/2) E* a^2 t ≤ 54 w^2 / (π E* t^3)
    -- Setting u = √(π E* t^2 a / (18 w)) > 0, then a = 18 w u^2 / (π E* t^2),
    -- √(8π E* w a^3) = 12 * 18 w^2 u^3 / (π E* t^3) = 216 w^2 u^3 / (π E* t^3) ... let's check:
    -- 8π E* w * (18 w u^2 / (π E* t^2))^3 = 8 * 18^3 w^4 u^6 / (π^2 E*^2 t^6) = (216 w^2 u^3 / (π E* t^3))^2?
    -- Wait: 8 * 18^3 = 8 * 5832 = 46656 = 216^2! YES!
    -- And (π/2) E* a^2 t = (π/2) E* (324 w^2 u^4 / (π^2 E*^2 t^4)) t = 162 w^2 u^4 / (π E* t^3)!
    -- So F_pull ≤ (216 u^3 - 162 u^4) w^2 / (π E* t^3), and 54 - (216 u^3 - 162 u^4) = 54 (u - 1)^2 (3 u^2 + 2 u + 1) ≥ 0!!
    set u := Real.sqrt (Real.pi * E_star * t ^ 2 * a / (18 * w)) with hu_def
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hu_sq : u ^ 2 = Real.pi * E_star * t ^ 2 * a / (18 * w) :=
      Real.sq_sqrt (by positivity)
    have ha_eq : a = 18 * w * u ^ 2 / (Real.pi * E_star * t ^ 2) := by
      rw [hu_sq]
      field_simp [hpine, hEne, htne, ne_of_gt hw]
    have hrhs : 8 * Real.pi * E_star * w * a ^ 3 =
        (216 * w ^ 2 * u ^ 3 / (Real.pi * E_star * t ^ 3)) ^ 2 := by
      rw [ha_eq]
      field_simp [hpine, hEne, htne]
      ring
    have hF_le : F_pull + (Real.pi / 2) * E_star * a ^ 2 * t ≤
        216 * w ^ 2 * u ^ 3 / (Real.pi * E_star * t ^ 3) := by
      have hnonneg : 0 ≤ 216 * w ^ 2 * u ^ 3 / (Real.pi * E_star * t ^ 3) := by positivity
      nlinarith [sq_nonneg (F_pull + (Real.pi / 2) * E_star * a ^ 2 * t -
        216 * w ^ 2 * u ^ 3 / (Real.pi * E_star * t ^ 3)), hsq, hrhs]
    have hshift : (Real.pi / 2) * E_star * a ^ 2 * t =
        162 * w ^ 2 * u ^ 4 / (Real.pi * E_star * t ^ 3) := by
      rw [ha_eq]
      field_simp [hpine, hEne, htne]
      ring
    have hpoly : 0 ≤ 54 * (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) := by positivity
    have hscale : 0 ≤ w ^ 2 / (Real.pi * E_star * t ^ 3) := by positivity
    have hdiff : 0 ≤ (54 * (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1)) *
        (w ^ 2 / (Real.pi * E_star * t ^ 3)) := mul_nonneg hpoly hscale
    have halg : (54 * (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1)) *
        (w ^ 2 / (Real.pi * E_star * t ^ 3)) =
        54 * w ^ 2 / (Real.pi * E_star * t ^ 3) -
          (216 * w ^ 2 * u ^ 3 / (Real.pi * E_star * t ^ 3) -
            162 * w ^ 2 * u ^ 4 / (Real.pi * E_star * t ^ 3)) := by ring
    linarith
  · -- Part 3: exact attainment at a_opt and F_opt = (1/3) S_1
    dsimp only
    refine ⟨by positivity, ?_, ?_⟩
    · field_simp [hpine, hEne, htne]
      ring
    · unfold S_alpha
      have harg : 2 * (1 + 2 * 1) * (2 * E_star * (18 * w / (Real.pi * E_star * t ^ 2))) *
          ((Real.pi ^ 2 / 48) * E_star * (18 * w / (Real.pi * E_star * t ^ 2)) ^ 3 * t ^ 2) =
          (162 * w ^ 2 / (Real.pi * E_star * t ^ 3)) ^ 2 := by
        field_simp [hpine, hEne, htne]
        ring
      rw [harg, Real.sqrt_sq (by positivity)]
      ring
  · -- Part 4: fixed-patch bound B_1(D_a) = 4 w a / t
    intro a ha
    unfold B_alpha S_alpha
    have harg : 2 * (1 + 2 * 1) * (2 * E_star * a) *
        ((Real.pi ^ 2 / 48) * E_star * a ^ 3 * t ^ 2) =
        ((Real.pi / 2) * E_star * a ^ 2 * t) ^ 2 := by ring
    rw [harg, Real.sqrt_sq (by positivity)]
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp [hpine, hEne, htne, hane]
    ring

/-! ### Exact 2×2 Schur-Complement Algebra (Theorem 3b Step 7) -/

/-- Exact $2\times 2$ Schur-complement identity for a symmetric positive-definite $2\times 2$ matrix
$\mathbf{M} = \begin{pmatrix} m_0 & m_1 \\ m_1 & m_2 \end{pmatrix}$:
$\boldsymbol{\kappa}^\top \mathbf{M}^{-1} \boldsymbol{\kappa} = \frac{\kappa_1^2}{m_0} + \frac{(m_1 \kappa_1 - m_0 \kappa_2)^2}{m_0 (m_0 m_2 - m_1^2)}$. -/
theorem schur_complement_2x2 {m0 m1 m2 k1 k2 : ℝ} (hm0 : m0 ≠ 0) (hdet : m0 * m2 - m1 ^ 2 ≠ 0) :
    (m2 * k1 ^ 2 - 2 * m1 * k1 * k2 + m0 * k2 ^ 2) / (m0 * m2 - m1 ^ 2) =
      k1 ^ 2 / m0 + (m1 * k1 - m0 * k2) ^ 2 / (m0 * (m0 * m2 - m1 ^ 2)) := by
  rw [div_add_div _ _ hm0 (mul_ne_zero hm0 hdet),
      div_eq_div_iff hdet (mul_ne_zero hm0 (mul_ne_zero hm0 hdet))]
  ring

/-- Core algebraic step of Theorem 3b:
Given $m_0 = 4 K > 0$, $\det \mathbf{M} = m_0 m_2 - m_1^2 > 0$, $R_1 > R_2 > 0$, $g \in (0, 1]$,
and $m_1 > 0$ when $g < 1$, the closed-form elliptical ceiling `B2_ellipsoid w r1 r2 g` is
strictly less than `(3/2) * π * w * √(r1 * r2)`. -/
theorem thm3b_pointwise_strict_lt {w r1 r2 g : ℝ}
    (hw : 0 < w) (hr2 : 0 < r2) (hr12 : r2 < r1) (hg0 : 0 < g) (_hg1 : g ≤ 1)
    (hKpos : 0 < ellipticK (1 - g ^ 2))
    (hdet : 0 < M0_closed (1 - g ^ 2) * M2_closed (1 - g ^ 2) - M1_closed (1 - g ^ 2) ^ 2)
    (hM1_pos : g < 1 → 0 < M1_closed (1 - g ^ 2)) :
    B2_ellipsoid w r1 r2 g < (3 / 2) * Real.pi * w * Real.sqrt (r1 * r2) := by
  have hr1 : 0 < r1 := lt_trans hr2 hr12
  have hre_pos : 0 < Real.sqrt (r1 * r2) := Real.sqrt_pos.mpr (mul_pos hr1 hr2)
  set m := 1 - g ^ 2
  set k1 := (1 / 2 : ℝ) * (r1⁻¹ + g ^ 2 * r2⁻¹)
  set k2 := (1 / 2 : ℝ) * (r1⁻¹ - g ^ 2 * r2⁻¹)
  set m0 := M0_closed m
  set m1 := M1_closed m
  set m2 := M2_closed m
  have hm0_eq : m0 = 4 * ellipticK m := rfl
  have hm0_pos : 0 < m0 := by rw [hm0_eq]; linarith
  have hk1_pos : 0 < k1 := by positivity
  have hschur : ellipQuadForm m k1 k2 =
      k1 ^ 2 / m0 + (m1 * k1 - m0 * k2) ^ 2 / (m0 * (m0 * m2 - m1 ^ 2)) :=
    schur_complement_2x2 (ne_of_gt hm0_pos) (ne_of_gt hdet)
  have hQ_ge : k1 ^ 2 / m0 ≤ ellipQuadForm m k1 k2 := by
    rw [hschur]
    have : 0 ≤ (m1 * k1 - m0 * k2) ^ 2 / (m0 * (m0 * m2 - m1 ^ 2)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hm0_pos) (le_of_lt hdet))
    linarith
  -- Key step: show k1 ≥ g / √(r1 * r2) AND strict inequality in either k1 > g/R_e or Q > k1^2/m0!
  have hre_sq : Real.sqrt (r1 * r2) ^ 2 = r1 * r2 := Real.sq_sqrt (le_of_lt (mul_pos hr1 hr2))
  have hk1_diff : k1 - g / Real.sqrt (r1 * r2) =
      (1 / 2 : ℝ) * ((Real.sqrt r1)⁻¹ - g * (Real.sqrt r2)⁻¹) ^ 2 := by
    rw [Real.sqrt_mul (le_of_lt hr1)]
    set s1 := Real.sqrt r1
    set s2 := Real.sqrt r2
    have hs1 : s1 ^ 2 = r1 := Real.sq_sqrt (le_of_lt hr1)
    have hs2 : s2 ^ 2 = r2 := Real.sq_sqrt (le_of_lt hr2)
    have hs1ne : s1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr1)
    have hs2ne : s2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr2)
    dsimp only [k1]
    rw [← hs1, ← hs2]
    field_simp
    ring
  have hk1_ge : g / Real.sqrt (r1 * r2) ≤ k1 := by
    linarith [hk1_diff, sq_nonneg ((Real.sqrt r1)⁻¹ - g * (Real.sqrt r2)⁻¹)]
  -- Show strict inequality: either k1 > g / R_e, or k1 = g / R_e (which forces g^2 = r2/r1 < 1, k2 = 0, m1 > 0, so Q > k1^2/m0!)
  have hstrict_or : g / Real.sqrt (r1 * r2) < k1 ∨ k1 ^ 2 / m0 < ellipQuadForm m k1 k2 := by
    by_cases hk : g / Real.sqrt (r1 * r2) < k1
    · exact Or.inl hk
    · right
      have hkeq : k1 = g / Real.sqrt (r1 * r2) := le_antisymm (not_lt.mp hk) hk1_ge
      have hsq0 : ((Real.sqrt r1)⁻¹ - g * (Real.sqrt r2)⁻¹) ^ 2 = 0 := by
        linarith [hk1_diff, hkeq]
      have hinv : (Real.sqrt r1)⁻¹ = g * (Real.sqrt r2)⁻¹ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hg2 : g ^ 2 = r2 / r1 := by
        have hsq' := congrArg (fun x => x ^ 2) hinv
        simp only [inv_pow, mul_pow, Real.sq_sqrt (le_of_lt hr1), Real.sq_sqrt (le_of_lt hr2)] at hsq'
        field_simp [ne_of_gt hr1, ne_of_gt hr2] at hsq' ⊢
        linarith
      have hg_lt_1 : g < 1 := by
        have hg2_lt : g ^ 2 < 1 := by
          rw [hg2, div_lt_one hr1]
          exact hr12
        nlinarith
      have hk2_zero : k2 = 0 := by
        dsimp only [k2]
        rw [hg2]
        field_simp [ne_of_gt hr1, ne_of_gt hr2]
        ring
      have hm1_pos : 0 < m1 := hM1_pos hg_lt_1
      rw [hschur, hk2_zero, mul_zero, sub_zero]
      have hterm : 0 < (m1 * k1) ^ 2 / (m0 * (m0 * m2 - m1 ^ 2)) :=
        div_pos (sq_pos_of_pos (mul_pos hm1_pos hk1_pos)) (mul_pos hm0_pos hdet)
      linarith
  -- Now unwrap B2_ellipsoid and conclude using hstrict_or!
  unfold B2_ellipsoid B_alpha S_alpha
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hKunit_pos : 0 < Real.pi / ellipticK m := div_pos hpi hKpos
  -- Compute the two denominator terms:
  -- Term 1: 2 * (π / K) * ((1/6)*(r1⁻¹ + g^2 r2⁻¹)) = (2π / (3 K)) * k1
  -- Term 2: √(10 * (π / K) * (8π/45) * Q) = (4π / (3 √K)) * √Q ≥ (4π / (3 √K)) * (k1 / (2 √K)) = (2π / (3 K)) * k1!
  have hterm1 : 2 * (Real.pi / ellipticK m) * ((1 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹)) =
      (2 * Real.pi / (3 * ellipticK m)) * k1 := by
    dsimp only [k1]; ring
  have hQ_pos : 0 < ellipQuadForm m k1 k2 :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hk1_pos) hm0_pos) hQ_ge
  have hsqrt_ge : (2 * Real.pi / (3 * ellipticK m)) * k1 ≤
      Real.sqrt (2 * (1 + 2 * 2) * (Real.pi / ellipticK m) *
        (8 * Real.pi / 45 * ellipQuadForm m k1 k2)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * Real.pi / (3 * ellipticK m)) * k1)]
    apply Real.sqrt_le_sqrt
    have hrew : ((2 * Real.pi / (3 * ellipticK m)) * k1) ^ 2 =
        2 * (1 + 2 * 2) * (Real.pi / ellipticK m) * (8 * Real.pi / 45 * (k1 ^ 2 / m0)) := by
      rw [hm0_eq]
      field_simp [ne_of_gt hKpos]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hQ_ge (by positivity)) (by positivity)
  have hden_gt : (4 * Real.pi / (3 * ellipticK m)) * (g / Real.sqrt (r1 * r2)) <
      2 * (Real.pi / ellipticK m) * ((1 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹)) +
        Real.sqrt (2 * (1 + 2 * 2) * (Real.pi / ellipticK m) *
          (8 * Real.pi / 45 * ellipQuadForm m k1 k2)) := by
    rw [hterm1]
    have h2x : (4 * Real.pi / (3 * ellipticK m)) * (g / Real.sqrt (r1 * r2)) =
        2 * ((2 * Real.pi / (3 * ellipticK m)) * (g / Real.sqrt (r1 * r2))) := by ring
    rw [h2x]
    rcases hstrict_or with hk_gt | hQ_gt
    · have h1 : (2 * Real.pi / (3 * ellipticK m)) * (g / Real.sqrt (r1 * r2)) <
          (2 * Real.pi / (3 * ellipticK m)) * k1 :=
        mul_lt_mul_of_pos_left hk_gt (by positivity)
      linarith
    · have hsqrt_gt : (2 * Real.pi / (3 * ellipticK m)) * k1 <
          Real.sqrt (2 * (1 + 2 * 2) * (Real.pi / ellipticK m) *
            (8 * Real.pi / 45 * ellipQuadForm m k1 k2)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * Real.pi / (3 * ellipticK m)) * k1)]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        have hrew : ((2 * Real.pi / (3 * ellipticK m)) * k1) ^ 2 =
            2 * (1 + 2 * 2) * (Real.pi / ellipticK m) * (8 * Real.pi / 45 * (k1 ^ 2 / m0)) := by
          rw [hm0_eq]
          field_simp [ne_of_gt hKpos]
          ring
        rw [hrew]
        exact mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left hQ_gt (by positivity)) (by positivity)
      have h1 : (2 * Real.pi / (3 * ellipticK m)) * (g / Real.sqrt (r1 * r2)) ≤
          (2 * Real.pi / (3 * ellipticK m)) * k1 :=
        mul_le_mul_of_nonneg_left hk1_ge (by positivity)
      linarith
  have hnum_pos : 0 < 2 * w * (Real.pi / ellipticK m) * (Real.pi * g) := by positivity
  have hlhs_pos : 0 < (4 * Real.pi / (3 * ellipticK m)) * (g / Real.sqrt (r1 * r2)) := by positivity
  have hdiv_lt := div_lt_div_of_pos_left hnum_pos hlhs_pos hden_gt
  convert hdiv_lt using 1
  field_simp [ne_of_gt hKpos, ne_of_gt hpi, ne_of_gt hg0, ne_of_gt hre_pos]
  ring

end AdhesionContactLaw
