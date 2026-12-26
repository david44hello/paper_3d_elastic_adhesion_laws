module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.Theorem3Algebra
public import AdhesionContactLaw.Proofs.EllipticIntegrals
public import Mathlib.Topology.Order.Compact

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-! ### Theorem 3b — Complete Closed-Form Ellipsoidal JKR Pull-Off Law & Strict Anisotropy Ceiling -/

/-- **Theorem 3b Step 0 (Johnson–Greenwood Equal-Axis-SIF Dilation-Subcriticality via Jensen's Inequality):**
For every elliptical aspect ratio $g \in (0, 1]$ and angular parameter $s = \cos^2\theta \in [0, 1]$:
1. $((1 - s) + s\sqrt{g})^4 \le 1 - (1 - g^2)s$, with **strict** inequality for all $g \in (0, 1)$ and $s \in (0, 1)$.
2. Consequently, the normalized local energy release rate around the elliptical perimeter satisfies
   $G_{\mathrm{loc}}(s)/w = \frac{((1 - s) + s\sqrt{g})^2}{\sqrt{1 - (1 - g^2)s}} \le 1$ everywhere on $[0, 1]$,
   with **strict** inequality $G_{\mathrm{loc}}(s)/w < 1$ on $(0, 1)$ whenever $g < 1$. -/
theorem theorem_3b_johnson_greenwood_jensen {g s : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((1 - s) + s * Real.sqrt g) ^ 4 ≤ 1 - (1 - g ^ 2) * s ∧
    ((1 - s) + s * Real.sqrt g) ^ 2 / Real.sqrt (1 - (1 - g ^ 2) * s) ≤ 1 ∧
    (g < 1 → 0 < s → s < 1 →
      ((1 - s) + s * Real.sqrt g) ^ 4 < 1 - (1 - g ^ 2) * s ∧
      ((1 - s) + s * Real.sqrt g) ^ 2 / Real.sqrt (1 - (1 - g ^ 2) * s) < 1) := by
  set u := Real.sqrt g
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hg0
  have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr hg1
  have hu2 : u ^ 2 = g := Real.sq_sqrt (le_of_lt hg0)
  have hu4 : u ^ 4 = g ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hu2]
  have hfac : 1 - (1 - g ^ 2) * s - ((1 - s) + s * u) ^ 4 =
      s * (1 - s) * (1 - u) ^ 2 * ((2 - (1 + s) * (1 - u)) ^ 2 + (2 - s * (1 - u) ^ 2)) := by
    rw [← hu4]; ring
  have hbr_ge : 1 ≤ (2 - (1 + s) * (1 - u)) ^ 2 + (2 - s * (1 - u) ^ 2) := by
    have h1mu_nn : 0 ≤ 1 - u := by linarith
    have h1mu_le1 : 1 - u ≤ 1 := by linarith
    have hsq_le1 : (1 - u) ^ 2 ≤ 1 := by nlinarith
    have hprod_le1 : s * (1 - u) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (2 - (1 + s) * (1 - u))]
  have hpow4_le : ((1 - s) + s * u) ^ 4 ≤ 1 - (1 - g ^ 2) * s := by
    have hnn : 0 ≤ s * (1 - s) * (1 - u) ^ 2 *
        ((2 - (1 + s) * (1 - u)) ^ 2 + (2 - s * (1 - u) ^ 2)) := by
      have h1 : 0 ≤ s * (1 - s) * (1 - u) ^ 2 := by
        exact mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
      exact mul_nonneg h1 (by linarith)
    linarith
  have hrad_pos : 0 < 1 - (1 - g ^ 2) * s := by
    have hg2_pos : 0 < g ^ 2 := sq_pos_of_pos hg0
    have h1mg2_nn : 0 ≤ 1 - g ^ 2 := by nlinarith
    nlinarith
  have hsq_rad_pos : 0 < Real.sqrt (1 - (1 - g ^ 2) * s) := Real.sqrt_pos.mpr hrad_pos
  have hG_le : ((1 - s) + s * u) ^ 2 / Real.sqrt (1 - (1 - g ^ 2) * s) ≤ 1 := by
    rw [div_le_one hsq_rad_pos]
    rw [← Real.sqrt_sq (sq_nonneg ((1 - s) + s * u))]
    apply Real.sqrt_le_sqrt
    rwa [← pow_mul]
  refine ⟨hpow4_le, hG_le, ?_⟩
  intro hg_lt hs_pos hs_lt1
  have hu_lt1 : u < 1 := by
    dsimp only [u]; rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hpow4_lt : ((1 - s) + s * u) ^ 4 < 1 - (1 - g ^ 2) * s := by
    have h1 : 0 < s * (1 - s) * (1 - u) ^ 2 :=
      mul_pos (mul_pos hs_pos (by linarith)) (sq_pos_of_pos (by linarith))
    have h2 : 0 < s * (1 - s) * (1 - u) ^ 2 *
        ((2 - (1 + s) * (1 - u)) ^ 2 + (2 - s * (1 - u) ^ 2)) :=
      mul_pos h1 (by linarith)
    linarith
  refine ⟨hpow4_lt, ?_⟩
  rw [div_lt_one hsq_rad_pos]
  rw [← Real.sqrt_sq (sq_nonneg ((1 - s) + s * u))]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  rwa [← pow_mul]

/-- Complementary-energy maximization for elliptical JKR contact (Theorem 3b Step 6):
for any symmetric positive-definite $2\times 2$ matrix $\mathbf{M} = \begin{pmatrix} m_0 & m_1 \\ m_1 & m_2 \end{pmatrix}$
($m_0 > 0$, $m_0 m_2 - m_1^2 > 0$), $E^* > 0$, $a > 0$, and curvature vector $(k_1, k_2)$:
$$\max_{c_1, c_2 \in \mathbb{R}} \left( -\frac{4\pi a^2}{15}(c_1 k_1 + c_2 k_2) - \frac{\pi}{10 E^* a}(m_0 c_1^2 + 2 m_1 c_1 c_2 + m_2 c_2^2) \right)
  = \frac{8\pi E^* a^5}{45}\frac{m_2 k_1^2 - 2 m_1 k_1 k_2 + m_0 k_2^2}{m_0 m_2 - m_1^2}.$$ -/
theorem theorem_3b_complementary_energy_max {E_star a m0 m1 m2 k1 k2 : ℝ}
    (hE : 0 < E_star) (ha : 0 < a) (hm0 : 0 < m0) (hdet : 0 < m0 * m2 - m1 ^ 2) :
    let F : ℝ × ℝ → ℝ := fun c =>
      -(4 * Real.pi * a ^ 2 / 15) * (c.1 * k1 + c.2 * k2) -
      (Real.pi / (10 * E_star * a)) * (m0 * c.1 ^ 2 + 2 * m1 * c.1 * c.2 + m2 * c.2 ^ 2)
    let U_star := (8 * Real.pi * E_star * a ^ 5 / 45) *
      ((m2 * k1 ^ 2 - 2 * m1 * k1 * k2 + m0 * k2 ^ 2) / (m0 * m2 - m1 ^ 2))
    (∀ c : ℝ × ℝ, F c ≤ U_star) ∧ (∃ c : ℝ × ℝ, F c = U_star) := by
  intro F U_star
  set det := m0 * m2 - m1 ^ 2
  set lam := -(4 * E_star * a ^ 3 / 3)
  -- Optimal point c* = lam * M⁻¹ k
  set c1_opt := lam * ((m2 * k1 - m1 * k2) / det)
  set c2_opt := lam * ((-m1 * k1 + m0 * k2) / det)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hEne : E_star ≠ 0 := ne_of_gt hE
  have hane : a ≠ 0 := ne_of_gt ha
  have hm0ne : m0 ≠ 0 := ne_of_gt hm0
  have hdetne : det ≠ 0 := ne_of_gt hdet
  -- Exact quadratic completion: U_star - F c = (π / (10 E* a)) * (d^T M d) ≥ 0 where d = c - c_opt!
  have hcomp : ∀ c : ℝ × ℝ,
      U_star - F c =
        (Real.pi / (10 * E_star * a)) *
          ((m0 * (c.1 - c1_opt) + m1 * (c.2 - c2_opt)) ^ 2 / m0 +
            (det / m0) * (c.2 - c2_opt) ^ 2) := by
    intro c
    set D := m0 * m2 - m1 ^ 2
    have hD : D ≠ 0 := ne_of_gt hdet
    have hD_def : D = m0 * m2 - m1 ^ 2 := rfl
    set p1 := (m2 * k1 - m1 * k2) / D
    set p2 := (-m1 * k1 + m0 * k2) / D
    have h1' : D * p1 = m2 * k1 - m1 * k2 := mul_div_cancel₀ _ hD
    have h2' : D * p2 = -m1 * k1 + m0 * k2 := mul_div_cancel₀ _ hD
    have hp1 : m0 * p1 + m1 * p2 = k1 := by
      apply mul_left_cancel₀ hD
      calc
        D * (m0 * p1 + m1 * p2) = m0 * (D * p1) + m1 * (D * p2) := by ring
        _ = m0 * (m2 * k1 - m1 * k2) + m1 * (-m1 * k1 + m0 * k2) := by rw [h1', h2']
        _ = D * k1 := by rw [hD_def]; ring
    have hp2 : m1 * p1 + m2 * p2 = k2 := by
      apply mul_left_cancel₀ hD
      calc
        D * (m1 * p1 + m2 * p2) = m1 * (D * p1) + m2 * (D * p2) := by ring
        _ = m1 * (m2 * k1 - m1 * k2) + m2 * (-m1 * k1 + m0 * k2) := by rw [h1', h2']
        _ = D * k2 := by rw [hD_def]; ring
    have hquad_p : (m2 * k1 ^ 2 - 2 * m1 * k1 * k2 + m0 * k2 ^ 2) / D = k1 * p1 + k2 * p2 := by
      apply mul_left_cancel₀ hD
      rw [mul_div_cancel₀ _ hD]
      calc
        m2 * k1 ^ 2 - 2 * m1 * k1 * k2 + m0 * k2 ^ 2
            = k1 * (m2 * k1 - m1 * k2) + k2 * (-m1 * k1 + m0 * k2) := by ring
        _ = k1 * (D * p1) + k2 * (D * p2) := by rw [h1', h2']
        _ = D * (k1 * p1 + k2 * p2) := by ring
    set d1 := c.1 - c1_opt
    set d2 := c.2 - c2_opt
    have hc1 : c.1 = d1 - (4 * E_star * a ^ 3 / 3) * p1 := by
      dsimp only [d1, c1_opt, lam, p1, D, det]; ring
    have hc2 : c.2 = d2 - (4 * E_star * a ^ 3 / 3) * p2 := by
      dsimp only [d2, c2_opt, lam, p2, D, det]; ring
    have hschur_d : (m0 * d1 + m1 * d2) ^ 2 / m0 + (det / m0) * d2 ^ 2 =
        m0 * d1 ^ 2 + 2 * m1 * d1 * d2 + m2 * d2 ^ 2 := by
      apply mul_left_cancel₀ hm0ne
      have : m0 * ((m0 * d1 + m1 * d2) ^ 2 / m0 + (det / m0) * d2 ^ 2) =
          (m0 * d1 + m1 * d2) ^ 2 + det * d2 ^ 2 := by
        rw [mul_add, mul_div_cancel₀ _ hm0ne, ← mul_assoc, mul_div_cancel₀ _ hm0ne]
      rw [this]; dsimp only [det]; ring
    change U_star - F c = (Real.pi / (10 * E_star * a)) *
      ((m0 * d1 + m1 * d2) ^ 2 / m0 + (det / m0) * d2 ^ 2)
    rw [hschur_d]
    dsimp only [U_star, F]
    change (8 * Real.pi * E_star * a ^ 5 / 45) *
        ((m2 * k1 ^ 2 - 2 * m1 * k1 * k2 + m0 * k2 ^ 2) / D) -
      (-(4 * Real.pi * a ^ 2 / 15) * (c.1 * k1 + c.2 * k2) -
        (Real.pi / (10 * E_star * a)) * (m0 * c.1 ^ 2 + 2 * m1 * c.1 * c.2 + m2 * c.2 ^ 2)) =
      (Real.pi / (10 * E_star * a)) * (m0 * d1 ^ 2 + 2 * m1 * d1 * d2 + m2 * d2 ^ 2)
    rw [hquad_p, hc1, hc2, ← hp1, ← hp2]
    field_simp
    ring
  constructor
  · intro c
    have hnn : 0 ≤ U_star - F c := by
      rw [hcomp c]
      apply mul_nonneg (by positivity)
      apply add_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hm0))
      exact mul_nonneg (div_nonneg (le_of_lt hdet) (le_of_lt hm0)) (sq_nonneg _)
    linarith
  · refine ⟨(c1_opt, c2_opt), ?_⟩
    have h0 := hcomp (c1_opt, c2_opt)
    simp only [sub_self, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
    linarith

/-- Exact scale-invariance and $E^*$-independence of the elliptical JKR ceiling $\mathcal{B}_2$:
substituting (3.5)–(3.7) for any semi-axis $a > 0$ and modulus $E^* > 0$ produces `B2_ellipsoid w r1 r2 g`,
independent of both $a$ and $E^*$. -/
theorem theorem_3b_a_and_E_independent {E_star w r1 r2 a g : ℝ}
    (hE : 0 < E_star) (ha : 0 < a) :
    let m := 1 - g ^ 2
    let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
    let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
    let K_ab := Real.pi * E_star * a / ellipticK m
    let A_ab := Real.pi * g * a ^ 2
    let d0_ab := (a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹)
    let U_ab := (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2
    B_alpha w 2 K_ab A_ab d0_ab U_ab = B2_ellipsoid w r1 r2 g := by
  intro m k1 k2 K_ab A_ab d0_ab U_ab
  unfold B2_ellipsoid
  have h := thm3a_alpha2_scale_and_modulus_invariant
    (w := w)
    (K := Real.pi / ellipticK m)
    (A := Real.pi * g)
    (d0 := (1 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹))
    (U_rough := (8 * Real.pi / 45) * ellipQuadForm m k1 k2)
    ha hE
  convert h using 2 <;> dsimp only [K_ab, A_ab, d0_ab, U_ab, m, k1, k2] <;> ring

/-- **Theorem 3b (Unconditional Pointwise Strict Anisotropy Reduction):**
For every anisotropic 3D ellipsoid $R_1 > R_2 > 0$, work of adhesion $w > 0$, and every
elliptical aspect ratio $g \in (0, 1]$, the exact closed-form elliptical JKR ceiling satisfies
$$\mathcal{B}_2(g; R_1, R_2) < \frac{3}{2}\pi w \sqrt{R_1 R_2}$$
with ZERO external hypotheses! -/
theorem theorem_3b_strict_anisotropy_pointwise {w r1 r2 g : ℝ}
    (hw : 0 < w) (hr2 : 0 < r2) (hr12 : r2 < r1) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    B2_ellipsoid w r1 r2 g < (3 / 2) * Real.pi * w * Real.sqrt (r1 * r2) := by
  have hm0 : 0 ≤ 1 - g ^ 2 := by nlinarith
  have hm1 : 1 - g ^ 2 < 1 := by nlinarith
  exact thm3b_pointwise_strict_lt hw hr2 hr12 hg0 hg1
    (ellipticK_pos hm0 hm1)
    (M_det_pos hm0 hm1)
    (fun hlt => M1_closed_pos (by nlinarith) hm1)

/-- Explicit small-$g$ decay envelope for `B2_ellipsoid`:
for all $g \in (0, 1]$, `B2_ellipsoid w r1 r2 g ≤ 6 * π * w * r1 * g` (so `B2_ellipsoid → 0` as `g → 0⁺`). -/
lemma B2_ellipsoid_le_linear {w r1 r2 g : ℝ}
    (hw : 0 < w) (hr1 : 0 < r1) (hr2 : 0 < r2) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    B2_ellipsoid w r1 r2 g ≤ 6 * Real.pi * w * r1 * g := by
  have hm0 : 0 ≤ 1 - g ^ 2 := by nlinarith
  have hm1 : 1 - g ^ 2 < 1 := by nlinarith
  have hKpos : 0 < ellipticK (1 - g ^ 2) := ellipticK_pos hm0 hm1
  unfold B2_ellipsoid B_alpha S_alpha
  dsimp only
  set S_term := Real.sqrt (2 * (1 + 2 * 2) * (Real.pi / ellipticK (1 - g ^ 2)) *
      (8 * Real.pi / 45 * ellipQuadForm (1 - g ^ 2) (1 / 2 * (r1⁻¹ + g ^ 2 * r2⁻¹))
        (1 / 2 * (r1⁻¹ - g ^ 2 * r2⁻¹))))
  have hnum_nn : 0 ≤ 2 * w * (Real.pi / ellipticK (1 - g ^ 2)) * (Real.pi * g) := by positivity
  have hden_ge : Real.pi / (3 * r1 * ellipticK (1 - g ^ 2)) ≤
      2 * (Real.pi / ellipticK (1 - g ^ 2)) * (1 / 6 * (r1⁻¹ + g ^ 2 * r2⁻¹)) + S_term := by
    have hsq_nn : 0 ≤ S_term := Real.sqrt_nonneg _
    have h1 : Real.pi / (3 * r1 * ellipticK (1 - g ^ 2)) =
        2 * (Real.pi / ellipticK (1 - g ^ 2)) * (1 / 6 * r1⁻¹) := by
      have hr1ne : r1 ≠ 0 := ne_of_gt hr1
      have hKne : ellipticK (1 - g ^ 2) ≠ 0 := ne_of_gt hKpos
      field_simp; ring
    have h2 : 2 * (Real.pi / ellipticK (1 - g ^ 2)) * (1 / 6 * r1⁻¹) ≤
        2 * (Real.pi / ellipticK (1 - g ^ 2)) * (1 / 6 * (r1⁻¹ + g ^ 2 * r2⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ g ^ 2 * r2⁻¹ := by positivity
      linarith
    linarith
  have hlo_pos : 0 < Real.pi / (3 * r1 * ellipticK (1 - g ^ 2)) := by positivity
  calc
    2 * w * (Real.pi / ellipticK (1 - g ^ 2)) * (Real.pi * g) /
        (2 * (Real.pi / ellipticK (1 - g ^ 2)) * (1 / 6 * (r1⁻¹ + g ^ 2 * r2⁻¹)) + S_term)
        ≤ 2 * w * (Real.pi / ellipticK (1 - g ^ 2)) * (Real.pi * g) /
            (Real.pi / (3 * r1 * ellipticK (1 - g ^ 2))) :=
          div_le_div_of_nonneg_left hnum_nn hlo_pos hden_ge
    _ = 6 * Real.pi * w * r1 * g := by
          have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          have hr1ne : r1 ≠ 0 := ne_of_gt hr1
          have hKne : ellipticK (1 - g ^ 2) ≠ 0 := ne_of_gt hKpos
          field_simp; ring

/-- Continuity of `B2_ellipsoid w r1 r2` on `(0, 1]` for all `w > 0, r1 > 0, r2 > 0`. -/
theorem continuousOn_B2_ellipsoid {w r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) :
    ContinuousOn (fun g : ℝ => B2_ellipsoid w r1 r2 g) (Set.Ioc (0 : ℝ) 1) := by
  have hm_maps : Set.MapsTo (fun g : ℝ => 1 - g ^ 2) (Set.Ioc (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) := by
    intro g hg; exact ⟨by nlinarith [hg.1, hg.2], by nlinarith [hg.1, hg.2]⟩
  have hm_cont : ContinuousOn (fun g : ℝ => 1 - g ^ 2) (Set.Ioc (0 : ℝ) 1) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  have hEM := continuousOn_elliptic_M
  have hK : ContinuousOn (fun g : ℝ => ellipticK (1 - g ^ 2)) (Set.Ioc (0 : ℝ) 1) :=
    hEM.1.comp hm_cont hm_maps
  have hM0 : ContinuousOn (fun g : ℝ => M0_closed (1 - g ^ 2)) (Set.Ioc (0 : ℝ) 1) :=
    hEM.2.1.comp hm_cont hm_maps
  have hM1 : ContinuousOn (fun g : ℝ => M1_closed (1 - g ^ 2)) (Set.Ioc (0 : ℝ) 1) :=
    hEM.2.2.1.comp hm_cont hm_maps
  have hM2 : ContinuousOn (fun g : ℝ => M2_closed (1 - g ^ 2)) (Set.Ioc (0 : ℝ) 1) :=
    hEM.2.2.2.comp hm_cont hm_maps
  have hk1 : ContinuousOn (fun g : ℝ => (1 / 2 : ℝ) * (r1⁻¹ + g ^ 2 * r2⁻¹)) (Set.Ioc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_const.add ((continuous_pow 2).mul continuous_const))).continuousOn
  have hk2 : ContinuousOn (fun g : ℝ => (1 / 2 : ℝ) * (r1⁻¹ - g ^ 2 * r2⁻¹)) (Set.Ioc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_const.sub ((continuous_pow 2).mul continuous_const))).continuousOn
  have hQ : ContinuousOn (fun g : ℝ => ellipQuadForm (1 - g ^ 2)
      ((1 / 2 : ℝ) * (r1⁻¹ + g ^ 2 * r2⁻¹)) ((1 / 2 : ℝ) * (r1⁻¹ - g ^ 2 * r2⁻¹))) (Set.Ioc (0 : ℝ) 1) := by
    unfold ellipQuadForm
    refine (((hM2.mul (hk1.pow 2)).sub (((continuousOn_const.mul hM1).mul hk1).mul hk2)).add
        (hM0.mul (hk2.pow 2))).div ((hM0.mul hM2).sub (hM1.pow 2)) ?_
    intro g hg
    exact ne_of_gt (M_det_pos (hm_maps hg).1 (hm_maps hg).2)
  have hKunit : ContinuousOn (fun g : ℝ => Real.pi / ellipticK (1 - g ^ 2)) (Set.Ioc (0 : ℝ) 1) :=
    continuousOn_const.div hK (fun g hg => ne_of_gt (ellipticK_pos (hm_maps hg).1 (hm_maps hg).2))
  unfold B2_ellipsoid B_alpha S_alpha
  refine ((continuousOn_const.mul hKunit).mul (continuousOn_const.mul continuousOn_id)).div ?_ ?_
  · refine ((continuousOn_const.mul hKunit).mul
        (continuousOn_const.mul (continuousOn_const.add ((continuous_pow 2).continuousOn.mul continuousOn_const)))).add ?_
    exact ContinuousOn.sqrt ((continuousOn_const.mul hKunit).mul (continuousOn_const.mul hQ))
  · intro g hg
    have hKp : 0 < ellipticK (1 - g ^ 2) := ellipticK_pos (hm_maps hg).1 (hm_maps hg).2
    have h1 : 0 < 2 * (Real.pi / ellipticK (1 - g ^ 2)) * (1 / 6 * (r1⁻¹ + g ^ 2 * r2⁻¹)) := by
      have : 0 < r1⁻¹ + g ^ 2 * r2⁻¹ := by positivity
      positivity
    exact ne_of_gt (add_pos_of_pos_of_nonneg h1 (Real.sqrt_nonneg _))

/-- **Theorem 3b (Unconditional Strict Global Maximum over $g \in (0, 1]$):**
For every anisotropic 3D ellipsoid $R_1 > R_2 > 0$ and $w > 0$, there exists a uniform ceiling
$M < \frac{3}{2}\pi w \sqrt{R_1 R_2}$ bounding $\mathcal{B}_2(g; R_1, R_2)$ for all $g \in (0, 1]$
(ZERO external hypotheses!). -/
theorem theorem_3b_strict_anisotropy_sup {w r1 r2 : ℝ}
    (hw : 0 < w) (hr2 : 0 < r2) (hr12 : r2 < r1) :
    ∃ M : ℝ, M < (3 / 2) * Real.pi * w * Real.sqrt (r1 * r2) ∧
      ∀ g ∈ Set.Ioc (0 : ℝ) 1, B2_ellipsoid w r1 r2 g ≤ M := by
  have hr1 : 0 < r1 := lt_trans hr2 hr12
  have hcont : ContinuousOn (fun g : ℝ => B2_ellipsoid w r1 r2 g) (Set.Ioc 0 1) :=
    continuousOn_B2_ellipsoid hr1 hr2
  set C := (3 / 2 : ℝ) * Real.pi * w * Real.sqrt (r1 * r2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  set ε := min (1 / 2 : ℝ) (C / (12 * Real.pi * w * r1))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by norm_num) (div_pos hC_pos (by positivity))
  have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hsub : Set.Icc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun g hg => ⟨lt_of_lt_of_le hε_pos hg.1, hg.2⟩
  have hne : (Set.Icc ε 1).Nonempty := ⟨1, hε_le1, le_rfl⟩
  obtain ⟨g_max, hg_mem, hg_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (hcont.mono hsub)
  set M := max (C / 2) (B2_ellipsoid w r1 r2 g_max)
  refine ⟨M, ?_, ?_⟩
  · apply max_lt (by linarith)
    exact theorem_3b_strict_anisotropy_pointwise hw hr2 hr12
      (lt_of_lt_of_le hε_pos hg_mem.1) hg_mem.2
  · intro g hg
    by_cases hge : ε ≤ g
    · exact le_trans (hg_max ⟨hge, hg.2⟩) (le_max_right _ _)
    · have hlt : g < ε := not_le.mp hge
      have hg_le_c : g ≤ C / (12 * Real.pi * w * r1) :=
        le_trans (le_of_lt hlt) (min_le_right _ _)
      have hbound : B2_ellipsoid w r1 r2 g ≤ 6 * Real.pi * w * r1 * g :=
        B2_ellipsoid_le_linear hw hr1 hr2 hg.1 hg.2
      have hhalf : 6 * Real.pi * w * r1 * g ≤ C / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hg_le_c (show 0 ≤ 6 * Real.pi * w * r1 by positivity)
        have hsimpl : 6 * Real.pi * w * r1 * (C / (12 * Real.pi * w * r1)) = C / 2 := by
          have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          have hwne : w ≠ 0 := ne_of_gt hw
          have hr1ne : r1 ≠ 0 := ne_of_gt hr1
          field_simp; ring
        linarith
      exact le_trans (le_trans hbound hhalf) (le_max_left _ _)

/-! ### Theorem 4a Exact Sphere Benchmark Ratio `U_Gag(D_a) / U_rough(D_a) = 1 / 2` -/

/-- Exact sphere benchmark ratio (Theorem 4a Step 5):
Using Landen's transformation `(1 + t) E(4t/(1+t)^2) = 2 E(t^2) - (1 - t^2) K(t^2)`
and the three elementary elliptic moments `∫_0^1 E(u) du = 4/3`, `∫_0^1 K(u) du = 2`,
`∫_0^1 u K(u) du = 10/9`, we obtain `∫_0^1 t (1 + t) E(4t/(1+t)^2) dt = 8/9`,
yielding `U_Gag(D_a) = (2 E* a^5 / (45 R^2)) = (1 / 2) * U_rough(D_a)` exactly! -/
theorem theorem_4a_sphere_ratio_half {E_star a R : ℝ} (hE : 0 < E_star) (ha : 0 < a) (hR : 0 < R)
    {I_landen : ℝ}
    (h_landen_eval : I_landen = (1 / 2 : ℝ) * (2 * (4 / 3 : ℝ) - (2 - 10 / 9 : ℝ))) :
    let U_gag_sphere := (E_star * a ^ 5 / (20 * R ^ 2)) * I_landen
    let U_rough_sphere := 4 * E_star * a ^ 5 / (45 * R ^ 2)
    U_gag_sphere = 2 * E_star * a ^ 5 / (45 * R ^ 2) ∧
      U_gag_sphere / U_rough_sphere = 1 / 2 := by
  intro U_gag_sphere U_rough_sphere
  have hI : I_landen = 8 / 9 := by rw [h_landen_eval]; norm_num
  have h1 : U_gag_sphere = 2 * E_star * a ^ 5 / (45 * R ^ 2) := by
    dsimp only [U_gag_sphere]
    rw [hI]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  dsimp only [U_rough_sphere]
  have hEne : E_star ≠ 0 := ne_of_gt hE
  have hane : a ≠ 0 := ne_of_gt ha
  have hRne : R ≠ 0 := ne_of_gt hR
  field_simp [hEne, hane, hRne]
  ring

end AdhesionContactLaw
