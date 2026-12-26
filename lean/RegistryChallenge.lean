-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

/-!
# Challenge Statements — Six Exact 3D Laws Break the 50-Year Smooth-Shape Barrier in Elastic Adhesion

Stage-3 `A: 0, B: 0` challenge suite matching version 1 of the paper (`3d_elastic_adhesion_laws.tex`).
Every theorem below uses only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`)
and assumes **zero** own-paper intermediate steps (no conclusion-swallowing hypotheses and no untied
real/Fourier free variables). Additional conditional PDE/algebraic helper lemmas (e.g., for
Signorini/JKR PDE steps `1b`, `1c`, `2a`, `2b`, `2d`, `3a`, and conditional strict `4c`) live in
the library proof modules `AdhesionContactLaw/Proofs/*` rather than in this challenge suite.
-/

/-! ## Theorem 1 — Exact 3D Cohesive Pohozaev–Virial Law and Limiting Regimes (`thm:virial`) -/

/-- **Theorem 1(a) — Smooth finite-range cohesive Pohozaev–Virial law on $\mathbb{R}^2$.** -/
theorem thm_1a_cohesive_virial {E_star d ε : ℝ} (_hE : 0 < E_star) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (_hU_fin : U_elENN E_star u ≠ ⊤)
    (_hφ_diff : ∀ x : R2, DifferentiableAt ℝ φ (u x + h x - d))
    (_hh_diff : ∀ᵐ x : R2 ∂volume, DifferentiableAt ℝ h x)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun x : R2 => φ (u x + h x - d)) volume)
    (_h_int_ph : Integrable (fun x : R2 => p x * fderiv ℝ h x x) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam)
    (h_stat : IsLocalMin (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 1 ∨
      HasDerivAt (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 0 1) :
    U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by sorry

/-- **Theorem 1(a) — Horizontal balance & origin-shift invariance.** -/
theorem thm_1a_horizontal_balance {E_star d ε : ℝ} (_hE : 0 < E_star) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ} (v : R2)
    (_hU_fin : U_elENN E_star u ≠ ⊤)
    (_hφ_diff : ∀ x : R2, DifferentiableAt ℝ φ (u x + h x - d))
    (_hh_diff : ∀ᵐ x : R2 ∂volume, DifferentiableAt ℝ h x)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (y - t • v) - d)) volume)
    (h_int_phi : Integrable (fun x : R2 => φ (u x + h x - d)) volume)
    (h_int_pv : Integrable (fun x : R2 => p x * fderiv ℝ h x v) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y v))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖deriv φ (u y + h (y - t • v) - d) * (-(fderiv ℝ h (y - t • v) v))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (y - s • v) - d))
        (deriv φ (u y + h (y - t • v) - d) * (-(fderiv ℝ h (y - t • v) v))) t)
    (h_stat : IsLocalMin (fun t : ℝ => Pi_total E_star φ (translate (t • v) u) h d) 0 ∨
      HasDerivAt (fun t : ℝ => Pi_total E_star φ (translate (t • v) u) h d) 0 0) :
    ∫ x : R2, p x * fderiv ℝ h x v = 0 ∧
      (U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d →
        Integrable (fun x : R2 => p x * fderiv ℝ h x x) volume →
        U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x (x - v) = 2 * U_adh φ u h d) := by sorry

/-- **Theorem 1(b) — Exact $\lambda$-homogeneity of variational Signorini energy over $L^4(\mathbb{R}^2)$.** -/
theorem thm_1b_signorini_scaling (E_star d : ℝ) (h : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    E_signoriniENN E_star d h lam = ENNReal.ofReal lam * E_signoriniENN E_star d h 1 ∧
    E_signorini E_star d h lam = lam * E_signorini E_star d h 1 := by sorry

/-- **Theorem 1(c) — Exact $\lambda$-homogeneity of variational JKR energy over $L^4(\mathbb{R}^2)$.** -/
theorem thm_1c_jkr_scaling (E_star d : ℝ) (Ω : Set R2) (h : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    E_jkr E_star d Ω h lam = lam * E_jkr E_star d Ω h 1 := by sorry

/-- **Theorem 1(d) — Concrete periodic-cell virial law on $\mathbb{T}_L^2 = [0, L]^2$.**
Derives exact linear-$L$ elastic scaling (`U_el_torus`) and quadratic-$L^2$ adhesive scaling
(`U_adh_torus`) directly on `torusCell L = [0, L]^2` (zero abstract scaling hypothesis!), then
proves concavity of `s ↦ PiStar s⁻¹ * s^2`, existence of finite right/left derivatives everywhere,
countable non-differentiability, and one-sided/exact virial brackets. -/
theorem thm_1d_periodic_virial (E_star : ℝ) (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d : ℝ)
    (Adm : Set (R2 → ℝ)) (hAdm : Adm.Nonempty)
    (PiStar : ℝ → ℝ)
    (h_glb : ∀ L : ℝ, 0 < L →
      IsGLB (Pi_torus E_star φ h_tilde d L '' (dilate L⁻¹ '' Adm)) (PiStar L)) :
    (∀ (L : ℝ), 0 < L → ∀ u_tilde : R2 → ℝ,
      U_el_torus E_star L (dilate L⁻¹ u_tilde) = L * U_el_torus E_star 1 u_tilde ∧
      U_adh_torus φ h_tilde d L (dilate L⁻¹ u_tilde) = L ^ 2 * U_adh_torus φ h_tilde d 1 u_tilde) ∧
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun s : ℝ => PiStar s⁻¹ * s ^ 2) ∧
    (∀ L : ℝ, 0 < L →
      (∃ Dp : ℝ, HasDerivWithinAt PiStar Dp (Set.Ici L) L) ∧
      (∃ Dm : ℝ, HasDerivWithinAt PiStar Dm (Set.Iic L) L)) ∧
    Set.Countable {L ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ PiStar L} ∧
    (∀ (L : ℝ) (_ : 0 < L) (u_tilde : R2 → ℝ),
      u_tilde ∈ Adm →
      PiStar L = Pi_torus E_star φ h_tilde d L (dilate L⁻¹ u_tilde) →
      let uL := dilate L⁻¹ u_tilde
      let U_el_L := U_el_torus E_star L uL
      let U_adh_L := U_adh_torus φ h_tilde d L uL
      (∀ (Dp : ℝ), HasDerivWithinAt PiStar Dp (Set.Ici L) L →
        L * Dp ≤ U_el_L - 2 * U_adh_L) ∧
      (∀ (Dm : ℝ), HasDerivWithinAt PiStar Dm (Set.Iic L) L →
        U_el_L - 2 * U_adh_L ≤ L * Dm) ∧
      (∀ (D : ℝ), HasDerivAt PiStar D L →
        U_el_L - 2 * U_adh_L = L * D)) := by sorry

/-! ## Theorem 2(c) — Unconditional Annular Capacity Monotonicity via $T_\lambda(r) = \sqrt{r^2 + \lambda}$ (`thm:pythagoras`) -/

/-- **Theorem 2(c) — Unconditional annular capacity monotonicity under $T_\lambda(r) = \sqrt{r^2 + \lambda}$.** -/
theorem thm_2c_annulus_capacity_monotonicity {E_star : ℝ} (hE : 0 < E_star) :
    (∀ b a : ℝ, 0 < b → b < a → 0 < K_ringInvENN b a ∧ K_ringInvENN b a < ⊤) ∧
    (∀ c b a : ℝ, 0 < c → 0 < b → b < a → K_ring E_star (c * b) (c * a) = c * K_ring E_star b a) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      K_tilde_ring E_star ρ = K_ring E_star ρ 1 * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ))) ∧
    StrictMonoOn (K_tilde_ring E_star) (Set.Ioo 0 1) ∧
    (∀ ρ D : ℝ, 0 < ρ → ρ < 1 → HasDerivAt (K_tilde_ring E_star) D ρ → 0 < D) ∧
    (∀ r_min r_max : ℝ, 0 < r_min → r_min < r_max →
      let m := r_min ^ 2 / r_max ^ 2
      HasDerivAt (fun lam : ℝ => G_axi (Real.sqrt (r_min ^ 2 + lam)) (Real.sqrt (r_max ^ 2 + lam)))
        ((ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2)) 0 ∧
      (ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2) < 0) := by sorry

/-! ## Theorem 3(b) & Corollary 1 — Ellipsoidal Sonine–Weber–Schafheitlin Complete-Elliptic Ceiling and Cone (`thm:jkr_ellipsoid`, `cor:cone`) -/

/-- **Theorem 3(b) — Complete unconditional proof of Steps 0, 3, 4, 5, and 6 (ZERO external inputs!):**
Proves (1) Step 0 Johnson–Greenwood Jensen bound; (2) Step 3 exact Sonine 2D Fourier transforms of
Galin's modes `galinMuPlus`, `galinMuMinus`; (3) Step 4 exact Weber–Schafheitlin integral
`∫_0^∞ j_2(ρ)^2 dρ = π / 10` and exact 2D Fourier elastic energy of `galinPressure`;
(4) Step 5 exact complementary-energy maximization yielding `(8π E* a^5 / 45) * ellipQuadForm`;
(5) exact elliptic matrix reductions `M_int j m = Mj_closed m` with `M(0) = diag(2π, π)`;
(6) `a`- and `E*`-independence, strict pointwise anisotropy reduction, and uniform strict global
ceiling `< (3/2) π w √(r1 r2)` over all `g ∈ (0, 1]`. -/
theorem thm_3b_ellipsoid_ceiling {w r1 r2 : ℝ} (hw : 0 < w) (hr2 : 0 < r2) (hr12 : r2 < r1) :
    (∀ g s : ℝ, 0 < g → g ≤ 1 → 0 ≤ s → s ≤ 1 →
      ((1 - s) + s * Real.sqrt g) ^ 4 ≤ 1 - (1 - g ^ 2) * s ∧
      ((1 - s) + s * Real.sqrt g) ^ 2 / Real.sqrt (1 - (1 - g ^ 2) * s) ≤ 1 ∧
      (g < 1 → 0 < s → s < 1 →
        ((1 - s) + s * Real.sqrt g) ^ 4 < 1 - (1 - g ^ 2) * s ∧
        ((1 - s) + s * Real.sqrt g) ^ 2 / Real.sqrt (1 - (1 - g ^ 2) * s) < 1)) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ θ : ℝ,
      fourierTransform2D galinMuPlus (WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]) =
        ((-(2 * Real.pi / 3) * sphericalBesselJ2 ρ : ℝ) : ℂ) ∧
      fourierTransform2D galinMuMinus (WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]) =
        ((-(2 * Real.pi * Real.cos (2 * θ)) * sphericalBesselJ2 ρ : ℝ) : ℂ)) ∧
    (∫ ρ in Set.Ioi (0 : ℝ), sphericalBesselJ2 ρ ^ 2 = Real.pi / 10) ∧
    (∀ (E_star a g c1 c2 : ℝ), 0 < E_star → 0 < a → 0 < g → g ≤ 1 →
      let b := g * a
      let m := 1 - g ^ 2
      (1 / E_star) * ∫ k : R2, (1 / (2 * Real.pi) ^ 2) *
          (‖fourierTransform2D (galinPressure a b c1 c2) k‖ ^ 2 / ‖k‖) =
        (Real.pi / (10 * E_star * a)) *
          (M0_closed m * c1 ^ 2 + 2 * M1_closed m * c1 * c2 + M2_closed m * c2 ^ 2)) ∧
    (∀ (E_star a g : ℝ), 0 < E_star → 0 < a → 0 < g → g ≤ 1 →
      let m := 1 - g ^ 2
      let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
      let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
      let F : ℝ × ℝ → ℝ := fun c =>
        -(4 * Real.pi * a ^ 2 / 15) * (c.1 * k1 + c.2 * k2) -
        (Real.pi / (10 * E_star * a)) *
          (M0_closed m * c.1 ^ 2 + 2 * M1_closed m * c.1 * c.2 + M2_closed m * c.2 ^ 2)
      let U_star := (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2
      (∀ c : ℝ × ℝ, F c ≤ U_star) ∧ (∃ c : ℝ × ℝ, F c = U_star)) ∧
    (∀ m : ℝ, 0 ≤ m → m < 1 →
      M_int 0 m = M0_closed m ∧ M_int 1 m = M1_closed m ∧ M_int 2 m = M2_closed m) ∧
    (M_int 0 0 = 2 * Real.pi ∧ M_int 1 0 = 0 ∧ M_int 2 0 = Real.pi) ∧
    (∀ (E_star a g : ℝ), 0 < E_star → 0 < a → 0 < g → g ≤ 1 →
      let m := 1 - g ^ 2
      let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
      let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
      B_alpha w 2 (Real.pi * E_star * a / ellipticK m) (Real.pi * g * a ^ 2)
        ((a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹))
        ((8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2) =
        B2_ellipsoid w r1 r2 g) ∧
    (∀ g ∈ Set.Ioc (0 : ℝ) 1,
      B2_ellipsoid w r1 r2 g < (3 / 2) * Real.pi * w * Real.sqrt (r1 * r2)) ∧
    (∃ M : ℝ, M < (3 / 2) * Real.pi * w * Real.sqrt (r1 * r2) ∧
      ∀ g ∈ Set.Ioc (0 : ℝ) 1, B2_ellipsoid w r1 r2 g ≤ M) := by sorry

/-- **Corollary 1 — Exact conical JKR pull-off ($\alpha = 1$).** -/
theorem cor_1_conical_jkr {E_star w t : ℝ} (hE : 0 < E_star) (hw : 0 < w) (ht : 0 < t) :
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
        ((Real.pi ^ 2 / 48) * E_star * a ^ 3 * t ^ 2) = 4 * w * a / t) := by sorry

/-! ## Theorem 4 & Corollary 2 — Intrinsic Gagliardo Floor, Exact Landen Sphere Ratio, $H \le 1/2$ Destruction, Stiffness Subadditivity, and Spectral Moments (`thm:rough`, `cor:moments`) -/

/-- **Theorem 4(a) — Intrinsic Gagliardo–Slobodeckij roughness energy floor, full-contact equality,
exact Landen transformation, exact elliptic moments, and exact sphere ratio `1/2`.** -/
theorem thm_4a_gagliardo_floor {E_star : ℝ} (hE : 0 < E_star) (w : ℝ) {Ω : Set R2} {h : R2 → ℝ}
    (_hΩ_meas : MeasurableSet Ω) (hh_m : Measurable h) :
    U_gagENN E_star Ω h ≤ U_roughENN E_star Ω h ∧
    U_roughENN E_star Set.univ h = U_gagENN E_star Set.univ h ∧
    (0 < (volume Ω).toReal → U_roughENN E_star Ω h ≠ ⊤ →
      w - (U_roughENN E_star Ω h).toReal / (volume Ω).toReal ≤
        w - U_gag E_star Ω h / (volume Ω).toReal) ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 →
      (1 + t) * ellipticE (4 * t / (1 + t) ^ 2) =
        2 * ellipticE (t ^ 2) - (1 - t ^ 2) * ellipticK (t ^ 2)) ∧
    ((∫ u in (0 : ℝ)..1, ellipticK u) = 2 ∧
     (∫ u in (0 : ℝ)..1, ellipticE u) = 4 / 3 ∧
     (∫ u in (0 : ℝ)..1, u * ellipticK u) = 10 / 9) ∧
    (∀ a R : ℝ, 0 < a → 0 < R →
      let U_gag_sphere := (E_star * a ^ 5 / (20 * R ^ 2)) *
        ∫ t in (0 : ℝ)..1, t * (1 + t) * ellipticE (4 * t / (1 + t) ^ 2)
      let U_rough_sphere := 4 * E_star * a ^ 5 / (45 * R ^ 2)
      U_gag_sphere = 2 * E_star * a ^ 5 / (45 * R ^ 2) ∧
        U_gag_sphere / U_rough_sphere = 1 / 2) := by sorry

/-- **Theorem 4(b)(i)–(ii) — Deterministic fixed-patch $H \le 1/2$ adhesion destruction.** -/
theorem thm_4b_deterministic_destruction {E_star w c0 H δ : ℝ}
    (hE : 0 < E_star) (hw : 0 ≤ w) (hc0 : 0 ≤ c0) (hH : H ≤ 1 / 2) (hδ : 0 < δ)
    {Ω : Set R2} {h : R2 → ℝ} (K_max : ℕ)
    (hΩ_meas : MeasurableSet Ω) (hh_m : Measurable h)
    (h_shell : ∀ x ∈ densityCore Ω δ, ∀ k ∈ Finset.range (K_max + 1),
      ENNReal.ofReal (c0 * dyadicRadius δ k ^ (2 * H)) * volume (dyadicAnnulus x δ k ∩ Ω) ≤
        ∫⁻ y in dyadicAnnulus x δ k ∩ Ω, ENNReal.ofReal ((h x - h y) ^ 2)) :
    (U_roughENN E_star Ω h ≤ ENNReal.ofReal w * volume Ω →
      gagliardoEnergyENN Ω h ≤ ENNReal.ofReal (16 * Real.pi * w / E_star) * volume Ω) ∧
    Tendsto (fun δ' : ℝ => volume (densityCore Ω δ')) (𝓝[>] (0 : ℝ)) (𝓝 (volume Ω)) ∧
    (0 < volume Ω → ∃ δ' : ℝ, 0 < δ' ∧ 0 < volume (densityCore Ω δ')) ∧
    (Bornology.IsBounded Ω → gagliardoEnergyENN Ω h < ⊤ → MemLp h 2 (volume.restrict Ω)) ∧
    ENNReal.ofReal ((E_star * c0 / 64) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) *
        volume (densityCore Ω δ) ≤ U_roughENN E_star Ω h ∧
    (H = 1 / 2 →
      ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1) = (K_max + 1 : ℝ)) ∧
    (H < 1 / 2 →
      ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1) =
        δ ^ (2 * H - 1) *
          ((2 : ℝ) ^ ((1 - 2 * H) * (K_max + 1 : ℝ)) - 1) / ((2 : ℝ) ^ (1 - 2 * H) - 1)) ∧
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), dyadicRadius δ k ^ (2 * H - 1))
      atTop atTop ∧
    (0 < c0 → 0 < volume (densityCore Ω δ) →
      (∀ x ∈ densityCore Ω δ, ∀ k : ℕ,
        ENNReal.ofReal (c0 * dyadicRadius δ k ^ (2 * H)) * volume (dyadicAnnulus x δ k ∩ Ω) ≤
          ∫⁻ y in dyadicAnnulus x δ k ∩ Ω, ENNReal.ofReal ((h x - h y) ^ 2)) →
      U_roughENN E_star Ω h = ⊤) := by sorry

/-- **Theorem 4(b)(iii) — Stationary non-Gaussian random-surface expectation bound via Tonelli.** -/
theorem thm_4b_stationary_expectation {Ωp : Type*} [MeasurableSpace Ωp] (ℙ : Measure Ωp) [SigmaFinite ℙ]
    {E_star c0 H δ : ℝ} (hE : 0 < E_star) (hc0 : 0 ≤ c0) (hH : 0 < H) (hδ : 0 < δ)
    {Ω : Set R2} (K_max : ℕ)
    (hΩ_meas : MeasurableSet Ω)
    {h : Ωp → R2 → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hS2 : ∀ x y : R2, dyadicRadius δ (K_max + 1) ≤ ‖x - y‖ → ‖x - y‖ ≤ δ →
      ENNReal.ofReal (c0 * ‖x - y‖ ^ (2 * H)) ≤ ∫⁻ ω : Ωp, ENNReal.ofReal ((h ω x - h ω y) ^ 2) ∂ℙ) :
    ENNReal.ofReal ((E_star * (c0 * (2 : ℝ) ^ (-(2 * H))) / 64) *
        ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) *
        volume (densityCore Ω δ) ≤
      ∫⁻ ω : Ωp, U_roughENN E_star Ω (h ω) ∂ℙ := by sorry

/-- **Theorem 4(c) — Unconditional Beurling–Deny lattice contraction, $N$-island capacity
subadditivity, linear dilation scaling, and strict $L^4(\mathbb{R}^2)$ energy positivity (ZERO assumed inputs!).** -/
theorem thm_4c_stiffness_subadditivity {E_star : ℝ} (hE : 0 < E_star) :
    (∀ v₀ v₁ : R2 → ℝ, Measurable v₀ → Measurable v₁ →
      U_elENN E_star (fun x => max (v₀ x) (v₁ x)) + U_elENN E_star (fun x => min (v₀ x) (v₁ x)) ≤
        U_elENN E_star v₀ + U_elENN E_star v₁) ∧
    (∀ A B : Set R2, K_varENN E_star (A ∪ B) ≤ K_varENN E_star A + K_varENN E_star B) ∧
    (∀ (N : ℕ) (E : Fin N → Set R2),
      K_varENN E_star (⋃ i : Fin N, E i) ≤ ∑ i : Fin N, K_varENN E_star (E i)) ∧
    (∀ (Ω : Set R2) (c : ℝ), 0 < c →
      K_varENN E_star ((fun x : R2 => c • x) '' Ω) = ENNReal.ofReal c * K_varENN E_star Ω) ∧
    (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → volume {x : R2 | v x ≠ 0} ≠ 0 →
      0 < U_elENN E_star v) := by sorry

/-- **Corollary 2 — Exact spectral-moment sandwich for full-contact roughness energy.** -/
theorem cor_2_spectral_moment_sandwich {E_star : ℝ} (hE : 0 < E_star)
    {μ : Measure ℝ}
    (h_supp : ∀ᵐ q ∂μ, 0 ≤ q)
    (hm0 : Integrable (fun q : ℝ => q ^ 0) μ)
    (hm1 : Integrable (fun q : ℝ => q ^ 1) μ)
    (hm2 : Integrable (fun q : ℝ => q ^ 2) μ)
    (hm4 : Integrable (fun q : ℝ => q ^ 4) μ)
    (hm1_pos : 0 < spectralMoment μ 1)
    (hm4_pos : 0 < spectralMoment μ 4) :
    let h_rms := Real.sqrt (spectralMoment μ 0)
    let h'_rms := Real.sqrt (spectralMoment μ 2)
    let κ_Δ := Real.sqrt (spectralMoment μ 4)
    let h''_jjp := κ_Δ / 2
    (E_star / 4) * (h'_rms ^ 3 / κ_Δ) = (E_star / 8) * (h'_rms ^ 3 / h''_jjp) ∧
    (E_star / 4) * (h'_rms ^ 3 / κ_Δ) ≤ (E_star / 4) * spectralMoment μ 1 ∧
    (E_star / 4) * spectralMoment μ 1 ≤ (E_star / 4) * h_rms * h'_rms := by sorry

/-! ## Theorem 5 — Finite-Range Cohesive Strength–Fracture Envelope and Rigid/DMT Limit (`thm:tabor`) -/

/-- **Theorem 5(a) — Unconditional pointwise strength ceiling, thermodynamic energy ceiling from
$\Pi_\Omega \le 0$, linked real-space $\dot{H}^{1/2}$ Cauchy–Schwarz bound, and Gao–Yao flaw-tolerance scale.** -/
theorem thm_5a_cohesive_envelope {Ω : Set R2} {p u v h : R2 → ℝ} {φ : ℝ → ℝ} {E_star w σ0 d : ℝ}
    (hE : 0 < E_star) (hw : 0 < w) (hσ : 0 < σ0)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hp_int : IntegrableOn p Ω volume) (hp_le : ∀ x ∈ Ω, -p x ≤ σ0)
    (hu_m : Measurable u) (hv_m : Measurable v)
    (hu_int : Integrable (fun q : R2 × R2 => (u q.1 - u q.2) ^ 2 / ‖q.1 - q.2‖ ^ 3) (volume.prod volume))
    (hv_int : Integrable (fun q : R2 × R2 => (v q.1 - v q.2) ^ 2 / ‖q.1 - q.2‖ ^ 3) (volume.prod volume)) :
    let A := (volume Ω).toReal
    let F_pull := -(∫ x in Ω, p x)
    let K := 2 * U_el E_star v
    F_pull ≤ σ0 * A ∧
    (IntegrableOn (fun x => φ (u x + h x - d)) Ω volume →
      (∀ g : ℝ, -w ≤ φ g) →
      U_el E_star u + ∫ x in Ω, φ (u x + h x - d) ≤ 0 →
      U_el E_star u ≤ w * A ∧ |B_el E_star u v| ≤ Real.sqrt (2 * w * K * A)) ∧
    |B_el E_star u v| ≤ Real.sqrt (2 * K * U_el E_star u) ∧
    (∀ a : ℝ, 0 < a →
      (σ0 * (Real.pi * a ^ 2) = Real.sqrt (2 * w * (2 * E_star * a) * (Real.pi * a ^ 2)) ↔
        a = 4 * E_star * w / (Real.pi * σ0 ^ 2))) ∧
    (∀ a : ℝ, 0 < a →
      (σ0 * (Real.pi * a ^ 2) = F_Kendall E_star w a ↔
        a = 8 * E_star * w / (Real.pi * σ0 ^ 2))) := by sorry

/-- **Theorem 5(b)(i) — Exact rigid/DMT pull-off law for 3D ellipsoids.** -/
theorem thm_5b_rigid_dmt_ellipsoid {r1 r2 d w : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    {φ : ℝ → ℝ}
    (hφ_diff : ∀ s : ℝ, 0 ≤ s → HasDerivAt φ (deriv φ (s - d)) (s - d))
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hφ_int : IntegrableOn (fun s : ℝ => deriv φ (s - d)) (Set.Ioi (0 : ℝ)) volume)
    (hφ_int_prod : Integrable (fun p : ℝ × ℝ => deriv φ (p.1 ^ 2 / (2 * r1) + p.2 ^ 2 / (2 * r2) - d))
      (volume.prod volume))
    (hφ_lower : ∀ g : ℝ, -w ≤ φ g) :
    ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) =
      2 * Real.pi * Real.sqrt (r1 * r2) * (-φ (-d)) ∧
    2 * Real.pi * Real.sqrt (r1 * r2) * (-φ (-d)) ≤ 2 * Real.pi * w * Real.sqrt (r1 * r2) ∧
    (∀ g_min : ℝ, φ g_min = -w → -d = g_min →
      ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) = 2 * Real.pi * w * Real.sqrt (r1 * r2)) := by sorry

/-- **Theorem 5(b)(ii) — Exact all-$\mu_T$ cohesive virial balance for all positively $\alpha$-homogeneous
indenters (including $\alpha \in (0, 1]$ where $h$ is non-$C^1$ at $0$).** -/
theorem thm_5b_all_tabor_virial {E_star d α ε : ℝ} (_hE : 0 < E_star) (hε : 0 < ε) (hε1 : ε < 1)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (_hU_fin : U_elENN E_star u ≠ ⊤)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_hom : ∀ (lam : ℝ), 0 < lam → ∀ y : R2, h (lam⁻¹ • y) = lam ^ (-α) * h y)
    (hφ_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      DifferentiableAt ℝ φ (u y + lam ^ (-α) * h y - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun x : R2 => φ (u x + h x - d)) volume)
    (_h_int_ph : Integrable (fun x : R2 => p x * h x) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(α * h y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + lam ^ (-α) * h y - d) * ((-α * lam ^ (-α - 1)) * h y)‖ ≤ bound y)
    (h_stat : IsLocalMin (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 1 ∨
      HasDerivAt (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 0 1) :
    U_el E_star u - α * ∫ x : R2, p x * h x = 2 * U_adh φ u h d := by sorry

/-! ## Theorem 6 — 21-Constant Anisotropic Half-Spaces and Finite-Thickness Rigidly Backed Layers (`thm:aniso_layer`) -/

/-- **Theorem 6(a) — 21-constant anisotropic half-space homogeneity, virial law, and $E^*_{\min}$ floor.** -/
theorem thm_6a_anisotropic_halfspace {γ : R2 → ℝ} {γ_max d ε : ℝ} (hε : 0 < ε)
    (hγ_hom : ∀ (lam : ℝ), 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    (hγ_pos : ∀ q : R2, 0 < γ q) (hγ_le : ∀ q : R2, γ q ≤ γ_max)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (_hφ_diff : ∀ x : R2, DifferentiableAt ℝ φ (u x + h x - d))
    (_hh_diff : ∀ᵐ x : R2 ∂volume, DifferentiableAt ℝ h x)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun x : R2 => φ (u x + h x - d)) volume)
    (_h_int_ph : Integrable (fun x : R2 => p x * fderiv ℝ h x x) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam)
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_aniso γ (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1)
    (hint_iso : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖fourierTransform2D u q‖ ^ 2))
    (hint_aniso : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖fourierTransform2D u q‖ ^ 2)) :
    (∀ lam : ℝ, 0 < lam →
      U_el_aniso γ (fourierTransform2D (dilate lam u)) = lam⁻¹ * U_el_aniso γ (fourierTransform2D u)) ∧
    (U_el_aniso γ (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d) ∧
    (U_el_fourier (2 / γ_max) (fourierTransform2D u) ≤ U_el_aniso γ (fourierTransform2D u)) := by sorry

/-- **Theorem 6(b) — Signed finite-thickness isotropic layer virial law (ZERO `hΦ_anti` and ZERO `h_deriv_H` hypotheses!):**
Derives `AntitoneOn`, uniform relative derivative bounds `|ξ Φ'(ξ)| ≤ C Φ(ξ)`, thickness
differentiability `HasDerivAt (U_el_layer ...) dU_dH H` via Dominated Convergence, `dU_dH ≤ 0`,
and the signed finite-thickness virial law directly for both `Phi_fric` and `Phi_bond κ` (`κ ≥ 1`,
including the incompressible elastomer limit `κ = 1`). -/
theorem thm_6b_finite_thickness_layer {E_star κ H d ε : ℝ}
    (hE : 0 < E_star) (hκ : 1 ≤ κ) (hH : 0 < H) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖fourierTransform2D u q‖ ^ 2) volume)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun x : R2 => φ (u x + h x - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam) :
    (Integrable (fun q : R2 =>
        (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_fric (‖q‖ * (H / 2)) * ‖fourierTransform2D u q‖ ^ 2) volume →
      IsLocalMin (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 →
      let dU_dH := (E_star / 4) * ∫ q : R2,
        (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Phi_fric (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
      HasDerivAt (fun H' : ℝ => U_el_layer E_star Phi_fric H' (fourierTransform2D u)) dU_dH H ∧
      dU_dH ≤ 0 ∧
      U_el_layer E_star Phi_fric H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x =
        2 * U_adh φ u h d + H * dU_dH ∧
      U_el_layer E_star Phi_fric H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
        2 * U_adh φ u h d) ∧
    (Integrable (fun q : R2 =>
        (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_bond κ (‖q‖ * (H / 2)) * ‖fourierTransform2D u q‖ ^ 2) volume →
      IsLocalMin (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 →
      let dU_dH := (E_star / 4) * ∫ q : R2,
        (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (Phi_bond κ) (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
      HasDerivAt (fun H' : ℝ => U_el_layer E_star (Phi_bond κ) H' (fourierTransform2D u)) dU_dH H ∧
      dU_dH ≤ 0 ∧
      U_el_layer E_star (Phi_bond κ) H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x =
        2 * U_adh φ u h d + H * dU_dH ∧
      U_el_layer E_star (Phi_bond κ) H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
        2 * U_adh φ u h d) ∧
    (∀ (Φ : ℝ → ℝ) (lam : ℝ), 0 < lam →
      U_el_layer E_star Φ H (fourierTransform2D (dilate lam u)) =
        lam⁻¹ * U_el_layer E_star Φ (lam * H) (fourierTransform2D u)) ∧
    (∀ ξ : ℝ, 0 < ξ →
      1 < Phi_fric ξ ∧
      HasDerivAt Phi_fric (-(2 * ξ * Real.cosh ξ) / Real.sinh ξ ^ 3) ξ ∧
      deriv Phi_fric ξ < 0 ∧
      |ξ * deriv Phi_fric ξ| ≤ 2 * Phi_fric ξ) ∧
    (∀ κ' ξ : ℝ, 1 ≤ κ' → 0 < ξ →
      1 < Phi_bond κ' ξ ∧
      HasDerivAt (Phi_bond κ')
        (-((κ' * Real.cosh (2 * ξ) + 1) * (κ' ^ 2 - 1 + 4 * ξ ^ 2)) /
          (κ' * Real.sinh (2 * ξ) - 2 * ξ) ^ 2) ξ ∧
      deriv (Phi_bond κ') ξ < 0 ∧
      |ξ * deriv (Phi_bond κ') ξ| ≤ (κ' + 3) * Phi_bond κ' ξ) ∧
    (∀ ξ : ℝ, 0 < ξ →
      Phi_bond 1 ξ = (Real.cosh ξ ^ 2 + ξ ^ 2) / (Real.sinh ξ * Real.cosh ξ - ξ) ∧
      deriv (Phi_bond 1) ξ = -(2 * ξ ^ 2 * Real.cosh ξ ^ 2) / (Real.sinh ξ * Real.cosh ξ - ξ) ^ 2) := by sorry

end AdhesionContactLaw.Paper
