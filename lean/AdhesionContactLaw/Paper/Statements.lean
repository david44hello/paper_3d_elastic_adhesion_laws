module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.LayerMultipliers
public import AdhesionContactLaw.Proofs.EllipticIntegrals
public import AdhesionContactLaw.Proofs.SonineWeber
public import AdhesionContactLaw.Proofs.SphereGagliardo
public import AdhesionContactLaw.Proofs.AnnulusCapacity
public import AdhesionContactLaw.Proofs.Theorem1
public import AdhesionContactLaw.Proofs.Theorem2
public import AdhesionContactLaw.Proofs.Theorem3Algebra
public import AdhesionContactLaw.Proofs.Theorem3
public import AdhesionContactLaw.Proofs.Theorem4
public import AdhesionContactLaw.Proofs.Theorem5
public import AdhesionContactLaw.Proofs.Theorem6

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

/-!
# Paper Statements — Six Exact 3D Laws Break the 50-Year Smooth-Shape Barrier in Elastic Adhesion

Exact proofs for all 18 Stage-3 `A: 0, B: 0` theorems declared in `RegistryChallenge.lean`.
-/

/-! ## Theorem 1 — Exact 3D Cohesive Pohozaev–Virial Law and Limiting Regimes (`thm:virial`) -/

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
    U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by
  rcases h_stat with hloc | hder
  · exact theorem_1a_cohesive_virial_localMin hε hp h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc
  · exact theorem_1a_cohesive_virial hp
      (hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff) hder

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
        U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x (x - v) = 2 * U_adh φ u h d) := by
  have hbal : ∫ x : R2, p x * fderiv ℝ h x v = 0 := by
    rcases h_stat with hloc | hder
    · exact theorem_1a_horizontal_balance_localMin hε v hp h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc
    · exact theorem_1a_horizontal_balance v hp
        (hasDerivAt_Phi_translate_integral v hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff) hder
  exact ⟨hbal, fun hvir h1 => theorem_1a_origin_invariance v hvir hbal h1 h_int_pv⟩

theorem thm_1b_signorini_scaling (E_star d : ℝ) (h : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    E_signoriniENN E_star d h lam = ENNReal.ofReal lam * E_signoriniENN E_star d h 1 ∧
    E_signorini E_star d h lam = lam * E_signorini E_star d h 1 := by
  refine ⟨?_, E_signorini_scaling E_star d h hlam⟩
  unfold E_signoriniENN
  simpa using signorini_energy_scaling E_star d h hlam

theorem thm_1c_jkr_scaling (E_star d : ℝ) (Ω : Set R2) (h : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    E_jkr E_star d Ω h lam = lam * E_jkr E_star d Ω h 1 :=
  E_jkr_scaling E_star d Ω h hlam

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
        U_el_L - 2 * U_adh_L = L * D)) :=
  theorem_1d_periodic_torus_complete E_star φ h_tilde d Adm hAdm PiStar h_glb

/-! ## Theorem 2(c) — Unconditional Annular Capacity Monotonicity (`thm:pythagoras`) -/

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
      (ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2) < 0) :=
  ⟨fun b a hb hba => ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity [lt_trans hb hba]))
      (K_ringInvENN_lower_bound hb hba), K_ringInvENN_lt_top hb hba⟩,
   fun _ _ _ hc hb hba => K_ring_scale E_star hc hb hba,
   fun _ hρ0 hρ1 => K_tilde_ring_eq_kappa E_star hρ0 hρ1,
   theorem_2c_K_tilde_strictMono hE,
   fun _ _ hρ0 hρ1 hD => theorem_2c_K_tilde_deriv_pos hE hρ0 hρ1 hD,
   fun _ _ h1 h2 => theorem_2c_ring_kernel_deriv h1 h2⟩

/-! ## Theorem 3(b) & Corollary 1 — Ellipsoidal Sonine–Weber–Schafheitlin Ceiling, Jensen Bound, and Cone (`thm:jkr_ellipsoid`, `cor:cone`) -/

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
      ∀ g ∈ Set.Ioc (0 : ℝ) 1, B2_ellipsoid w r1 r2 g ≤ M) :=
  ⟨fun _ _ hg0 hg1 hs0 hs1 => theorem_3b_johnson_greenwood_jensen hg0 hg1 hs0 hs1,
   fun _ hρ θ => ⟨fourierTransform2D_galinMuPlus hρ θ, fourierTransform2D_galinMuMinus hρ θ⟩,
   integral_sphericalBesselJ2_sq,
   fun _ _ _ c1 c2 hE ha hg0 hg1 => theorem_3b_galin_fourier_energy hE ha hg0 hg1 c1 c2,
   fun _ _ g hE ha hg0 hg1 => by
     have hm0 : 0 ≤ 1 - g ^ 2 := by nlinarith
     have hm1 : 1 - g ^ 2 < 1 := by nlinarith
     have hM0 : 0 < M0_closed (1 - g ^ 2) := by
       unfold M0_closed; linarith [ellipticK_pos hm0 hm1]
     exact theorem_3b_complementary_energy_max hE ha hM0 (M_det_pos hm0 hm1),
   fun _ hm0 hm1 => theorem_3b_M_closed_form hm0 hm1,
   M_int_at_zero,
   fun _ _ _ hE ha _ _ => theorem_3b_a_and_E_independent hE ha,
   fun _ hg => theorem_3b_strict_anisotropy_pointwise hw hr2 hr12 hg.1 hg.2,
   theorem_3b_strict_anisotropy_sup hw hr2 hr12⟩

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
        ((Real.pi ^ 2 / 48) * E_star * a ^ 3 * t ^ 2) = 4 * w * a / t) :=
  cor1_conical_jkr hE hw ht

/-! ## Theorem 4 & Corollary 2 — Intrinsic Gagliardo Floor, Landen Sphere Ratio, $H \le 1/2$ Destruction, Stiffness Subadditivity, and Spectral Moments (`thm:rough`, `cor:moments`) -/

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
        U_gag_sphere / U_rough_sphere = 1 / 2) :=
  ⟨(theorem_4a_gagliardo_floor E_star Ω h).1,
   (theorem_4a_gagliardo_floor E_star Ω h).2 hh_m,
   fun hpos hfin => theorem_4a_weff_ceiling hpos hfin,
   fun _ ht0 ht1 => landen_ellipticE ht0 ht1,
   ⟨integral_ellipticK_Icc, integral_ellipticE_Icc, integral_mul_ellipticK_Icc⟩,
   fun _ _ ha hR => theorem_4a_sphere_ratio_half_uncond hE ha hR⟩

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
      U_roughENN E_star Ω h = ⊤) :=
  ⟨fun hadh => theorem_4b_necessary_H12 hE hw hadh,
   tendsto_volume_densityCore hΩ_meas,
   fun hpos => exists_pos_volume_densityCore hΩ_meas hpos,
   fun hbdd hfin => memLp_two_of_gagliardoEnergyENN_lt_top hΩ_meas hbdd hh_m hfin,
   theorem_4b_dyadic_lower_bound hE hc0 hδ K_max hΩ_meas h_shell,
   fun hEq => (theorem_4b_dyadic_sum_closed_form hδ K_max).1 hEq,
   fun hLt => (theorem_4b_dyadic_sum_closed_form hδ K_max).2 hLt,
   theorem_4b_dyadic_sum_diverges hδ hH,
   fun hc0' hpos hall => theorem_4b_U_rough_eq_top hE hc0' hH hδ hΩ_meas hpos hall⟩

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
      ∫⁻ ω : Ωp, U_roughENN E_star Ω (h ω) ∂ℙ :=
  theorem_4b_stationary_tonelli ℙ hE hc0 hH hδ K_max hΩ_meas hh_meas hS2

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
      0 < U_elENN E_star v) :=
  ⟨fun v₀ v₁ hv₀ hv₁ => U_elENN_beurling_deny E_star v₀ v₁ hv₀ hv₁,
   fun A B => K_varENN_subadditive E_star A B,
   fun N E => K_varENN_N_subadditive E_star N E,
   fun Ω _ hc => K_varENN_scale E_star Ω hc,
   fun _ hvm hvlp hnz => U_elENN_pos_of_memLp_ne_zero hE hvm hvlp hnz⟩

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
    (E_star / 4) * spectralMoment μ 1 ≤ (E_star / 4) * h_rms * h'_rms :=
  cor2_spectral_moment_sandwich hE h_supp hm0 hm1 hm2 hm4 hm1_pos hm4_pos

/-! ## Theorem 5 — Finite-Range Cohesive Strength–Fracture Envelope and Rigid/DMT Limit (`thm:tabor`) -/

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
        a = 8 * E_star * w / (Real.pi * σ0 ^ 2))) := by
  intro A F_pull K
  have hbase := theorem_5a_envelope_real hE hw hσ hΩ_meas hΩ_fin hp_int hp_le hu_m hv_m hu_int hv_int
  have hcs : |B_el E_star u v| ≤ Real.sqrt (2 * K * U_el E_star u) := by
    have hq := U_el_B_el_quad_nonneg hE hu_m hv_m hu_int hv_int
    have hUu_nn : 0 ≤ U_el E_star u := ENNReal.toReal_nonneg
    have hUv_nn : 0 ≤ U_el E_star v := ENNReal.toReal_nonneg
    have h1 : |B_el E_star u v| ≤ 2 * Real.sqrt (U_el E_star u * U_el E_star v) :=
      abs_B_el_le_two_sqrt hUu_nn hUv_nn hq
    have h2 : 2 * Real.sqrt (U_el E_star u * U_el E_star v) = Real.sqrt (2 * K * U_el E_star u) := by
      have hsq2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm
      conv_lhs => arg 1; rw [hsq2]
      rw [← Real.sqrt_mul (by positivity)]
      dsimp only [K]; congr 1; ring
    rwa [h2] at h1
  refine ⟨hbase.1, ?_, hcs, hbase.2.2.1, hbase.2.2.2⟩
  intro hφ_int hφ_lb hPi_le
  have hconst_int : IntegrableOn (fun _ : R2 => -w) Ω volume := integrableOn_const hΩ_fin
  have hint_ge : -w * A ≤ ∫ x in Ω, φ (u x + h x - d) := by
    have hmono := setIntegral_mono_on hconst_int hφ_int hΩ_meas (fun x _ => hφ_lb (u x + h x - d))
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hmono
    exact hmono
  have hU_le : U_el E_star u ≤ w * A := by linarith
  have hUv_nn : 0 ≤ U_el E_star v := ENNReal.toReal_nonneg
  have hK_nn : 0 ≤ K := by dsimp only [K]; linarith
  refine ⟨hU_le, le_trans hcs (Real.sqrt_le_sqrt ?_)⟩
  nlinarith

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
      ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) = 2 * Real.pi * w * Real.sqrt (r1 * r2)) :=
  theorem_5b_dmt_ellipsoid hr1 hr2 hφ_diff hφ_lim hφ_int hφ_int_prod hφ_lower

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
    U_el E_star u - α * ∫ x : R2, p x * h x = 2 * U_adh φ u h d :=
  theorem_5b_all_tabor_virial_hom hε hε1 hp h_hom hφ_diff h_meas h_int_phi h_meas' h_bound_int h_dom h_stat

/-! ## Theorem 6 — 21-Constant Anisotropic Half-Spaces and Finite-Thickness Rigidly Backed Layers (`thm:aniso_layer`) -/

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
    (U_el_fourier (2 / γ_max) (fourierTransform2D u) ≤ U_el_aniso γ (fourierTransform2D u)) :=
  ⟨fun lam hlam => by rw [fourierTransform2D_dilate u hlam]; exact U_el_aniso_dilate hγ_hom (fourierTransform2D u) hlam,
   theorem_6a_aniso_virial_fourier hγ_hom hε hp h_meas h_int_phi h_meas' h_bound_int h_dom h_diff h_loc_min,
   U_el_aniso_ge_isotropic hγ_pos hγ_le (fourierTransform2D u) hint_iso hint_aniso⟩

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
      deriv (Phi_bond 1) ξ = -(2 * ξ ^ 2 * Real.cosh ξ ^ 2) / (Real.sinh ξ * Real.cosh ξ - ξ) ^ 2) :=
  ⟨fun hint_half hloc => theorem_6b_fric_layer_virial (le_of_lt hE) hH hε hu_meas hint_half hp
      h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc,
   fun hint_half hloc => theorem_6b_bond_layer_virial (le_of_lt hE) hκ hH hε hu_meas hint_half hp
      h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc,
   fun Φ lam hlam => by
     rw [fourierTransform2D_dilate u hlam]
     exact U_el_layer_dilate E_star Φ H (fourierTransform2D u) hlam,
   fun _ hξ => ⟨Phi_fric_gt_one hξ, hasDerivAt_Phi_fric hξ, Phi_fric_deriv_neg hξ, Phi_fric_mul_deriv_bound hξ⟩,
   fun _ _ hκ' hξ => ⟨Phi_bond_gt_one hκ' hξ, hasDerivAt_Phi_bond hκ' hξ,
     Phi_bond_deriv_neg hκ' hξ, Phi_bond_mul_deriv_bound hκ' hξ⟩,
   fun _ hξ => ⟨Phi_bond_incompressible hξ, (Phi_bond_incompressible_deriv hξ).1⟩⟩

end AdhesionContactLaw.Paper
