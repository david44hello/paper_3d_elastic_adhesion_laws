-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified since the earlier Apache-licensed version listed in NOTICE.
module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Defs.CitedInputs
public import AdhesionContactLaw.Defs.TorusDefs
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
public import AdhesionContactLaw.Proofs.Door1FullTheorems
public import AdhesionContactLaw.Proofs.TorusSobolev
public import AdhesionContactLaw.Proofs.HdotHalf

@[expose] public section

open MeasureTheory Set Filter Topology Real UnitAddTorus

namespace AdhesionContactLaw.Paper

attribute [local instance] instMeasureSpaceUnitAddCircle

/-! Auxiliary library statements. Some require intermediate results of the paper.
The two separate comparison targets are proved in `ShapeBounds.lean`. -/

/-! ## Theorem 1 — Exact 3D Cohesive Pohozaev–Virial Law and Limiting Regimes (`thm:virial`) -/

theorem thm_1a_cohesive_virial {E_star d ε : ℝ} (_hE : 0 < E_star) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound bound_v : R2 → ℝ} (v : R2)
    (_hU_fin : U_elENN E_star u ≠ ⊤)
    (_hφ_diff : ∀ x : R2, DifferentiableAt ℝ φ (u x + h x - d))
    (_hh_diff : ∀ᵐ x : R2 ∂volume, DifferentiableAt ℝ h x)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun x : R2 => φ (u x + h x - d)) volume)
    (h_int_ph : Integrable (fun x : R2 => p x * fderiv ℝ h x x) volume)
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
    U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d ∧
    ((∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (fun y : R2 => φ (u y + h (y - t • v) - d)) volume) →
      Integrable (fun x : R2 => p x * fderiv ℝ h x v) volume →
      AEStronglyMeasurable
        (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y v))) volume →
      Integrable bound_v volume →
      (∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
        ‖deriv φ (u y + h (y - t • v) - d) * (-(fderiv ℝ h (y - t • v) v))‖ ≤ bound_v y) →
      (∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
        HasDerivAt (fun s : ℝ => φ (u y + h (y - s • v) - d))
          (deriv φ (u y + h (y - t • v) - d) * (-(fderiv ℝ h (y - t • v) v))) t) →
      (IsLocalMin (fun t : ℝ => Pi_total E_star φ (translate (t • v) u) h d) 0 ∨
        HasDerivAt (fun t : ℝ => Pi_total E_star φ (translate (t • v) u) h d) 0 0) →
      ∫ x : R2, p x * fderiv ℝ h x v = 0 ∧
        U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x (x - v) = 2 * U_adh φ u h d) := by
  have hvir : U_el E_star u - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by
    rcases h_stat with hloc | hder
    · exact theorem_1a_cohesive_virial_localMin hε hp h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc
    · exact theorem_1a_cohesive_virial hp
        (hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff) hder
  refine ⟨hvir, fun hm_v hint_pv hm'_v hbv_int hdom_v hdiff_v hstat_v => ?_⟩
  have hbal : ∫ x : R2, p x * fderiv ℝ h x v = 0 := by
    rcases hstat_v with hloc | hder
    · exact theorem_1a_horizontal_balance_localMin hε v hp hm_v h_int_phi hm'_v hbv_int hdom_v hdiff_v hloc
    · exact theorem_1a_horizontal_balance v hp
        (hasDerivAt_Phi_translate_integral v hε hm_v h_int_phi hm'_v hbv_int hdom_v hdiff_v) hder
  exact ⟨hbal, theorem_1a_origin_invariance v hvir hbal h_int_ph hint_pv⟩

theorem thm_1b_signorini_hilbert {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE) :
    (∀ (h : R2 → ℝ) (d : ℝ),
      (∃ v0 : R2 → ℝ, Measurable v0 ∧ MemLp v0 4 volume ∧ gagliardoEnergyENN Set.univ v0 < ⊤ ∧
        ∀ᵐ x ∂volume, d - h x ≤ v0 x) →
      ∃ u_star : R2 → ℝ,
        Measurable u_star ∧ MemLp u_star 4 volume ∧ gagliardoEnergyENN Set.univ u_star < ⊤ ∧
        (∀ᵐ x ∂volume, d - h x ≤ u_star x) ∧
        (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
          (∀ᵐ x ∂volume, d - h x ≤ v x) →
          U_el E_star u_star ≤ U_el E_star v ∧
          0 ≤ B_el E_star u_star (fun x => v x - u_star x) ∧
          (U_el E_star v ≤ U_el E_star u_star → v =ᵐ[volume] u_star)) ∧
        (∀ z : R2 → ℝ, Measurable z → MemLp z 4 volume → gagliardoEnergyENN Set.univ z < ⊤ →
          (∀ᵐ x ∂volume, 0 ≤ z x) → 0 ≤ B_el E_star u_star z)) ∧
    (∀ (d : ℝ) (h : R2 → ℝ) (lam : ℝ), 0 < lam →
      E_signorini E_star d h lam = lam * E_signorini E_star d h 1) ∧
    (∀ (α : ℝ) (h : R2 → ℝ), 0 < α →
      (∀ (c : ℝ), 0 < c → ∀ x : R2, h (c • x) = c ^ α * h x) →
      ∀ d : ℝ, 0 < d →
        E_signorini E_star d h 1 = d ^ ((2 * α + 1) / α) * E_signorini E_star 1 h 1 ∧
        let F_d := ((2 * α + 1) / α) * d ^ ((α + 1) / α) * E_signorini E_star 1 h 1
        HasDerivAt (fun d' : ℝ => E_signorini E_star d' h 1) F_d d ∧
        E_signorini E_star d h 1 = (α / (2 * α + 1)) * F_d * d) :=
  HdotHalf.door2c_thm_1b_signorini_real D

theorem thm_1c_jkr_virial {E_star d : ℝ} {Ω : Set R2} {h : R2 → ℝ}
    {B : Type*} [MeasurableSpace B]
    (D : HadamardIrwinGriffithData E_star d Ω h B) :
    (∀ lam : ℝ, 0 < lam → E_jkr E_star d Ω h lam = lam * E_jkr E_star d Ω h 1) ∧
    E_jkr E_star d Ω h 1 - D.p_dot_xgradh =
      ∫ s : B, D.G_loc s * inner ℝ (D.pos s) (D.normal s) ∂D.μB ∧
    (∀ w : ℝ, (∀ s : B, D.G_loc s = w) →
      E_jkr E_star d Ω h 1 - D.p_dot_xgradh = 2 * w * D.A) :=
  ⟨fun _ hlam => E_jkr_scaling E_star d Ω h hlam, door1_thm_1c_jkr_full D⟩

theorem thm_1d_periodic_torus {E_star : ℝ} (hE : 0 < E_star) :
    (∀ {M : ℝ}, 0 ≤ M → ∀ u : ℕ → TorusL2,
      (∀ n, Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u n : Torus2 → ℂ) m‖ ^ 2)) →
      (∀ n, torusHhalfNormSq (u n) ≤ M) →
      ∃ (u_star : TorusL2) (φ_sub : ℕ → ℕ), StrictMono φ_sub ∧
        Tendsto (fun k => u (φ_sub k)) atTop (nhds u_star) ∧
        (∀ᵐ x : Torus2 ∂volume, Tendsto (fun k => ((u (φ_sub k) : Torus2 → ℂ) x)) atTop
          (nhds ((u_star : Torus2 → ℂ) x))) ∧
        Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2) ∧
        torusHhalfNormSq u_star ≤ M ∧
        U_el_torusL2 E_star u_star ≤ liminf (fun k => U_el_torusL2 E_star (u (φ_sub k))) atTop) ∧
    (∀ {s w M g_inf : ℝ}, 0 < s → 0 ≤ M →
      ∀ (φ : ℝ → ℝ), LowerSemicontinuous φ → (∀ g, -w ≤ φ g) →
      ∀ (h_tilde : Torus2 → ℝ) (d : ℝ) (u : ℕ → TorusL2),
      (∀ n, Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u n : Torus2 → ℂ) m‖ ^ 2)) →
      (∀ n, torusHhalfNormSq (u n) ≤ M) →
      (∀ n, Integrable (fun x : Torus2 => φ (((u n : Torus2 → ℂ) x).re + h_tilde x - d)) volume) →
      Tendsto (fun n => s * U_el_torusL2 E_star (u n) +
        ∫ x : Torus2, φ (((u n : Torus2 → ℂ) x).re + h_tilde x - d)) atTop (nhds g_inf) →
      (∀ v : TorusL2,
        (∫⁻ x : Torus2, ENNReal.ofReal (φ (((v : Torus2 → ℂ) x).re + h_tilde x - d) + w)) < ⊤ →
        Integrable (fun x : Torus2 => φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)) volume) →
      ∃ u_star : TorusL2,
        Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2) ∧
        torusHhalfNormSq u_star ≤ M ∧
        s * U_el_torusL2 E_star u_star +
          ∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) ≤ g_inf) ∧
    (∀ {s0 w M : ℝ}, 0 < s0 → 0 ≤ M →
      ∀ (φ : ℝ → ℝ), LowerSemicontinuous φ → (∀ g, -w ≤ φ g) →
      ∀ (h_tilde : Torus2 → ℝ) (d : ℝ) (Adm : Set TorusL2),
      (∀ v ∈ Adm, Integrable (fun x : Torus2 => φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)) volume) →
      (∀ v : TorusL2,
        Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (v : Torus2 → ℂ) m‖ ^ 2) →
        (∫⁻ x : Torus2, ENNReal.ofReal (φ (((v : Torus2 → ℂ) x).re + h_tilde x - d) + w)) < ⊤ →
        v ∈ Adm) →
      ∀ (g : ℝ → ℝ),
      (∀ s : ℝ, 0 < s →
        IsGLB ((fun v : TorusL2 => s * U_el_torusL2 E_star v +
          ∫ x : Torus2, φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)) '' Adm) (g s)) →
      ∀ (u_star : TorusL2), u_star ∈ Adm →
      g s0 = s0 * U_el_torusL2 E_star u_star +
        ∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) →
      (∀ v ∈ Adm,
        s0 * U_el_torusL2 E_star v +
          ∫ x : Torus2, φ (((v : Torus2 → ℂ) x).re + h_tilde x - d) ≤ g s0 → v = u_star) →
      (∀ᶠ s in 𝓝 s0, ∃ v ∈ Adm,
        Summable (fun m : TorusIdx => (1 + torusFreq m) * ‖mFourierCoeff (v : Torus2 → ℂ) m‖ ^ 2) ∧
        torusHhalfNormSq v ≤ M ∧
        g s = s * U_el_torusL2 E_star v +
          ∫ x : Torus2, φ (((v : Torus2 → ℂ) x).re + h_tilde x - d)) →
      HasDerivAt g (U_el_torusL2 E_star u_star) s0 ∧
      HasDerivAt (fun L : ℝ => L ^ 2 * g L⁻¹)
        (U_el_torusL2 E_star u_star +
          2 * s0⁻¹ * (∫ x : Torus2, φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d))) s0⁻¹) ∧
    (∀ (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d : ℝ) (Adm : Set (R2 → ℝ)), Adm.Nonempty →
      ∀ (PiStar : ℝ → ℝ),
      (∀ L : ℝ, 0 < L → IsGLB (Pi_torus E_star φ h_tilde d L '' (dilate L⁻¹ '' Adm)) (PiStar L)) →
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
          U_el_L - 2 * U_adh_L = L * D))) :=
  ⟨fun hM u hs hb => torus_rellich_kondrachov (le_of_lt hE) hM u hs hb,
   fun hs hM φ hlsc hlb ht d u hsu hbu hint hmin hint_s =>
     torus_1d_attainment_of_bounded hE hs φ hlsc hlb ht d hM u hsu hbu hint hmin hint_s,
   fun hs0 hM φ hlsc hlb ht d Adm hAi hAc g hg u_s hu_m hu_min hu_uniq hatt =>
     torus_1d_unique_minimizer_differentiable hE hs0 hM φ hlsc hlb ht d Adm hAi hAc g hg u_s hu_m hu_min hu_uniq hatt,
   fun φ ht d Adm hAdm PiStar hglb =>
     theorem_1d_periodic_torus_complete E_star φ ht d Adm hAdm PiStar hglb⟩

/-! ## Theorem 2 — Pythagorean Roughness Decomposition, Flat-Punch Serrin Rigidity, Annular Separation (`thm:pythagoras`) -/

theorem thm_2a_pythagorean_hilbert {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalSobolevData E_star hE)
    (Ω : Set R2) (h : R2 → ℝ)
    (hne_cap : ∃ v : R2 → ℝ, Measurable v ∧ MemLp v 4 volume ∧ gagliardoEnergyENN Set.univ v < ⊤ ∧
      ∀ᵐ x ∂(volume.restrict Ω), v x = 1)
    (hne_h : ∃ w : R2 → ℝ, Measurable w ∧ MemLp w 4 volume ∧ gagliardoEnergyENN Set.univ w < ⊤ ∧
      ∀ᵐ x ∂(volume.restrict Ω), w x = -h x)
    (hΩ_pos : 0 < (volume : Measure R2) Ω) :
    ∃ vΩ : R2 → ℝ,
      Measurable vΩ ∧ MemLp vΩ 4 volume ∧ gagliardoEnergyENN Set.univ vΩ < ⊤ ∧
      (∀ᵐ x ∂(volume.restrict Ω), vΩ x = 1) ∧
      (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
        (∀ᵐ x ∂(volume.restrict Ω), v x = 1) → U_el E_star vΩ ≤ U_el E_star v) ∧
      let K := 2 * U_el E_star vΩ
      0 < K ∧
      (∃ (d0 : ℝ) (u0 : R2 → ℝ),
        Measurable u0 ∧ MemLp u0 4 volume ∧ gagliardoEnergyENN Set.univ u0 < ⊤ ∧
        (∀ᵐ x ∂(volume.restrict Ω), u0 x = d0 - h x) ∧
        (∀ (d : ℝ) (v : R2 → ℝ), Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
          (∀ᵐ x ∂(volume.restrict Ω), v x = d - h x) → U_el E_star u0 ≤ U_el E_star v) ∧
        B_el E_star u0 vΩ = 0 ∧
        (∀ d : ℝ,
          let u : R2 → ℝ := fun x => u0 x + (d - d0) * vΩ x
          let F_pull := -B_el E_star u vΩ
          (∀ᵐ x ∂(volume.restrict Ω), u x = d - h x) ∧
          (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
            (∀ᵐ x ∂(volume.restrict Ω), v x = d - h x) → U_el E_star u ≤ U_el E_star v) ∧
          d = d0 - F_pull / K ∧
          U_el E_star u = U_el E_star u0 + F_pull ^ 2 / (2 * K) ∧
          2 * U_el E_star u + F_pull * d = 2 * U_el E_star u0 + F_pull * d0)) := by
  obtain ⟨vΩ, hv_m, hv_lp, hv_gag, hv_eq, hv_min, hK_pos, ⟨d0, u0, hu0_m, hu0_lp, hu0_gag, hu0_eq, hu0_min, hu0_orth, hpyth⟩, _⟩ :=
    HdotHalf.door2c_thm_2a_and_5a_real D Ω h hne_cap hne_h hΩ_pos
  refine ⟨vΩ, hv_m, hv_lp, hv_gag, hv_eq, hv_min, hK_pos,
    ⟨d0, u0, hu0_m, hu0_lp, hu0_gag, hu0_eq, hu0_min, hu0_orth, fun d => ?_⟩⟩
  obtain ⟨hu_eq, hu_min, hd_eq, hU_eq⟩ := hpyth d
  refine ⟨hu_eq, hu_min, hd_eq, hU_eq, ?_⟩
  set K := 2 * U_el E_star vΩ
  set u : R2 → ℝ := fun x => u0 x + (d - d0) * vΩ x
  set F_pull := -B_el E_star u vΩ
  have hU_eq' : U_el E_star u = U_el E_star u0 + F_pull ^ 2 / (2 * K) := hU_eq
  have hd_eq' : d = d0 - F_pull / K := hd_eq
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  calc 2 * U_el E_star u + F_pull * d
      = 2 * (U_el E_star u0 + F_pull ^ 2 / (2 * K)) + F_pull * (d0 - F_pull / K) := by rw [hU_eq', hd_eq']
    _ = 2 * U_el E_star u0 + F_pull * d0 := by field_simp [hK_ne]; ring

theorem thm_2b_flat_punch_serrin {E_star d w K F_pull : ℝ} {Ω : Set R2}
    {B : Type*} [MeasurableSpace B]
    (hw : 0 < w) (hK : 0 < K) (hF : 0 ≤ F_pull)
    (D : HadamardIrwinGriffithData E_star d Ω (fun _ => 0) B)
    (S : FractionalSerrinSymmetryData Ω B D.G_loc w)
    (h_flat_E : E_jkr E_star d Ω (fun _ => 0) 1 = F_pull ^ 2 / (2 * K))
    (h_flat_p : D.p_dot_xgradh = 0)
    (h_horiz_G : ∀ x0 : R2, ∫ s : B, D.G_loc s * inner ℝ x0 (D.normal s) ∂D.μB = 0) :
    (∀ x0 : R2, F_pull ^ 2 / (2 * K) =
      ∫ s : B, D.G_loc s * inner ℝ (D.pos s - x0) (D.normal s) ∂D.μB) ∧
    ((∀ s : B, D.G_loc s = w) → F_pull = F_EB w K D.A ∧ (∃ (x0 : R2) (a : ℝ), 0 < a ∧ Ω = Metric.ball x0 a)) ∧
    ((∀ s : B, D.G_loc s ≤ w) →
      (∀ x0 : R2, F_pull ≤ Real.sqrt (4 * w * K * A_plus D.μB D.pos D.normal x0)) ∧
      F_pull ≤ sInf (Set.range (fun x0 : R2 =>
        Real.sqrt (4 * w * K * A_plus D.μB D.pos D.normal x0)))) ∧
    ((∀ s : B, D.G_loc s ≤ w) →
      ∀ x0 : R2, (∀ s : B, 0 ≤ inner ℝ (D.pos s - x0) (D.normal s)) →
        A_plus D.μB D.pos D.normal x0 = D.A ∧
        F_pull ≤ F_EB w K D.A ∧
        (0 < ∫ s : B, (w - D.G_loc s) * inner ℝ (D.pos s - x0) (D.normal s) ∂D.μB →
          F_pull < F_EB w K D.A)) := by
  have h1c := (door1_thm_1c_jkr_full D).1
  rw [h_flat_E, h_flat_p, sub_zero] at h1c
  have h_hk : ∀ x0 : R2, F_pull ^ 2 / (2 * K) =
      ∫ s : B, D.G_loc s * inner ℝ (D.pos s - x0) (D.normal s) ∂D.μB := by
    intro x0
    have hint0 : Integrable (fun s : B => D.G_loc s * inner ℝ (D.pos s) (D.normal s)) D.μB := by
      simpa using D.integrable_G_flux 0
    have hint_x0 : Integrable (fun s : B => D.G_loc s * inner ℝ (D.pos s - x0) (D.normal s)) D.μB :=
      D.integrable_G_flux x0
    have hint_diff : Integrable (fun s : B => D.G_loc s * inner ℝ x0 (D.normal s)) D.μB := by
      have hsub := hint0.sub hint_x0
      refine hsub.congr (Eventually.of_forall fun s => ?_)
      dsimp only [Pi.sub_apply]
      rw [inner_sub_left]; ring
    have hsplit : ∫ s : B, D.G_loc s * inner ℝ (D.pos s - x0) (D.normal s) ∂D.μB =
        (∫ s : B, D.G_loc s * inner ℝ (D.pos s) (D.normal s) ∂D.μB) -
        ∫ s : B, D.G_loc s * inner ℝ x0 (D.normal s) ∂D.μB := by
      have hpt : (fun s : B => D.G_loc s * inner ℝ (D.pos s - x0) (D.normal s)) =
          fun s : B => D.G_loc s * inner ℝ (D.pos s) (D.normal s) -
            D.G_loc s * inner ℝ x0 (D.normal s) := by
        ext s; rw [inner_sub_left]; ring
      rw [hpt, integral_sub hint0 hint_diff]
    rw [hsplit, h_horiz_G x0, sub_zero, ← h1c]
  exact ⟨h_hk, door1_thm_2b_flat_punch_full hw hK hF D S h_hk⟩

theorem thm_2c_annulus_separation {E_star : ℝ} (hE : 0 < E_star)
    (D : AnnulusHadamardData E_star hE) :
    (∀ b a : ℝ, 0 < b → b < a → 0 < K_ringInvENN b a ∧ K_ringInvENN b a < ⊤) ∧
    (∀ c b a : ℝ, 0 < c → 0 < b → b < a → K_ring E_star (c * b) (c * a) = c * K_ring E_star b a) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      K_tilde_ring E_star ρ = K_ring E_star ρ 1 * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ))) ∧
    StrictMonoOn (K_tilde_ring E_star) (Set.Ioo 0 1) ∧
    (∀ ρ D' : ℝ, 0 < ρ → ρ < 1 → HasDerivAt (K_tilde_ring E_star) D' ρ → 0 < D') ∧
    (∀ r_min r_max : ℝ, 0 < r_min → r_min < r_max →
      let m := r_min ^ 2 / r_max ^ 2
      HasDerivAt (fun lam : ℝ => G_axi (Real.sqrt (r_min ^ 2 + lam)) (Real.sqrt (r_max ^ 2 + lam)))
        ((ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2)) 0 ∧
      (ellipticE m - ellipticK m) / (Real.pi ^ 2 * r_max * r_min ^ 2) < 0) ∧
    (∀ b a : ℝ, 0 < b → b < a →
      let ρ := b / a
      let κ := fun r : ℝ => K_ring E_star r 1
      D.G_out1 b a = (κ ρ - ρ * deriv κ ρ) / (4 * Real.pi * a) ∧
      D.G_in1 b a = -deriv κ ρ / (4 * Real.pi * a * ρ) ∧
      D.G_in1 b a < D.G_out1 b a) ∧
    (∀ b a w d_a : ℝ, 0 < b → b < a → 0 < w → 0 ≤ d_a →
      let F_pull := K_ring E_star b a * d_a
      let G_out := d_a ^ 2 * D.G_out1 b a
      let G_in := d_a ^ 2 * D.G_in1 b a
      max G_out G_in = w →
      F_EB w (K_ring E_star b a) (Real.pi * (a ^ 2 - b ^ 2)) < F_pull ∧
      F_pull = Real.sqrt (4 * w * K_ring E_star b a *
        (Real.pi * a ^ 2 - Real.pi * b ^ 2 * (G_in / G_out)))) ∧
    (∀ a w : ℝ, 0 < a → 0 < w →
      let F_pin := fun t : ℝ => K_ring E_star (a - t) a * Real.sqrt (w / D.G_out1 (a - t) a)
      let F_eb := fun t : ℝ => F_EB w (K_ring E_star (a - t) a) (Real.pi * (a ^ 2 - (a - t) ^ 2))
      Tendsto (fun t : ℝ => (F_pin t / F_eb t) / Real.sqrt ((1 / 2 : ℝ) * Real.log (32 * a / t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto F_pin (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  have hd := door1_thm_2c_annulus_full hE D
  refine ⟨fun b a hb hba => ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity [lt_trans hb hba]))
      (K_ringInvENN_lower_bound hb hba), K_ringInvENN_lt_top hb hba⟩,
    fun _ _ _ hc hb hba => K_ring_scale E_star hc hb hba,
    fun _ hρ0 hρ1 => K_tilde_ring_eq_kappa E_star hρ0 hρ1,
    theorem_2c_K_tilde_strictMono hE,
    fun _ _ hρ0 hρ1 hD => theorem_2c_K_tilde_deriv_pos hE hρ0 hρ1 hD,
    fun _ _ h1 h2 => theorem_2c_ring_kernel_deriv h1 h2,
    hd.1, ?_, hd.2.2⟩
  intro b a w d_a hb hba hw hda F_pull G_out G_in honset
  have ha : 0 < a := lt_trans hb hba
  have hK_pos : 0 < K_ring E_star b a := by
    unfold K_ring
    have hlt := K_ringInvENN_lt_top hb hba
    have hlo : 0 < K_ringInvENN b a :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (K_ringInvENN_lower_bound hb hba)
    exact div_pos hE (ENNReal.toReal_pos (ne_of_gt hlo) (ne_of_lt hlt))
  obtain ⟨hGout_eq, hGin_eq, _⟩ := hd.1 b a hb hba
  have hK_scale : K_ring E_star b a = a * K_ring E_star (b / a) 1 := by
    have hsc := K_ring_scale E_star ha (div_pos hb ha) ((div_lt_one ha).mpr hba)
    rw [mul_div_cancel₀ _ (ne_of_gt ha), mul_one] at hsc
    exact hsc
  have hbal1 : 2 * Real.pi * a ^ 2 * D.G_out1 b a - 2 * Real.pi * b ^ 2 * D.G_in1 b a =
      K_ring E_star b a / 2 := by
    rw [hGout_eq, hGin_eq, hK_scale]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hane : a ≠ 0 := ne_of_gt ha
    have hbne : b ≠ 0 := ne_of_gt hb
    field_simp [hpi, hane, hbne]
    ring
  have hbal : F_pull ^ 2 / (2 * K_ring E_star b a) =
      2 * Real.pi * a ^ 2 * G_out - 2 * Real.pi * b ^ 2 * G_in := by
    dsimp only [F_pull, G_out, G_in]
    have hK_ne : K_ring E_star b a ≠ 0 := ne_of_gt hK_pos
    calc (K_ring E_star b a * d_a) ^ 2 / (2 * K_ring E_star b a)
        = d_a ^ 2 * (K_ring E_star b a / 2) := by field_simp [hK_ne]
      _ = d_a ^ 2 * (2 * Real.pi * a ^ 2 * D.G_out1 b a - 2 * Real.pi * b ^ 2 * D.G_in1 b a) := by
            rw [hbal1]
      _ = 2 * Real.pi * a ^ 2 * (d_a ^ 2 * D.G_out1 b a) -
            2 * Real.pi * b ^ 2 * (d_a ^ 2 * D.G_in1 b a) := by ring
  exact hd.2.1 b a w F_pull G_out G_in hb hba hw (mul_nonneg (le_of_lt hK_pos) hda)
    (mul_nonneg (sq_nonneg d_a) (by
      have hn := (annulus_antitone hE).derivWithin_nonpos (x := b / a)
      rw [derivWithin_of_mem_nhds (Ioo_mem_nhds (div_pos hb ha) ((div_lt_one ha).mpr hba))] at hn
      rw [hGin_eq]
      exact div_nonneg (neg_nonneg.mpr hn) (by positivity))) (by dsimp only [G_out, G_in]; ring)
    hbal honset

/-! ## Theorem 3 & Corollary 1 — Patch-Wise JKR Ceiling, Ellipsoidal Sonine–Weber–Schafheitlin Ceiling, and Conical JKR (`thm:jkr_bound`, `thm:jkr_ellipsoid`, `cor:cone`) -/

theorem thm_3a_jkr_patch_ceiling {E_star d w α K d0 U_rough F_pull p_dot_h : ℝ}
    {Ω : Set R2} {h : R2 → ℝ} {B : Type*} [MeasurableSpace B]
    (hE : 0 < E_star) (hα : 0 < α) (hK : 0 < K) (hU : 0 < U_rough)
    (hden : 0 < α * K * d0 + S_alpha α K U_rough)
    (D : HadamardIrwinGriffithData E_star d Ω h B)
    (h_euler : D.p_dot_xgradh = α * p_dot_h)
    (h_pyth : E_jkr E_star d Ω h 1 = U_rough + F_pull ^ 2 / (2 * K))
    (h_pair : -p_dot_h = 2 * U_rough + F_pull * d0) :
    let D_dil_val := D_dil D.μB D.pos D.normal D.G_loc w D.A
    (1 + 2 * α) * U_rough + α * F_pull * d0 + F_pull ^ 2 / (2 * K) + D_dil_val = 2 * w * D.A ∧
    B_alpha w α K D.A d0 U_rough - F_pull =
      ((F_pull - S_alpha α K U_rough) ^ 2 + 2 * K * D_dil_val) /
        (2 * (α * K * d0 + S_alpha α K U_rough)) ∧
    (0 ≤ D_dil_val →
      F_pull ≤ B_alpha w α K D.A d0 U_rough ∧
      (F_pull = B_alpha w α K D.A d0 U_rough ↔
        F_pull = S_alpha α K U_rough ∧ D_dil_val = 0)) ∧
    (∀ lam c : ℝ, 0 < lam → 0 < c →
      B_alpha w 2 (c * lam * K) (lam ^ 2 * D.A) (lam ^ 2 * d0) (c * lam ^ 5 * U_rough) =
        B_alpha w 2 K D.A d0 U_rough) ∧
    (∀ R a : ℝ, 0 < R → 0 < a →
      B_alpha w 2 (2 * E_star * a) (Real.pi * a ^ 2) (a ^ 2 / (3 * R))
        (4 * E_star * a ^ 5 / (45 * R ^ 2)) = (3 / 2) * Real.pi * w * R) := by
  have h3a := door1_thm_3a_jkr_patch_full (w := w) hα hK hU hden D h_euler h_pyth h_pair
  exact ⟨h3a.1, h3a.2.1, h3a.2.2,
    fun _ _ hlam hc => thm3a_alpha2_scale_and_modulus_invariant hlam hc,
    fun _ _ hR ha => (thm3a_sphere_exact hE hR ha).2.2⟩

theorem thm_3b_ellipsoid_and_cor1 {E_star w r1 r2 : ℝ}
    (hE : 0 < E_star) (hw : 0 < w) (hr2 : 0 < r2) (hr12 : r2 < r1)
    (D : EllipticalGalinJohnsonData E_star hE) :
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
    (∀ (a g c1 c2 : ℝ), 0 < a → 0 < g → g ≤ 1 →
      let b := g * a
      let m := 1 - g ^ 2
      (1 / E_star) * ∫ k : R2, (1 / (2 * Real.pi) ^ 2) *
          (‖fourierTransform2D (galinPressure a b c1 c2) k‖ ^ 2 / ‖k‖) =
        (Real.pi / (10 * E_star * a)) *
          (M0_closed m * c1 ^ 2 + 2 * M1_closed m * c1 * c2 + M2_closed m * c2 ^ 2)) ∧
    (∀ m : ℝ, 0 ≤ m → m < 1 →
      M_int 0 m = M0_closed m ∧ M_int 1 m = M1_closed m ∧ M_int 2 m = M2_closed m) ∧
    (M_int 0 0 = 2 * Real.pi ∧ M_int 1 0 = 0 ∧ M_int 2 0 = Real.pi) ∧
    (∀ (a g : ℝ), 0 < a → 0 < g → g ≤ 1 →
      let m := 1 - g ^ 2
      let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
      let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
      D.d0_ellip r1 r2 a g = (a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹) ∧
      sSup (galinValues E_star r1 r2 a g) = (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2 ∧
      B_alpha w 2 (D.K_ellip a g) (Real.pi * g * a ^ 2) (D.d0_ellip r1 r2 a g)
        (sSup (galinValues E_star r1 r2 a g)) = B2_ellipsoid w r1 r2 g) ∧
    (∃ M : ℝ, M < (3 / 2) * Real.pi * w * Real.sqrt (r1 * r2) ∧
      ∀ a g : ℝ, 0 < a → 0 < g → g ≤ 1 →
        B_alpha w 2 (D.K_ellip a g) (Real.pi * g * a ^ 2) (D.d0_ellip r1 r2 a g)
          (sSup (galinValues E_star r1 r2 a g)) ≤ M) ∧
    (∀ t : ℝ, 0 < t →
      (∀ a F_pull : ℝ, 0 < a →
        (1 + 2 * 1) * D.U_rough_cone a t + 1 * F_pull * D.d0_cone a t +
            F_pull ^ 2 / (2 * D.K_cone a) = 2 * w * (Real.pi * a ^ 2) →
          F_pull ≤ 54 * w ^ 2 / (Real.pi * E_star * t ^ 3)) ∧
      (let a_opt := 18 * w / (Real.pi * E_star * t ^ 2)
       let F_opt := 54 * w ^ 2 / (Real.pi * E_star * t ^ 3)
       0 < a_opt ∧
         (1 + 2 * 1) * D.U_rough_cone a_opt t + 1 * F_opt * D.d0_cone a_opt t +
           F_opt ^ 2 / (2 * D.K_cone a_opt) = 2 * w * (Real.pi * a_opt ^ 2) ∧
         F_opt = (1 / 3) * S_alpha 1 (D.K_cone a_opt) (D.U_rough_cone a_opt t)) ∧
      (∀ a : ℝ, 0 < a →
        B_alpha w 1 (D.K_cone a) (Real.pi * a ^ 2) (D.d0_cone a t) (D.U_rough_cone a t) =
          4 * w * a / t)) := by
  have hd := door1_thm_3b_and_cor1_full hE hw D
  have hr1 : 0 < r1 := lt_trans hr2 hr12
  refine ⟨fun _ _ hg0 hg1 hs0 hs1 => theorem_3b_johnson_greenwood_jensen hg0 hg1 hs0 hs1,
    fun _ hρ θ => ⟨fourierTransform2D_galinMuPlus hρ θ, fourierTransform2D_galinMuMinus hρ θ⟩,
    integral_sphericalBesselJ2_sq,
    fun _ _ c1 c2 ha hg0 hg1 => theorem_3b_galin_fourier_energy hE ha hg0 hg1 c1 c2,
    fun _ hm0 hm1 => theorem_3b_M_closed_form hm0 hm1,
    M_int_at_zero,
    fun a g ha hg0 hg1 => hd.1 r1 r2 a g hr1 hr2 ha hg0 hg1,
    hd.2.1 r1 r2 hr2 hr12, ?_⟩
  intro t ht
  have hc := cor1_conical_jkr hE hw ht
  refine ⟨hd.2.2 t ht, ?_, ?_⟩
  · dsimp only
    have ha_opt : 0 < 18 * w / (Real.pi * E_star * t ^ 2) := hc.2.2.1.1
    rw [D.K_cone_eq _ ha_opt, D.d0_cone_eq _ t ha_opt ht, D.U_rough_cone_eq _ t ha_opt ht]
    refine ⟨ha_opt, (hc.1 _ _ ha_opt).mpr hc.2.2.1.2.1, hc.2.2.1.2.2⟩
  · intro a ha
    rw [D.K_cone_eq a ha, D.d0_cone_eq a t ha ht, D.U_rough_cone_eq a t ha ht]
    exact hc.2.2.2 a ha

/-! ## Theorem 4, Theorem 2(d), & Corollary 2 — Gagliardo Floor, Landen Sphere Ratio, $H \le 1/2$ Destruction, Two-Sided Stiffness Sandwich, and Contact Splitting (`thm:rough`, `cor:moments`) -/

theorem thm_4a_gagliardo_floor_and_cor2 {E_star : ℝ} (hE : 0 < E_star) (w : ℝ)
    {Ω : Set R2} {h : R2 → ℝ} (_hΩ_meas : MeasurableSet Ω) (hh_m : Measurable h) :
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
        U_gag_sphere / U_rough_sphere = 1 / 2) ∧
    (∀ (μ : Measure ℝ),
      (∀ᵐ q ∂μ, 0 ≤ q) →
      Integrable (fun q : ℝ => q ^ 0) μ → Integrable (fun q : ℝ => q ^ 1) μ →
      Integrable (fun q : ℝ => q ^ 2) μ → Integrable (fun q : ℝ => q ^ 4) μ →
      0 < spectralMoment μ 1 → 0 < spectralMoment μ 4 →
      let h_rms := Real.sqrt (spectralMoment μ 0)
      let h'_rms := Real.sqrt (spectralMoment μ 2)
      let κ_Δ := Real.sqrt (spectralMoment μ 4)
      let h''_jjp := κ_Δ / 2
      (E_star / 4) * (h'_rms ^ 3 / κ_Δ) = (E_star / 8) * (h'_rms ^ 3 / h''_jjp) ∧
      (E_star / 4) * (h'_rms ^ 3 / κ_Δ) ≤ (E_star / 4) * spectralMoment μ 1 ∧
      (E_star / 4) * spectralMoment μ 1 ≤ (E_star / 4) * h_rms * h'_rms) :=
  ⟨(theorem_4a_gagliardo_floor E_star Ω h).1,
   (theorem_4a_gagliardo_floor E_star Ω h).2 hh_m,
   fun hpos hfin => theorem_4a_weff_ceiling hpos hfin,
   fun _ ht0 ht1 => landen_ellipticE ht0 ht1,
   ⟨integral_ellipticK_Icc, integral_ellipticE_Icc, integral_mul_ellipticK_Icc⟩,
   fun _ _ ha hR => theorem_4a_sphere_ratio_half_uncond hE ha hR,
   fun _ hsupp hm0 hm1 hm2 hm4 hp1 hp4 =>
     cor2_spectral_moment_sandwich hE hsupp hm0 hm1 hm2 hm4 hp1 hp4⟩

theorem thm_4b_fractal_destruction {E_star w c0 H δ : ℝ}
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
      U_roughENN E_star Ω h = ⊤) ∧
    (∀ (Ωp : Type) [MeasurableSpace Ωp] (ℙ : Measure Ωp) [SigmaFinite ℙ],
      0 < H →
      ∀ (hr : Ωp → R2 → ℝ), Measurable (Function.uncurry hr) →
      (∀ x y : R2, dyadicRadius δ (K_max + 1) ≤ ‖x - y‖ → ‖x - y‖ ≤ δ →
        ENNReal.ofReal (c0 * ‖x - y‖ ^ (2 * H)) ≤ ∫⁻ ω : Ωp, ENNReal.ofReal ((hr ω x - hr ω y) ^ 2) ∂ℙ) →
      ENNReal.ofReal ((E_star * (c0 * (2 : ℝ) ^ (-(2 * H))) / 64) *
          ∑ k ∈ Finset.range (K_max + 1), dyadicRadius δ k ^ (2 * H - 1)) *
          volume (densityCore Ω δ) ≤
        ∫⁻ ω : Ωp, U_roughENN E_star Ω (hr ω) ∂ℙ) :=
  ⟨fun hadh => theorem_4b_necessary_H12 hE hw hadh,
   tendsto_volume_densityCore hΩ_meas,
   fun hpos => exists_pos_volume_densityCore hΩ_meas hpos,
   fun hbdd hfin => memLp_two_of_gagliardoEnergyENN_lt_top hΩ_meas hbdd hh_m hfin,
   theorem_4b_dyadic_lower_bound hE hc0 hδ K_max hΩ_meas h_shell,
   fun hEq => (theorem_4b_dyadic_sum_closed_form hδ K_max).1 hEq,
   fun hLt => (theorem_4b_dyadic_sum_closed_form hδ K_max).2 hLt,
   theorem_4b_dyadic_sum_diverges hδ hH,
   fun hc0' hpos hall => theorem_4b_U_rough_eq_top hE hc0' hH hδ hΩ_meas hpos hall,
   fun _ _ ℙ _ hHpos _ hrm hS2 =>
     theorem_4b_stationary_tonelli ℙ hE hc0 hHpos hδ K_max hΩ_meas hrm hS2⟩

theorem thm_4c_and_2d_stiffness_sandwich {E_star : ℝ} {hE : 0 < E_star}
    (D : FractionalRearrangementRieszData E_star hE) :
    (∀ v₀ v₁ : R2 → ℝ, Measurable v₀ → Measurable v₁ →
      U_elENN E_star (fun x => max (v₀ x) (v₁ x)) + U_elENN E_star (fun x => min (v₀ x) (v₁ x)) ≤
        U_elENN E_star v₀ + U_elENN E_star v₁) ∧
    (∀ (N : ℕ) (E : Fin N → Set R2),
      K_varENN E_star (⋃ i : Fin N, E i) ≤ ∑ i : Fin N, K_varENN E_star (E i)) ∧
    (∀ (Ω : Set R2) (c : ℝ), 0 < c →
      K_varENN E_star ((fun x : R2 => c • x) '' Ω) = ENNReal.ofReal c * K_varENN E_star Ω) ∧
    (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → volume {x : R2 | v x ≠ 0} ≠ 0 →
      0 < U_elENN E_star v) ∧
    (∀ Ω : Set R2, 0 < volume Ω → volume Ω < ⊤ →
      ENNReal.ofReal (2 * E_star * Real.sqrt ((volume Ω).toReal / Real.pi)) ≤ K_varENN E_star Ω) ∧
    (∀ (Ω : Set R2) (v : R2 → ℝ), 0 < volume Ω → volume Ω < ⊤ →
      Measurable v → MemLp v 4 volume → (∀ x, 0 ≤ v x) →
      (∀ᵐ x ∂(volume.restrict Ω), 1 ≤ v x) →
      2 * U_elENN E_star v = ENNReal.ofReal (2 * E_star * Real.sqrt ((volume Ω).toReal / Real.pi)) →
      ∃ x0 : R2, v =ᵐ[volume] (fun x => D.rearrange v (x - x0))) ∧
    (∀ (N : ℕ) (E : Fin N → Set R2) (i0 i1 : Fin N), i0 ≠ i1 →
      0 < K_varENN E_star (E i0) → 0 < K_varENN E_star (E i1) →
      (∀ i : Fin N, K_varENN E_star (E i) ≠ ⊤) →
      K_varENN E_star (⋃ i : Fin N, E i) < ∑ i : Fin N, K_varENN E_star (E i)) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (w a0 : ℝ) (c : Fin N → R2), 0 < w → 0 < a0 →
      let a1 := a0 * (N : ℝ) ^ (-(1 / 2 : ℝ))
      let E : Fin N → Set R2 := fun i => Metric.ball (c i) a1
      F_EB w (K_varENN E_star (⋃ i : Fin N, E i)).toReal (Real.pi * a0 ^ 2) <
        (N : ℝ) ^ ((1 / 4 : ℝ)) * F_Kendall E_star w a0) := by
  have hd := door1_thm_4c_and_2d_full hE D
  exact ⟨fun v₀ v₁ hv₀ hv₁ => U_elENN_beurling_deny E_star v₀ v₁ hv₀ hv₁,
    fun N E => K_varENN_N_subadditive E_star N E,
    fun Ω _ hc => K_varENN_scale E_star Ω hc,
    fun _ hvm hvlp hnz => U_elENN_pos_of_memLp_ne_zero hE hvm hvlp hnz,
    hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩

/-! ## Theorem 5 — Finite-Range Cohesive Strength–Fracture Envelope, Rigid/DMT Limit, and All-$\mu_T$ Virial (`thm:tabor`) -/

theorem thm_5a_5b_cohesive_envelope_and_dmt {E_star w σ0 : ℝ}
    {hE : 0 < E_star} (hw : 0 < w) (hσ : 0 < σ0)
    (D : FractionalSobolevData E_star hE) :
    (∀ (Ω : Set R2), MeasurableSet Ω → 0 < volume Ω → volume Ω ≠ ⊤ →
      (∃ v : R2 → ℝ, Measurable v ∧ MemLp v 4 volume ∧ gagliardoEnergyENN Set.univ v < ⊤ ∧
        ∀ᵐ x ∂(volume.restrict Ω), v x = 1) →
      ∃ vΩ : R2 → ℝ,
        Measurable vΩ ∧ MemLp vΩ 4 volume ∧ gagliardoEnergyENN Set.univ vΩ < ⊤ ∧
        (∀ᵐ x ∂(volume.restrict Ω), vΩ x = 1) ∧
        (∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume → gagliardoEnergyENN Set.univ v < ⊤ →
          (∀ᵐ x ∂(volume.restrict Ω), v x = 1) → U_el E_star vΩ ≤ U_el E_star v) ∧
        let K := 2 * U_el E_star vΩ
        let A := (volume Ω).toReal
        0 < K ∧
        (∀ p : R2 → ℝ, IntegrableOn p Ω volume → (∀ x ∈ Ω, -p x ≤ σ0) →
          -(∫ x in Ω, p x) ≤ σ0 * A) ∧
        (∀ u : R2 → ℝ, Measurable u → MemLp u 4 volume → gagliardoEnergyENN Set.univ u < ⊤ →
          |B_el E_star u vΩ| ≤ Real.sqrt (2 * K * U_el E_star u) ∧
          (∀ (h : R2 → ℝ) (φ : ℝ → ℝ) (d : ℝ),
            IntegrableOn (fun x => φ (u x + h x - d)) Ω volume →
            (∀ g : ℝ, -w ≤ φ g) →
            U_el E_star u + ∫ x in Ω, φ (u x + h x - d) ≤ 0 →
            U_el E_star u ≤ w * A ∧ |B_el E_star u vΩ| ≤ Real.sqrt (2 * w * K * A)))) ∧
    (∀ a : ℝ, 0 < a →
      (σ0 * (Real.pi * a ^ 2) = Real.sqrt (2 * w * (2 * E_star * a) * (Real.pi * a ^ 2)) ↔
        a = 4 * E_star * w / (Real.pi * σ0 ^ 2)) ∧
      (σ0 * (Real.pi * a ^ 2) = F_Kendall E_star w a ↔
        a = 8 * E_star * w / (Real.pi * σ0 ^ 2))) ∧
    (∀ (r1 r2 d : ℝ) (φ : ℝ → ℝ), 0 < r1 → 0 < r2 →
      (∀ s : ℝ, 0 ≤ s → HasDerivAt φ (deriv φ (s - d)) (s - d)) →
      Tendsto φ atTop (𝓝 0) →
      IntegrableOn (fun s : ℝ => deriv φ (s - d)) (Set.Ioi (0 : ℝ)) volume →
      Integrable (fun p : ℝ × ℝ => deriv φ (p.1 ^ 2 / (2 * r1) + p.2 ^ 2 / (2 * r2) - d))
        (volume.prod volume) →
      (∀ g : ℝ, -w ≤ φ g) →
      ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) =
        2 * Real.pi * Real.sqrt (r1 * r2) * (-φ (-d)) ∧
      2 * Real.pi * Real.sqrt (r1 * r2) * (-φ (-d)) ≤ 2 * Real.pi * w * Real.sqrt (r1 * r2) ∧
      (∀ g_min : ℝ, φ g_min = -w → -d = g_min →
        ∫ x : R2, deriv φ (ellipsoidProfile r1 r2 x - d) = 2 * Real.pi * w * Real.sqrt (r1 * r2))) ∧
    (∀ (d α ε : ℝ), 0 < ε → ε < 1 →
      ∀ (φ : ℝ → ℝ) (u h p bound : R2 → ℝ),
      (∀ x : R2, p x = -deriv φ (u x + h x - d)) →
      (∀ (lam : ℝ), 0 < lam → ∀ y : R2, h (lam⁻¹ • y) = lam ^ (-α) * h y) →
      (∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
        DifferentiableAt ℝ φ (u y + lam ^ (-α) * h y - d)) →
      (∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
        AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume) →
      Integrable (fun x : R2 => φ (u x + h x - d)) volume →
      AEStronglyMeasurable (fun y : R2 => deriv φ (u y + h y - d) * (-(α * h y))) volume →
      Integrable bound volume →
      (∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
        ‖deriv φ (u y + lam ^ (-α) * h y - d) * ((-α * lam ^ (-α - 1)) * h y)‖ ≤ bound y) →
      (IsLocalMin (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 1 ∨
        HasDerivAt (fun lam : ℝ => Pi_total E_star φ (dilate lam u) h d) 0 1) →
      U_el E_star u - α * ∫ x : R2, p x * h x = 2 * U_adh φ u h d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω hΩ_meas hΩ_pos hΩ_fin hne_cap
    have hne_0 : ∃ w0 : R2 → ℝ, Measurable w0 ∧ MemLp w0 4 volume ∧ gagliardoEnergyENN Set.univ w0 < ⊤ ∧
        ∀ᵐ x ∂(volume.restrict Ω), w0 x = -(0 : ℝ) := by
      refine ⟨fun _ => 0, measurable_const, MemLp.zero, ?_, Eventually.of_forall fun _ => by simp⟩
      unfold gagliardoEnergyENN
      simp
    obtain ⟨vΩ, hv_m, hv_lp, hv_gag, hv_eq, hv_min, hK_pos, _, hcs⟩ :=
      HdotHalf.door2c_thm_2a_and_5a_real D Ω (fun _ => 0) hne_cap hne_0 hΩ_pos
    refine ⟨vΩ, hv_m, hv_lp, hv_gag, hv_eq, hv_min, hK_pos, ?_, ?_⟩
    · intro p hp_int hp_le
      have hconst : IntegrableOn (fun _ : R2 => σ0) Ω volume := integrableOn_const hΩ_fin
      have hmono := setIntegral_mono_on hp_int.neg hconst hΩ_meas hp_le
      simp only [Pi.neg_apply, integral_neg, setIntegral_const, smul_eq_mul, Measure.real] at hmono
      linarith
    · intro u hum hulp hugag
      have hcs_u := hcs u hum hulp hugag
      refine ⟨hcs_u, ?_⟩
      intro h φ d hφ_int hφ_lb hPi_le
      have hconst : IntegrableOn (fun _ : R2 => -w) Ω volume := integrableOn_const hΩ_fin
      have hint_ge : -w * (volume Ω).toReal ≤ ∫ x in Ω, φ (u x + h x - d) := by
        have hmono := setIntegral_mono_on hconst hφ_int hΩ_meas (fun x _ => hφ_lb (u x + h x - d))
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hmono
        exact hmono
      have hU_le : U_el E_star u ≤ w * (volume Ω).toReal := by linarith
      refine ⟨hU_le, le_trans hcs_u (Real.sqrt_le_sqrt ?_)⟩
      nlinarith
  · intro a ha
    have h0_int : Integrable (fun q : R2 × R2 => ((0 : ℝ) - 0) ^ 2 / ‖q.1 - q.2‖ ^ 3) (volume.prod volume) := by simp
    have hbase := theorem_5a_envelope_real (Ω := ∅) (p := fun _ => 0) (u := fun _ => 0) (v := fun _ => 0)
      hE hw hσ MeasurableSet.empty (by simp) (by simp) (by intro _ hx; exact hx.elim)
      measurable_const measurable_const h0_int h0_int
    exact ⟨hbase.2.2.1 a ha, hbase.2.2.2 a ha⟩
  · intro r1 r2 d φ hr1 hr2 h1 h2 h3 h4 h5
    exact theorem_5b_dmt_ellipsoid hr1 hr2 h1 h2 h3 h4 h5
  · intro d α ε hε hε1 φ u h p bound hp hhom hφd hm hint hm' hb hdom hstat
    exact theorem_5b_all_tabor_virial_hom hε hε1 hp hhom hφd hm hint hm' hb hdom hstat

/-! ## Theorem 6 — 21-Constant Anisotropic Half-Spaces, Polar Convexity, and Finite-Thickness Rigidly Backed Layers (`thm:aniso_layer`) -/

theorem thm_6a_6b_aniso_and_finite_layer {E_star κ H d ε : ℝ}
    (hE : 0 < E_star) (hκ : 1 ≤ κ) (hH : 0 < H) (hε : 0 < ε)
    (BL : BarnettLotheAnisoData)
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
    (∀ lam : ℝ, 0 < lam →
      U_el_aniso BL.γ (fourierTransform2D (dilate lam u)) = lam⁻¹ * U_el_aniso BL.γ (fourierTransform2D u)) ∧
    (IsLocalMin (fun lam : ℝ => U_el_aniso BL.γ (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 →
      U_el_aniso BL.γ (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d) ∧
    (Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖fourierTransform2D u q‖ ^ 2) →
      Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / BL.γ q) * ‖fourierTransform2D u q‖ ^ 2) →
      U_el_fourier (2 / BL.γ_max) (fourierTransform2D u) ≤ U_el_aniso BL.γ (fourierTransform2D u)) ∧
    (∀ (f : ℝ → ℝ) (r0 θ0 f' f'' : ℝ), 0 < r0 →
      (∀ᶠ θ in 𝓝 θ0, HasDerivAt f (deriv f θ) θ) → deriv f θ0 = f' → HasDerivAt (deriv f) f'' θ0 →
      let g : ℝ → ℝ := fun t => Real.sqrt (r0 ^ 2 + t ^ 2) * f (θ0 + Real.arctan (t / r0))
      HasDerivAt g f' 0 ∧ HasDerivAt (deriv g) ((f'' + f θ0) / r0) 0 ∧
        (0 ≤ (f'' + f θ0) / r0 ↔ 0 ≤ f'' + f θ0)) ∧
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
  ⟨fun lam hlam => by rw [fourierTransform2D_dilate u hlam]; exact U_el_aniso_dilate BL.γ_hom0 (fourierTransform2D u) hlam,
   fun hloc => theorem_6a_aniso_virial_fourier BL.γ_hom0 hε hp h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc,
   fun hint_iso hint_aniso => U_el_aniso_ge_isotropic BL.γ_pos BL.γ_le (fourierTransform2D u) hint_iso hint_aniso,
   fun _ _ _ _ _ hr0 hf1 hf' hf2 => door1_thm_6a_polar_convexity_deriv2 hr0 hf1 hf' hf2,
   fun hint_half hloc => theorem_6b_fric_layer_virial (le_of_lt hE) hH hε hu_meas hint_half hp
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
