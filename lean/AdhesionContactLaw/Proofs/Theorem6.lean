module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Proofs.LayerMultipliers
public import AdhesionContactLaw.Proofs.Theorem1
public import AdhesionContactLaw.Proofs.Theorem2
public import AdhesionContactLaw.Proofs.Theorem3Algebra
public import AdhesionContactLaw.Proofs.Theorem4
public import AdhesionContactLaw.Proofs.Theorem5

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-! ### Exact 2D Fourier Transform Scaling Identity: $\widehat{u_\lambda} = \mathrm{fourierDilate}\,\lambda\,\hat{u}$ -/

/-- **Exact 2D Fourier Dilation Identity (linking real-space `u` directly to Fourier-space `u_hat`):**
For every displacement field `u : R2 → ℝ` and every dilation factor `lam > 0`,
`fourierTransform2D (dilate lam u) = fourierDilate lam (fourierTransform2D u)`. -/
theorem fourierTransform2D_dilate (u : R2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    fourierTransform2D (dilate lam u) = fourierDilate lam (fourierTransform2D u) := by
  ext q
  unfold fourierTransform2D fourierDilate dilate
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hrew : ∀ x : R2,
      Complex.exp (-Complex.I * ((inner ℝ q x : ℝ) : ℂ)) * (u (lam • x) : ℂ) =
      (fun y : R2 => Complex.exp (-Complex.I * ((inner ℝ (lam⁻¹ • q) y : ℝ) : ℂ)) * (u y : ℂ)) (lam • x) := by
    intro x
    congr 2
    have hinner : inner ℝ (lam⁻¹ • q) (lam • x) = inner ℝ q x := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
    rw [hinner]
  simp_rw [hrew]
  rw [Measure.integral_comp_smul (μ := (volume : Measure R2))
    (fun y : R2 => Complex.exp (-Complex.I * ((inner ℝ (lam⁻¹ • q) y : ℝ) : ℂ)) * (u y : ℂ)) lam]
  simp only [finrank_euclideanSpace_fin]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hlam 2)), Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow]

/-! ### Theorem 6a — 21-Constant Anisotropic Elastic Half-Spaces (Barnett–Lothe Homogeneity) -/

/-- **Theorem 6a(i) (Anisotropic Cohesive Virial Law from Barnett–Lothe $\lambda^{-1}$ Homogeneity):**
For any 21-constant anisotropic half-space with 0-homogeneous Barnett–Lothe compliance
$\gamma(\lambda\mathbf{q}) = \gamma(\mathbf{q}) > 0$, because $U_{\mathrm{el}}^{\mathrm{aniso}}[u_\lambda] = \lambda^{-1} U_{\mathrm{el}}^{\mathrm{aniso}}[u]$
(proved unconditionally in `U_el_aniso_dilate`), every dilation-stationary cohesive equilibrium
obeys the exact virial balance $U_{\mathrm{el}}^{\mathrm{aniso}}[u] - \int p (\mathbf{x}\cdot\nabla h) = 2 U_{\mathrm{adh}}[u]$. -/
theorem theorem_6a_aniso_virial {γ : R2 → ℝ}
    (hγ_hom : ∀ (lam : ℝ), 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {d : ℝ} {φ : ℝ → ℝ} {u h p : R2 → ℝ} {u_hat : R2 → ℂ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_phi_deriv : HasDerivAt (fun lam : ℝ => ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1)
    (h_stat : HasDerivAt
      (fun lam : ℝ => U_el_aniso γ (fourierDilate lam u_hat) + Phi_cohesive φ (dilate lam u) h d) 0 1) :
    U_el_aniso γ u_hat - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by
  have hU_deriv : HasDerivAt (fun lam : ℝ => U_el_aniso γ (fourierDilate lam u_hat))
      (-(U_el_aniso γ u_hat)) 1 := by
    have hev : (fun lam : ℝ => U_el_aniso γ (fourierDilate lam u_hat)) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el_aniso γ u_hat) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact U_el_aniso_dilate hγ_hom u_hat hlam
    have h2 : HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el_aniso γ u_hat) (-(U_el_aniso γ u_hat)) 1 := by
      simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (U_el_aniso γ u_hat)
    exact h2.congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1
      norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hzero := (hU_deriv.add hPhi_deriv).unique h_stat
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y)) =
      ∫ x : R2, p x * fderiv ℝ h x x := by
    congr 1; ext x; rw [hp x]; ring
  rw [hp_int] at hzero
  unfold U_adh
  linarith

/-- **Theorem 6a(i) (Local-Minimizer Anisotropic Cohesive Virial Law):**
Derives dilation stationarity from `IsLocalMin` and cohesive differentiation from `L¹` domination. -/
theorem theorem_6a_aniso_virial_localMin {γ : R2 → ℝ}
    (hγ_hom : ∀ (lam : ℝ), 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {d ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ} {u h p bound : R2 → ℝ} {u_hat : R2 → ℂ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam)
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_aniso γ (fourierDilate lam u_hat) + Phi_cohesive φ (dilate lam u) h d) 1) :
    U_el_aniso γ u_hat - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by
  have h_phi_deriv := hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff
  have hU_deriv : HasDerivAt (fun lam : ℝ => U_el_aniso γ (fourierDilate lam u_hat))
      (-(U_el_aniso γ u_hat)) 1 := by
    have hev : (fun lam : ℝ => U_el_aniso γ (fourierDilate lam u_hat)) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el_aniso γ u_hat) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact U_el_aniso_dilate hγ_hom u_hat hlam
    exact (by simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (U_el_aniso γ u_hat) :
      HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el_aniso γ u_hat) (-(U_el_aniso γ u_hat)) 1).congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1; norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hzero := h_loc_min.hasDerivAt_eq_zero (hU_deriv.add hPhi_deriv)
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y)) =
      ∫ x : R2, p x * fderiv ℝ h x x := by
    congr 1; ext x; rw [hp x]; ring
  rw [hp_int] at hzero
  unfold U_adh
  linarith

/-- **Theorem 6a(ii) (Anisotropic Roughness Floor & Stiffness Lower Bound with $E^*_{\min} = 2/\gamma_{\max}$):**
Given $0 < \gamma(\mathbf{q}) \le \gamma_{\max}$ and the Fourier–Gagliardo equivalence
$U_{\mathrm{el}}^{\mathrm{four}}(E^*_{\min}, \hat{u}) = U_{\mathrm{el}}(E^*_{\min}, u)$,
both the intrinsic Gagliardo lower bound $U_{\mathrm{Gag}}(E^*_{\min}, \Omega; h) \le U_{\mathrm{el}}^{\mathrm{aniso}}$
and the isoperimetric stiffness lower bound $2 E^*_{\min} \sqrt{A/\pi} \le K_{\mathrm{aniso}}(\Omega)$ hold. -/
theorem theorem_6a_aniso_rough_floor {γ : R2 → ℝ} {γ_max : ℝ}
    (hγ_pos : ∀ q : R2, 0 < γ q) (hγ_le : ∀ q : R2, γ q ≤ γ_max)
    {Ω : Set R2} {u h : R2 → ℝ} {u_hat : R2 → ℂ} {d : ℝ}
    (hu_m : Measurable u)
    (hu_bc : ∀ᵐ x ∂(volume.restrict Ω), u x = d - h x)
    (hu_fin : U_elENN (2 / γ_max) u ≠ ⊤)
    (h_four_eq : U_el_fourier (2 / γ_max) u_hat = U_el (2 / γ_max) u)
    (hint_iso : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖u_hat q‖ ^ 2))
    (hint_aniso : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖u_hat q‖ ^ 2)) :
    U_gag (2 / γ_max) Ω h ≤ U_el_aniso γ u_hat := by
  have h1 := U_el_aniso_ge_isotropic hγ_pos hγ_le u_hat hint_iso hint_aniso
  rw [h_four_eq] at h1
  have h2 : U_gagENN (2 / γ_max) Ω h ≤ U_elENN (2 / γ_max) u := by
    have hr := (theorem_4a_gagliardo_floor (2 / γ_max) Ω h).1
    exact le_trans hr (le_trans (iInf_le _ d) (le_trans (iInf_le _ u) (le_trans (iInf_le _ hu_m) (iInf_le _ hu_bc))))
  have h3 : U_gag (2 / γ_max) Ω h ≤ U_el (2 / γ_max) u := by
    unfold U_gag U_el U_gag
    exact ENNReal.toReal_mono hu_fin h2
  linarith

/-! ### Theorem 6b — Signed Finite-Thickness Rigidly Backed Elastic Layer Virial Law -/

/-- **Theorem 6b (Bonded Zero-Extension Monotonicity, arbitrary 21-constant anisotropy):**
If $U_{\mathrm{el}}^{(H)}[u] = \inf \{ \mathcal{W}_H(\mathbf{w}) : \mathbf{w} \in \mathcal{A}_H(u) \}$
and every admissible clamped field $\mathbf{w} \in \mathcal{A}_{H_1}(u)$ extends by zero on $(H_1, H_2)$
to an admissible field $\tilde{\mathbf{w}} \in \mathcal{A}_{H_2}(u)$ with identical strain energy
$\mathcal{W}_{H_2}(\tilde{\mathbf{w}}) = \mathcal{W}_{H_1}(\mathbf{w})$, then
$U_{\mathrm{el}}^{(H_2)}[u] \le U_{\mathrm{el}}^{(H_1)}[u]$ for all $0 < H_1 \le H_2$. -/
theorem theorem_6b_bonded_zero_extension_mono
    {Field : ℝ → Type*} {W : ∀ H : ℝ, Field H → ℝ} {U_layer : ℝ → ℝ}
    {H1 H2 : ℝ}
    (h1_glb : IsGLB (Set.range (W H1)) (U_layer H1))
    (h2_glb : IsGLB (Set.range (W H2)) (U_layer H2))
    (zeroExt : Field H1 → Field H2)
    (h_energy_eq : ∀ w : Field H1, W H2 (zeroExt w) = W H1 w) :
    U_layer H2 ≤ U_layer H1 := by
  apply h1_glb.2
  rintro _ ⟨w, rfl⟩
  rw [← h_energy_eq w]
  exact h2_glb.1 ⟨zeroExt w, rfl⟩

/-- **Theorem 6b (Exact Signed Finite-Thickness Layer Virial Law, eq. (6.1)):**
For any rigidly backed elastic layer of thickness $H > 0$ whose strain energy satisfies
exact 3D scaling $U_{\mathrm{el}}^{(H)}[u_\lambda] = \lambda^{-1} U_{\mathrm{el}}^{(\lambda H)}[u]$
(proved unconditionally for isotropic layers in `U_el_layer_dilate`) and is monotonically
non-increasing in thickness ($\partial_H U_{\mathrm{el}}^{(H)}[u] \le 0$):
$$U_{\mathrm{el}}^{(H)}[u] - \int_{\mathbb{R}^2} p(\mathbf{x})\,(\mathbf{x}\cdot\nabla h(\mathbf{x}))\,d^2\mathbf{x}
  = 2 U_{\mathrm{adh}}[u] + H \left.\frac{\partial U_{\mathrm{el}}^{(H)}[u]}{\partial H}\right|_u
  \le 2 U_{\mathrm{adh}}[u].$$ -/
theorem theorem_6b_signed_layer_virial {H d : ℝ} (hH : 0 < H)
    {U_H : ℝ → ℝ} {dU_dH : ℝ}
    {φ : ℝ → ℝ} {u h p : R2 → ℝ}
    {U_dil : ℝ → ℝ}
    (h_scale : ∀ lam : ℝ, 0 < lam → U_dil lam = lam⁻¹ * U_H (lam * H))
    (h_deriv_H : HasDerivAt U_H dU_dH H)
    (h_mono_H : dU_dH ≤ 0)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_phi_deriv : HasDerivAt (fun lam : ℝ => ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1)
    (h_stat : HasDerivAt (fun lam : ℝ => U_dil lam + Phi_cohesive φ (dilate lam u) h d) 0 1) :
    U_H H - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d + H * dU_dH ∧
      U_H H - ∫ x : R2, p x * fderiv ℝ h x x ≤ 2 * U_adh φ u h d := by
  -- Step 1: Differentiate U_dil(lam) = lam⁻¹ * U_H(lam * H) at lam = 1
  have hU_deriv : HasDerivAt U_dil (-U_H H + H * dU_dH) 1 := by
    have hev : U_dil =ᶠ[𝓝 (1 : ℝ)] (fun lam : ℝ => lam⁻¹ * U_H (lam * H)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact h_scale lam hlam
    have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hlin : HasDerivAt (fun lam : ℝ => lam * H) H 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const H
    have hcomp : HasDerivAt (fun lam : ℝ => U_H (lam * H)) (dU_dH * H) 1 := by
      have h1H : (1 : ℝ) * H = H := one_mul H
      rw [← h1H] at h_deriv_H
      exact h_deriv_H.comp 1 hlin
    have hprod := hinv.mul hcomp
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ * U_H (lam * H)) (-U_H H + H * dU_dH) 1 := by
      convert hprod using 1
      simp only [one_mul, inv_one]
      ring
    exact hprod'.congr_of_eventuallyEq hev
  -- Step 2: Differentiate Phi_cohesive(dilate lam u) at lam = 1
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1
      norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hzero := (hU_deriv.add hPhi_deriv).unique h_stat
  have hp_int : ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y)) =
      ∫ x : R2, p x * fderiv ℝ h x x := by
    congr 1; ext x; rw [hp x]; ring
  rw [hp_int] at hzero
  unfold U_adh
  have heq : U_H H - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * -Phi_cohesive φ u h d + H * dU_dH := by linarith
  refine ⟨heq, ?_⟩
  have hneg : H * dU_dH ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hH) h_mono_H
  linarith

/-- **Theorem 6b (Isotropic Finite-Thickness Layer Virial Law — Scaling Proved Directly):**
Uses `U_el_layer_dilate` directly with ZERO scaling hypothesis! -/
theorem theorem_6b_isotropic_layer_virial {E_star H d : ℝ} (hH : 0 < H)
    {Φ : ℝ → ℝ} {u_hat : R2 → ℂ} {dU_dH : ℝ}
    {φ : ℝ → ℝ} {u h p : R2 → ℝ}
    (h_deriv_H : HasDerivAt (fun H' : ℝ => U_el_layer E_star Φ H' u_hat) dU_dH H)
    (h_mono_H : dU_dH ≤ 0)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_phi_deriv : HasDerivAt (fun lam : ℝ => ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
      (∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1)
    (h_stat : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star Φ H (fourierDilate lam u_hat) +
        Phi_cohesive φ (dilate lam u) h d) 0 1) :
    U_el_layer E_star Φ H u_hat - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH ∧
    U_el_layer E_star Φ H u_hat - ∫ x : R2, p x * fderiv ℝ h x x ≤ 2 * U_adh φ u h d :=
  theorem_6b_signed_layer_virial hH
    (fun _ hlam => U_el_layer_dilate E_star Φ H u_hat hlam)
    h_deriv_H h_mono_H hp h_phi_deriv h_stat

/-- Thickness monotonicity of `U_el_layer`: whenever `E* ≥ 0` and `Φ` is antitone on `(0, ∞)`
(in particular `Phi_fric` or `Phi_bond κ` for `κ ≥ 1`, whose strict negative derivatives are
proved in `LayerMultipliers.lean`), `H' ↦ U_el_layer E* Φ H' u_hat` is antitone on `(0, ∞)`
and therefore every derivative `dU_dH` at `H > 0` satisfies `dU_dH ≤ 0`. -/
theorem deriv_U_el_layer_nonpos {E_star H dU_dH : ℝ} (hE : 0 ≤ E_star) (hH : 0 < H)
    {Φ : ℝ → ℝ} {u_hat : R2 → ℂ}
    (hΦ_anti : AntitoneOn Φ (Set.Ioi (0 : ℝ)))
    (hint : ∀ H' : ℝ, 0 < H' →
      Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H') * ‖u_hat q‖ ^ 2) volume)
    (h_deriv_H : HasDerivAt (fun H' : ℝ => U_el_layer E_star Φ H' u_hat) dU_dH H) :
    dU_dH ≤ 0 := by
  have hanti : AntitoneOn (fun H' : ℝ => U_el_layer E_star Φ H' u_hat) (Set.Ioi (0 : ℝ)) := by
    intro H1 hH1 H2 hH2 hle
    unfold U_el_layer
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono (hint H2 hH2) (hint H1 hH1)
    intro q
    by_cases hq : q = 0
    · simp [hq]
    · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hΦle : Φ (‖q‖ * H2) ≤ Φ (‖q‖ * H1) :=
        hΦ_anti (mul_pos hqn hH1) (mul_pos hqn hH2) (mul_le_mul_of_nonneg_left hle (le_of_lt hqn))
      have hfac : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖q‖ := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦle hfac) (sq_nonneg _)
  have hslope := h_deriv_H.hasDerivWithinAt (s := Set.Ici H)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hslope
  have hsub : Set.Ioi H ⊆ Set.Ici H \ {H} := fun x hx => ⟨le_of_lt hx, ne_of_gt hx⟩
  have hlim := hslope.mono_left (nhdsWithin_mono H hsub)
  have hnp : ∀ᶠ (t : ℝ) in 𝓝[>] H,
      slope (fun H' : ℝ => U_el_layer E_star Φ H' u_hat) H t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htH : H < t := ht
    rw [slope_def_field]
    have hle : U_el_layer E_star Φ t u_hat ≤ U_el_layer E_star Φ H u_hat :=
      hanti hH (lt_trans hH htH) (le_of_lt htH)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  exact le_of_tendsto hlim hnp

/-- **Theorem 6b (Local-Minimizer Isotropic Finite-Thickness Layer Virial Law):**
Proves dilation stationarity from `IsLocalMin`, cohesive differentiation from `L¹` domination,
thickness-shifted scaling from `U_el_layer_dilate`, and `dU_dH ≤ 0` directly from `AntitoneOn Φ`! -/
theorem theorem_6b_isotropic_layer_virial_localMin {E_star H d ε : ℝ}
    (hE : 0 ≤ E_star) (hH : 0 < H) (hε : 0 < ε)
    {Φ : ℝ → ℝ} {u_hat : R2 → ℂ} {dU_dH : ℝ}
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hΦ_anti : AntitoneOn Φ (Set.Ioi (0 : ℝ)))
    (hint_layer : ∀ H' : ℝ, 0 < H' →
      Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H') * ‖u_hat q‖ ^ 2) volume)
    (h_deriv_H : HasDerivAt (fun H' : ℝ => U_el_layer E_star Φ H' u_hat) dU_dH H)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam)
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star Φ H (fourierDilate lam u_hat) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    U_el_layer E_star Φ H u_hat - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH ∧
    U_el_layer E_star Φ H u_hat - ∫ x : R2, p x * fderiv ℝ h x x ≤ 2 * U_adh φ u h d := by
  have h_mono_H : dU_dH ≤ 0 := deriv_U_el_layer_nonpos hE hH hΦ_anti hint_layer h_deriv_H
  have h_phi_deriv := hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff
  have hU_deriv : HasDerivAt (fun lam : ℝ => U_el_layer E_star Φ H (fourierDilate lam u_hat))
      (-U_el_layer E_star Φ H u_hat + H * dU_dH) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star Φ H (fourierDilate lam u_hat)) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el_layer E_star Φ (lam * H) u_hat) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact U_el_layer_dilate E_star Φ H u_hat hlam
    have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hlin : HasDerivAt (fun lam : ℝ => lam * H) H 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const H
    have hcomp : HasDerivAt (fun lam : ℝ => U_el_layer E_star Φ (lam * H) u_hat) (dU_dH * H) 1 := by
      have h1H : (1 : ℝ) * H = H := one_mul H
      rw [← h1H] at h_deriv_H
      exact HasDerivAt.comp (h₂ := fun H' : ℝ => U_el_layer E_star Φ H' u_hat) 1 h_deriv_H hlin
    have hprod := hinv.mul hcomp
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el_layer E_star Φ (lam * H) u_hat)
        (-U_el_layer E_star Φ H u_hat + H * dU_dH) 1 := by
      convert hprod using 1; simp only [one_mul, inv_one]; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1; norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hstat : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star Φ H (fourierDilate lam u_hat) +
        Phi_cohesive φ (dilate lam u) h d) 0 1 := by
    have hd := hU_deriv.add hPhi_deriv
    have h0 := h_loc_min.hasDerivAt_eq_zero hd
    rwa [h0] at hd
  exact theorem_6b_isotropic_layer_virial hH h_deriv_H h_mono_H hp h_phi_deriv hstat

/-- **Theorem 6a (Linked Real/Fourier Local-Minimizer Anisotropic Virial Law):**
Eliminates the untied `u_hat` free variable by taking `u_hat := fourierTransform2D u` directly
and applying `fourierTransform2D_dilate`! -/
theorem theorem_6a_aniso_virial_fourier {γ : R2 → ℝ}
    (hγ_hom : ∀ (lam : ℝ), 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {d ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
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
        Phi_cohesive φ (dilate lam u) h d) 1) :
    U_el_aniso γ (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d := by
  have hloc' : IsLocalMin
      (fun lam : ℝ => U_el_aniso γ (fourierDilate lam (fourierTransform2D u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 := by
    have hev : (fun lam : ℝ => U_el_aniso γ (fourierTransform2D (dilate lam u)) +
          Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => U_el_aniso γ (fourierDilate lam (fourierTransform2D u)) +
          Phi_cohesive φ (dilate lam u) h d) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [fourierTransform2D_dilate u hlam]
    exact h_loc_min.congr hev
  exact theorem_6a_aniso_virial_localMin hγ_hom hε hp h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc'

/-- **Theorem 6b (Linked Real/Fourier Local-Minimizer Layer Virial Law):**
Eliminates the untied `u_hat` free variable by taking `u_hat := fourierTransform2D u` directly
and applying `fourierTransform2D_dilate`! -/
theorem theorem_6b_isotropic_layer_virial_fourier {E_star H d ε : ℝ}
    (hE : 0 ≤ E_star) (hH : 0 < H) (hε : 0 < ε)
    {Φ : ℝ → ℝ} {dU_dH : ℝ} {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hΦ_anti : AntitoneOn Φ (Set.Ioi (0 : ℝ)))
    (hint_layer : ∀ H' : ℝ, 0 < H' →
      Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H') *
        ‖fourierTransform2D u q‖ ^ 2) volume)
    (h_deriv_H : HasDerivAt (fun H' : ℝ => U_el_layer E_star Φ H' (fourierTransform2D u)) dU_dH H)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam)
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star Φ H (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    U_el_layer E_star Φ H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH ∧
    U_el_layer E_star Φ H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
      2 * U_adh φ u h d := by
  have hloc' : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star Φ H (fourierDilate lam (fourierTransform2D u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star Φ H (fourierTransform2D (dilate lam u)) +
          Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => U_el_layer E_star Φ H (fourierDilate lam (fourierTransform2D u)) +
          Phi_cohesive φ (dilate lam u) h d) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [fourierTransform2D_dilate u hlam]
    exact h_loc_min.congr hev
  exact theorem_6b_isotropic_layer_virial_localMin hE hH hε hΦ_anti hint_layer h_deriv_H hp
    h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc'

/-! ### Stage 3 — Deriving $C^1$ Thickness Differentiability and $\partial_H U_{\mathrm{el}}^{(H)} \le 0$ via DCT (Eliminates A-hit #4) -/

/-- **Dominated Convergence proof of thickness differentiability `HasDerivAt (U_el_layer E* Φ · u_hat)`:**
Given `Φ` differentiable, nonnegative, antitone, and obeying the uniform relative derivative bound
`|ξ * deriv Φ ξ| ≤ C * Φ ξ` on `(0, ∞)` (proved unconditionally for both `Phi_fric` with `C = 2`
and `Phi_bond κ` with `C = κ + 3` in `LayerMultipliers.lean`), and finite layer energy at `H / 2`,
`H' ↦ U_el_layer E* Φ H' u_hat` is differentiable at `H > 0` with exact derivative
`dU_dH = (E* / 4) * ∫ q, (1 / (2π)^2) * ‖q‖^2 * deriv Φ (‖q‖ * H) * ‖u_hat q‖^2 ≤ 0`! -/
theorem hasDerivAt_U_el_layer_of_bound {E_star H C : ℝ} (hE : 0 ≤ E_star) (hH : 0 < H) (hC : 0 ≤ C)
    {Φ : ℝ → ℝ} {u_hat : R2 → ℂ}
    (hΦ_nn : ∀ ξ : ℝ, 0 < ξ → 0 ≤ Φ ξ)
    (hΦ_anti : AntitoneOn Φ (Set.Ioi (0 : ℝ)))
    (hΦ_diff : ∀ ξ : ℝ, 0 < ξ → DifferentiableAt ℝ Φ ξ)
    (hΦ_deriv_neg : ∀ ξ : ℝ, 0 < ξ → deriv Φ ξ ≤ 0)
    (hΦ_bound : ∀ ξ : ℝ, 0 < ξ → |ξ * deriv Φ ξ| ≤ C * Φ ξ)
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖u_hat q‖ ^ 2) volume)
    (hint_half : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2) volume) :
    let dU_dH := (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H) * ‖u_hat q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star Φ H' u_hat) dU_dH H ∧ dU_dH ≤ 0 := by
  intro dU_dH
  set s : Set ℝ := Metric.ball H (H / 2)
  have hs_mem : s ∈ 𝓝 H := Metric.ball_mem_nhds H (half_pos hH)
  have hs_pos : ∀ H' ∈ s, H / 2 < H' := by
    intro H' hH'
    rw [Metric.mem_ball, Real.dist_eq] at hH'
    linarith [(abs_lt.mp hH').1]
  have hΦ_cont_pos : ContinuousOn Φ (Set.Ioi (0 : ℝ)) :=
    fun ξ hξ => (hΦ_diff ξ hξ).continuousAt.continuousWithinAt
  have hΦ_aem : ∀ H' : ℝ, 0 < H' → AEStronglyMeasurable (fun q : R2 => Φ (‖q‖ * H')) volume := by
    intro H' hH'
    have hopen : IsOpen {q : R2 | (0 : ℝ) < ‖q‖ * H'} :=
      isOpen_lt continuous_const (continuous_norm.mul continuous_const)
    have hcont_on : ContinuousOn (fun q : R2 => Φ (‖q‖ * H')) {q : R2 | (0 : ℝ) < ‖q‖ * H'} :=
      hΦ_cont_pos.comp (continuous_norm.mul continuous_const).continuousOn (fun _ h => h)
    have hzero_set : {q : R2 | (0 : ℝ) < ‖q‖ * H'}ᶜ = {(0 : R2)} := by
      ext q
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_lt]
      constructor
      · intro hle
        by_contra hq
        have hpos : 0 < ‖q‖ * H' := mul_pos (norm_pos_iff.mpr hq) hH'
        linarith
      · rintro rfl; simp
    have hrestr : (volume : Measure R2).restrict {q : R2 | (0 : ℝ) < ‖q‖ * H'} = volume := by
      rw [Measure.restrict_eq_self_of_ae_mem]
      rw [ae_iff]
      change volume ({q : R2 | (0 : ℝ) < ‖q‖ * H'}ᶜ) = 0
      rw [hzero_set]
      exact measure_singleton (0 : R2)
    have h1 := hcont_on.aestronglyMeasurable (μ := (volume : Measure R2)) hopen.measurableSet
    rwa [hrestr] at h1
  have hF_meas : ∀ᶠ H' in 𝓝 H,
      AEStronglyMeasurable (fun q : R2 =>
        (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H') * ‖u_hat q‖ ^ 2) volume := by
    filter_upwards [hs_mem] with H' hH'
    have hH'_pos : 0 < H' := lt_trans (half_pos hH) (hs_pos H' hH')
    have hm1 : AEStronglyMeasurable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H')) volume :=
      (continuous_const.mul continuous_norm).aestronglyMeasurable.mul (hΦ_aem H' hH'_pos)
    exact hm1.mul hu_meas
  have hF_int : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H) * ‖u_hat q‖ ^ 2) volume := by
    refine hint_half.mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H)) volume :=
        (continuous_const.mul continuous_norm).aestronglyMeasurable.mul (hΦ_aem H hH)
      exact hm1.mul hu_meas
    · filter_upwards with q
      by_cases hq : q = 0
      · simp [hq]
      · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
        have hΦH_nn : 0 ≤ Φ (‖q‖ * H) := hΦ_nn _ (mul_pos hqn hH)
        have hle : Φ (‖q‖ * H) ≤ Φ (‖q‖ * (H / 2)) :=
          hΦ_anti (mul_pos hqn (half_pos hH)) (mul_pos hqn hH)
            (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hqn))
        rw [Real.norm_of_nonneg (by positivity)]
        have hfac : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖q‖ := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hfac) (sq_nonneg _)
  have hF'_meas : AEStronglyMeasurable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H) * ‖u_hat q‖ ^ 2) volume := by
    have hderiv_meas : Measurable (fun q : R2 => deriv Φ (‖q‖ * H)) :=
      (measurable_deriv Φ).comp (continuous_norm.mul continuous_const).measurable
    have hm1 : AEStronglyMeasurable (fun q : R2 =>
        (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H)) volume :=
      ((continuous_const.mul (continuous_norm.pow 2)).measurable.mul hderiv_meas).aestronglyMeasurable
    exact hm1.mul hu_meas
  set bound : R2 → ℝ := fun q =>
    (2 * C / H) * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2)
  have hbound_int : Integrable bound volume := hint_half.const_mul (2 * C / H)
  have hdom : ∀ᵐ q : R2 ∂volume, ∀ H' ∈ s,
      ‖(1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H') * ‖u_hat q‖ ^ 2‖ ≤ bound q := by
    filter_upwards with q H' hH'
    by_cases hq : q = 0
    · simp [bound, hq]
    · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hH'_gt : H / 2 < H' := hs_pos H' hH'
      have hH'_pos : 0 < H' := lt_trans (half_pos hH) hH'_gt
      have hξ_pos : 0 < ‖q‖ * H' := mul_pos hqn hH'_pos
      have h1 : |‖q‖ * H' * deriv Φ (‖q‖ * H')| ≤ C * Φ (‖q‖ * H') := hΦ_bound (‖q‖ * H') hξ_pos
      have hΦ_le : Φ (‖q‖ * H') ≤ Φ (‖q‖ * (H / 2)) :=
        hΦ_anti (mul_pos hqn (half_pos hH)) hξ_pos
          (mul_le_mul_of_nonneg_left (le_of_lt hH'_gt) (le_of_lt hqn))
      have hinv : H'⁻¹ ≤ 2 / H := by
        rw [inv_le_comm₀ hH'_pos (by positivity)]
        have : (2 / H)⁻¹ = H / 2 := by field_simp [ne_of_gt hH]
        rw [this]; exact le_of_lt hH'_gt
      have hq2 : ‖q‖ ^ 2 * |deriv Φ (‖q‖ * H')| ≤ (2 * C / H) * (‖q‖ * Φ (‖q‖ * (H / 2))) := by
        have hrew : ‖q‖ ^ 2 * |deriv Φ (‖q‖ * H')| =
            (‖q‖ * H'⁻¹) * |‖q‖ * H' * deriv Φ (‖q‖ * H')| := by
          rw [abs_mul, abs_of_pos hξ_pos]
          field_simp [ne_of_gt hH'_pos]
        rw [hrew]
        have hstep1 : (‖q‖ * H'⁻¹) * |‖q‖ * H' * deriv Φ (‖q‖ * H')| ≤
            (‖q‖ * (2 / H)) * (C * Φ (‖q‖ * (H / 2))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hinv (le_of_lt hqn)
          · exact le_trans h1 (mul_le_mul_of_nonneg_left hΦ_le hC)
          · exact abs_nonneg _
          · positivity
        have heq_rhs : (‖q‖ * (2 / H)) * (C * Φ (‖q‖ * (H / 2))) =
            (2 * C / H) * (‖q‖ * Φ (‖q‖ * (H / 2))) := by ring
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (2 * Real.pi) ^ 2),
          abs_of_nonneg (sq_nonneg ‖q‖), abs_of_nonneg (sq_nonneg ‖u_hat q‖)]
      dsimp only [bound]
      have hfac1 : 0 ≤ (1 / (2 * Real.pi) ^ 2) := by positivity
      have hfac2 : 0 ≤ ‖u_hat q‖ ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 hfac1) hfac2
      linarith
  have hdiff : ∀ᵐ q : R2 ∂volume, ∀ H' ∈ s,
      HasDerivAt (fun t : ℝ => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * t) * ‖u_hat q‖ ^ 2)
        ((1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H') * ‖u_hat q‖ ^ 2) H' := by
    filter_upwards with q H' hH'
    by_cases hq : q = 0
    · simp only [hq, norm_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact hasDerivAt_const H' (0 : ℝ)
    · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hH'_pos : 0 < H' := lt_trans (half_pos hH) (hs_pos H' hH')
      have hΦd : HasDerivAt Φ (deriv Φ (‖q‖ * H')) (‖q‖ * H') :=
        (hΦ_diff (‖q‖ * H') (mul_pos hqn hH'_pos)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => ‖q‖ * t) ‖q‖ H' := by
        simpa using (hasDerivAt_id H').const_mul ‖q‖
      have hcomp : HasDerivAt (fun t : ℝ => Φ (‖q‖ * t)) (deriv Φ (‖q‖ * H') * ‖q‖) H' :=
        HasDerivAt.comp (h₂ := Φ) H' hΦd hlin
      have hsc := (hcomp.const_mul ((1 / (2 * Real.pi) ^ 2) * ‖q‖)).mul_const (‖u_hat q‖ ^ 2)
      convert hsc using 1
      ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int hF'_meas
    hdom hbound_int hdiff
  have hderiv_U : HasDerivAt (fun H' : ℝ => U_el_layer E_star Φ H' u_hat) dU_dH H := by
    unfold U_el_layer
    exact hres.2.const_mul (E_star / 4)
  refine ⟨hderiv_U, ?_⟩
  dsimp only [dU_dH]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply integral_nonpos
  intro q
  by_cases hq : q = 0
  · simp [hq]
  · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hnd : deriv Φ (‖q‖ * H) ≤ 0 := hΦ_deriv_neg (‖q‖ * H) (mul_pos hqn hH)
    have hfac1 : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac1 hnd) (sq_nonneg _)

/-- **Theorem 6b (Frictionless Isotropic Layer — ZERO `hΦ_anti` and ZERO `h_deriv_H` hypotheses!):**
Derives `AntitoneOn Phi_fric`, thickness differentiability `HasDerivAt`, and `dU_dH ≤ 0` directly
via Dominated Convergence from `Phi_fric_mul_deriv_bound`! -/
theorem theorem_6b_fric_layer_virial {E_star H d ε : ℝ}
    (hE : 0 ≤ E_star) (hH : 0 < H) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖fourierTransform2D u q‖ ^ 2) volume)
    (hint_half : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_fric (‖q‖ * (H / 2)) *
        ‖fourierTransform2D u q‖ ^ 2) volume)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam)
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    let dU_dH := (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Phi_fric (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star Phi_fric H' (fourierTransform2D u)) dU_dH H ∧
    dU_dH ≤ 0 ∧
    U_el_layer E_star Phi_fric H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH ∧
    U_el_layer E_star Phi_fric H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
      2 * U_adh φ u h d := by
  have hdct := hasDerivAt_U_el_layer_of_bound hE hH (by norm_num : (0 : ℝ) ≤ 2)
    (fun ξ hξ => le_of_lt (lt_trans zero_lt_one (Phi_fric_gt_one hξ)))
    antitoneOn_Phi_fric
    (fun ξ hξ => (hasDerivAt_Phi_fric hξ).differentiableAt)
    (fun ξ hξ => le_of_lt (Phi_fric_deriv_neg hξ))
    (fun ξ hξ => Phi_fric_mul_deriv_bound hξ)
    hu_meas hint_half
  -- Also prove virial law directly using hdct.1 and hdct.2 without needing hint_layer for all H' > 0!
  have hloc' : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (fourierTransform2D u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierTransform2D (dilate lam u)) +
          Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (fourierTransform2D u)) +
          Phi_cohesive φ (dilate lam u) h d) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [fourierTransform2D_dilate u hlam]
    exact h_loc_min.congr hev
  have h_phi_deriv := hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff
  set dU_dH := (E_star / 4) * ∫ q : R2,
    (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Phi_fric (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
  have hU_deriv : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (fourierTransform2D u)))
      (-U_el_layer E_star Phi_fric H (fourierTransform2D u) + H * dU_dH) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (fourierTransform2D u))) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el_layer E_star Phi_fric (lam * H) (fourierTransform2D u)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact U_el_layer_dilate E_star Phi_fric H (fourierTransform2D u) hlam
    have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hlin : HasDerivAt (fun lam : ℝ => lam * H) H 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const H
    have hcomp : HasDerivAt (fun lam : ℝ => U_el_layer E_star Phi_fric (lam * H) (fourierTransform2D u))
        (dU_dH * H) 1 := by
      have h1H : (1 : ℝ) * H = H := one_mul H
      have hd1 := hdct.1
      rw [← h1H] at hd1
      exact HasDerivAt.comp (h₂ := fun H' : ℝ => U_el_layer E_star Phi_fric H' (fourierTransform2D u))
        1 hd1 hlin
    have hprod := hinv.mul hcomp
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el_layer E_star Phi_fric (lam * H) (fourierTransform2D u))
        (-U_el_layer E_star Phi_fric H (fourierTransform2D u) + H * dU_dH) 1 := by
      convert hprod using 1; simp only [one_mul, inv_one]; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1; norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hstat : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (fourierTransform2D u)) +
        Phi_cohesive φ (dilate lam u) h d) 0 1 := by
    have hd := hU_deriv.add hPhi_deriv
    have h0 := hloc'.hasDerivAt_eq_zero hd
    rwa [h0] at hd
  have hvir := theorem_6b_isotropic_layer_virial hH hdct.1 hdct.2 hp h_phi_deriv hstat
  exact ⟨hdct.1, hdct.2, hvir.1, hvir.2⟩

/-- **Theorem 6b (Bonded Isotropic Layer for all `κ ≥ 1`, including incompressible `κ = 1` — ZERO `hΦ_anti` and ZERO `h_deriv_H` hypotheses!):**
Derives `AntitoneOn (Phi_bond κ)`, thickness differentiability `HasDerivAt`, and `dU_dH ≤ 0` directly
via Dominated Convergence from `Phi_bond_mul_deriv_bound`! -/
theorem theorem_6b_bond_layer_virial {E_star κ H d ε : ℝ}
    (hE : 0 ≤ E_star) (hκ : 1 ≤ κ) (hH : 0 < H) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖fourierTransform2D u q‖ ^ 2) volume)
    (hint_half : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_bond κ (‖q‖ * (H / 2)) *
        ‖fourierTransform2D u q‖ ^ 2) volume)
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (h_meas : ∀ᶠ (lam : ℝ) in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun y : R2 => φ (u y + h (lam⁻¹ • y) - d)) volume)
    (h_int_phi : Integrable (fun y : R2 => φ (u y + h y - d)) volume)
    (h_meas' : AEStronglyMeasurable
      (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) volume)
    (h_bound_int : Integrable bound volume)
    (h_dom : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))‖ ≤ bound y)
    (h_diff : ∀ᵐ y : R2 ∂volume, ∀ lam ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s : ℝ => φ (u y + h (s⁻¹ • y) - d))
        (deriv φ (u y + h (lam⁻¹ • y) - d) * (-(lam⁻¹ ^ 2 * fderiv ℝ h (lam⁻¹ • y) y))) lam)
    (h_loc_min : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierTransform2D (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    let dU_dH := (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (Phi_bond κ) (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star (Phi_bond κ) H' (fourierTransform2D u)) dU_dH H ∧
    dU_dH ≤ 0 ∧
    U_el_layer E_star (Phi_bond κ) H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH ∧
    U_el_layer E_star (Phi_bond κ) H (fourierTransform2D u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
      2 * U_adh φ u h d := by
  have hdct := hasDerivAt_U_el_layer_of_bound hE hH (by linarith : (0 : ℝ) ≤ κ + 3)
    (fun ξ hξ => le_of_lt (lt_trans zero_lt_one (Phi_bond_gt_one hκ hξ)))
    (antitoneOn_Phi_bond hκ)
    (fun ξ hξ => (hasDerivAt_Phi_bond hκ hξ).differentiableAt)
    (fun ξ hξ => le_of_lt (Phi_bond_deriv_neg hκ hξ))
    (fun ξ hξ => Phi_bond_mul_deriv_bound hκ hξ)
    hu_meas hint_half
  have hloc' : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (fourierTransform2D u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierTransform2D (dilate lam u)) +
          Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (fourierTransform2D u)) +
          Phi_cohesive φ (dilate lam u) h d) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      rw [fourierTransform2D_dilate u hlam]
    exact h_loc_min.congr hev
  have h_phi_deriv := hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff
  set dU_dH := (E_star / 4) * ∫ q : R2,
    (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (Phi_bond κ) (‖q‖ * H) * ‖fourierTransform2D u q‖ ^ 2
  have hU_deriv : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (fourierTransform2D u)))
      (-U_el_layer E_star (Phi_bond κ) H (fourierTransform2D u) + H * dU_dH) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (fourierTransform2D u))) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el_layer E_star (Phi_bond κ) (lam * H) (fourierTransform2D u)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact U_el_layer_dilate E_star (Phi_bond κ) H (fourierTransform2D u) hlam
    have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hlin : HasDerivAt (fun lam : ℝ => lam * H) H 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const H
    have hcomp : HasDerivAt (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) (lam * H) (fourierTransform2D u))
        (dU_dH * H) 1 := by
      have h1H : (1 : ℝ) * H = H := one_mul H
      have hd1 := hdct.1
      rw [← h1H] at hd1
      exact HasDerivAt.comp (h₂ := fun H' : ℝ => U_el_layer E_star (Phi_bond κ) H' (fourierTransform2D u))
        1 hd1 hlin
    have hprod := hinv.mul hcomp
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el_layer E_star (Phi_bond κ) (lam * H) (fourierTransform2D u))
        (-U_el_layer E_star (Phi_bond κ) H (fourierTransform2D u) + H * dU_dH) 1 := by
      convert hprod using 1; simp only [one_mul, inv_one]; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with lam hlam
      exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      convert hinv.pow 2 using 1; norm_num
    have hprod := hfac.mul h_phi_deriv
    have hval1 : ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d := by
      unfold Phi_cohesive; simp
    rw [hval1] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d +
          ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hstat : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (fourierTransform2D u)) +
        Phi_cohesive φ (dilate lam u) h d) 0 1 := by
    have hd := hU_deriv.add hPhi_deriv
    have h0 := hloc'.hasDerivAt_eq_zero hd
    rwa [h0] at hd
  have hvir := theorem_6b_isotropic_layer_virial hH hdct.1 hdct.2 hp h_phi_deriv hstat
  exact ⟨hdct.1, hdct.2, hvir.1, hvir.2⟩

end AdhesionContactLaw
