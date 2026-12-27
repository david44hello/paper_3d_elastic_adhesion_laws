-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.AnisoGreenAndSlab
public import AdhesionContactLaw.Proofs.SlabExample
public import AdhesionContactLaw.Proofs.BondedSlab
public import AdhesionContactLaw.Proofs.AngularKernel
public import AdhesionContactLaw.Proofs.WeakTest
public import AdhesionContactLaw.Proofs.PositiveInverse
public import AdhesionContactLaw.Paper.LayerCleanup
public import AdhesionContactLaw.Paper.CapacityRigidity
public import AdhesionContactLaw.Paper.FlatPunch
public import AdhesionContactLaw.Paper.SharpJKR
public import AdhesionContactLaw.Paper.Periodic
public import AdhesionContactLaw.Paper.Destruction
public import AdhesionContactLaw.Paper.Rigid
public import AdhesionContactLaw.Paper.Subcritical
public import AdhesionContactLaw.Paper.Signorini

@[expose] public section

open MeasureTheory Set Filter Topology Real UnitAddTorus

namespace AdhesionContactLaw

attribute [local instance] instMeasureSpaceUnitAddCircle

/-!
# Theorem 6. Anisotropic transfer and finite thickness

This module and `Proofs/AnisoGreenAndSlab.lean` use the following results and interfaces.
1. **Non-$L^1$ Plancherel Fourier interface (`FourierScaling2D` in `AnisoGreenAndSlab.lean`):**
   agrees with `fourierTransform2D` on $L^1(\mathbb{R}^2)$, is $\mathbb{R}$-linear a.e., satisfies
   dilation, translation, isotropic Plancherel identity, and Fourier-energy integrability.
2. **Real-space Green's function (`eq:thm6a_green`):** `aniso_green_abel_limit`
   (`Proofs/AnisoGreenAndSlab.lean`).
3. **Anisotropic Hilbert structure & variational stiffness (`K_anisoENN`):**
   - `K_anisoENN` uses the paper's equality trace constraint $v = 1$ a.e. on $\Omega$ (valid for
     all 21-constant crystals, even when $\sigma_\Omega$ changes sign); `K_anisoENN_obs` uses
     $v \ge 1$ a.e. on $\Omega$, and `K_anisoENN_eq_obs_of_markovian` proves they coincide in the
     Markovian-convex regime ($k \ge 0$).
   - `aniso_capacity_attained` proves attainment via $\dot{H}^{1/2}$ completeness and the
     anisotropic parallelogram law.
4. **Theorem 6(a)(i) transfers — all tied directly to `U_el_aniso`, `B_el_aniso`, `K_anisoENN`:**
   - `thm_6a_cohesive_virial_and_trans`: 1(a) dilation virial & translation force balance via DCT;
   - `thm_6a_signorini_complete`: 1(b) anisotropic Signorini
     ($U = \int \mathbf{x}\cdot\nabla h\,dp$, load identity, horizontal balance,
     $U = \frac{\alpha}{2\alpha+1} F d$, $U \propto d^{2+1/\alpha}$, $F \propto d^{1+1/\alpha}$
     with $F = p(\mathbb{R}^2)$);
   - `thm_6a_sharp_jkr_complete`: 1(c) shifted-origin anisotropic sharp-JKR virial law deriving
     `u₀` ($u_0 = d - h$ on $\Omega$, minimal energy), `g_ext` ($g_{\mathrm{ext}} = r_h$ on $\Omega$),
     and $\varphi_{\mathrm{aniso}}'(1) = B_{\mathrm{el}}^{\mathrm{aniso}}(u_0, g_{\mathrm{ext}})$
     directly from `exists_C1_trace_curve`;
   - `thm_6a_periodic_torus`: 1(d) anisotropic periodic energy per area `U_per_aniso` with exact
     $1/(2L)$ constant, $s^{-1}$ scaling, global minimizer attainment on $H^{1/2}(\mathbb{T}_1^2;\mathbb{R})$,
     concavity, countable exceptional set, and periodic virial sandwich/equality;
   - `thm_6a_pythagorean_and_flat_punch`: 2(a) orthogonal Pythagorean decomposition with $v_\Omega = 1$
     on $\Omega$, $d = d_0 - F/K$, and attainment of `U_rough_anisoENN` by $u_0$; 2(b) Hadamard–Kendall
     identity (derived from `K_anisoENN_scale` + `K_anisoENN_translate`), pinned ceiling, and
     star-shaped bound; 5(a)(i)-(ii) cohesive flat-punch envelope;
   - `thm_6a_rigid_and_homogeneous_virial`: 5(b)(i) elasticity-independent rigid/DMT coarea ceiling
     (`thm_5b_rigid`) and 5(b)(ii) all-$\mu_T$ anisotropic cohesive homogeneous virial
     $U_{\mathrm{el}}^{\mathrm{aniso}}[u] - \alpha \int p h = 2 U_{\mathrm{adh}}[u]$.
5. **Theorem 6(a)(ii) isotropic lower bounds with $E^*_{\min} = 2 / \gamma_{\max}$:**
   - `thm_6a_stiffness_and_roughness_lower_bounds`: 4(c) stiffness lower bound & 4(a) roughness floor;
   - `thm_6a_dyadic_roughness_bounds`: 4(b)(i) (including `MemLp h 2`), 4(b)(ii) (for every $\delta > 0$
     with positive core), and 4(b)(iii) with $E^*_{\min} = 2 / \gamma_{\max}$.
6. **Theorem 6(a)(iii) Markovian-convex regime ($k(\hat{\mathbf{z}}) = \frac{1}{2\pi}(f'' + f) \ge 0$):**
   - `aniso_gagliardo_markov_contraction` & `K_anisoENN_eq_obs_of_markovian`;
   - `aniso_capacity_attained`, `aniso_strict_subadditivity_N` (N-island strict subadditivity
     without assuming attainment, overlap, or $k_{\min} > 0$), `thm_6a_contact_splitting_ceiling`
     (without assuming subadditivity!), and `thm_6a_cross_talk_deficit` (exact interaction sum);
   - `thm_6a_subcritical_patch_bound`: anisotropic patch bound, quadratic identity,
     nonnegative-square deficit, and $F \le \mathcal{B}_\alpha$ with equality criterion.
7. **Theorem 6(b) concrete 21-constant bonded 3D slabs & non-$L^1$ Plancherel isotropic layers:**
   - `thm_6b_bonded_21const_slab_virial` uses the concrete gradient
     space in `Proofs/BondedSlab.lean`. The proof constructs the forms,
     proves the Korn inequality and derives the dilation minimum.
     `slab_attainment_via_trace_realization` is a separate conditional
     attainment statement for a supplied unit-slab Hilbert representation.
   - `finiteLayerField_fric_iff`, `finiteLayerField_bond_compressible_iff`,
     `finiteLayerField_bond_incompressible_iff`: explicit characterizations of $\mathcal{V}_H$;
   - `thm_6b_plancherel_bonded_layer_virial` & `thm_6b_plancherel_frictionless_layer_virial`:
     both non-$L^1$ Plancherel layer virial laws on $\mathcal{V}_H$ WITH `ContinuousAt dU_dH H`.
-/

/-! ### Anisotropic Energy Bilinear Form, Integrability, Equivalence on $\dot{H}^{1/2}$, and `K_anisoENN` -/

/-- Exact translation invariance of `U_el_aniso`: $|e^{i q \cdot a} \hat{u}(q)| = |\hat{u}(q)|$. -/
theorem U_el_aniso_translate (γ : R2 → ℝ) (a : R2) (u_hat : R2 → ℂ) :
    U_el_aniso γ (fourierTranslate a u_hat) = U_el_aniso γ u_hat := by
  unfold U_el_aniso fourierTranslate
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have hexp : ‖Complex.exp (Complex.I * ((inner ℝ q a : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  dsimp only
  rw [norm_mul, hexp, one_mul]

/-- Anisotropic elastic bilinear form $B_{\mathrm{el}}^{\mathrm{aniso}}(u, v) =
\int_{\mathbb{R}^2} \frac{1}{(2\pi)^2} \frac{\|q\|}{\gamma(q)} \mathrm{Re}(\hat{u}(q)\overline{\hat{v}(q)})\,dq$
satisfying $B_{\mathrm{el}}^{\mathrm{aniso}}(u, u) = 2 U_{\mathrm{el}}^{\mathrm{aniso}}[u]$. -/
noncomputable def B_el_aniso (γ : R2 → ℝ) (u_hat v_hat : R2 → ℂ) : ℝ :=
  ∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (u_hat q * star (v_hat q)).re

theorem B_el_aniso_self (γ : R2 → ℝ) (u_hat : R2 → ℂ) :
    B_el_aniso γ u_hat u_hat = 2 * U_el_aniso γ u_hat := by
  unfold B_el_aniso U_el_aniso
  have hrew : ∀ q : R2, (u_hat q * star (u_hat q)).re = ‖u_hat q‖ ^ 2 := fun q => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hrew]
  ring

theorem B_el_aniso_symm (γ : R2 → ℝ) (u_hat v_hat : R2 → ℂ) :
    B_el_aniso γ u_hat v_hat = B_el_aniso γ v_hat u_hat := by
  unfold B_el_aniso
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  congr 1
  have h : (u_hat q * star (v_hat q)).re = (star (u_hat q * star (v_hat q))).re :=
    (Complex.conj_re _).symm
  rw [h, star_mul, star_star]

theorem U_el_aniso_nonneg {γ : R2 → ℝ} (hγ_pos : ∀ q, 0 < γ q) (u_hat : R2 → ℂ) :
    0 ≤ U_el_aniso γ u_hat :=
  mul_nonneg (by norm_num) (integral_nonneg fun q => by have := hγ_pos q; positivity)

/-- Automatic integrability of anisotropic Fourier energy density for every `FiniteField u`
whenever $0 < \gamma_{\min} \le \gamma(q)$ and $\gamma$ is measurable. -/
theorem integrable_aniso_of_finiteField (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    {u : R2 → ℝ} (hu : FiniteField u) :
    Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) volume := by
  have hiso := FS.plancherel_int u hu
  refine (hiso.const_mul γ_min⁻¹).mono' ?_ ?_
  · have hrew : (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) =
        fun q => (γ q)⁻¹ * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F u q‖ ^ 2) := by
      ext q; ring
    rw [hrew]
    exact hγ_meas.inv.aestronglyMeasurable.mul hiso.aestronglyMeasurable
  · filter_upwards with q
    have hγq : 0 < γ q := lt_of_lt_of_le hγ_min (hγ_ge q)
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv : (γ q)⁻¹ ≤ γ_min⁻¹ := inv_anti₀ hγ_min (hγ_ge q)
    have hfac : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F u q‖ ^ 2 := by positivity
    have h1 : (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2 =
        (γ q)⁻¹ * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F u q‖ ^ 2) := by ring
    linarith [mul_le_mul_of_nonneg_right hinv hfac]

/-- Automatic integrability of the anisotropic bilinear cross-term for any two `FiniteField u, v`. -/
theorem integrable_aniso_cross_of_finiteField (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    {u v : R2 → ℝ} (hu : FiniteField u) (hv : FiniteField v) :
    Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u q * star (FS.F v q)).re) volume := by
  have hint_u := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu
  have hint_v := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv
  have hsum_ff : FiniteField (fun x => u x + v x) := by
    have := hu.shift hv 1
    simpa only [one_mul] using this
  have hsub_ff : FiniteField (fun x => u x - v x) := by
    have := hu.shift hv (-1)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  have hint_sum := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hsum_ff
  have hint_sub := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hsub_ff
  have hlin_sum : FS.F (fun x => u x + v x) =ᵐ[volume] fun q => FS.F u q + FS.F v q := by
    simpa using FS.linear_ae 1 1 u v hu hv
  have hlin_sub : FS.F (fun x => u x - v x) =ᵐ[volume] fun q => FS.F u q - FS.F v q := by
    have := FS.linear_ae 1 (-1) u v hu hv
    filter_upwards [this] with q hq
    simpa [sub_eq_add_neg] using hq
  refine ((hint_sum.sub hint_sub).const_mul (1 / 4 : ℝ)).congr ?_
  filter_upwards [hlin_sum, hlin_sub] with q h1 h2
  change (1 / 4 : ℝ) * ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F (fun x => u x + v x) q‖ ^ 2 -
      (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F (fun x => u x - v x) q‖ ^ 2) = _
  rw [h1, h2]
  have hpol : ‖FS.F u q + FS.F v q‖ ^ 2 - ‖FS.F u q - FS.F v q‖ ^ 2 =
      4 * (FS.F u q * star (FS.F v q)).re := by
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hnorm, hnorm, star_add, star_sub]
    have h1' : (FS.F u q + FS.F v q) * (star (FS.F u q) + star (FS.F v q)) -
        (FS.F u q - FS.F v q) * (star (FS.F u q) - star (FS.F v q)) =
        2 * (FS.F u q * star (FS.F v q)) + 2 * (FS.F v q * star (FS.F u q)) := by ring
    have hsub_re : ((FS.F u q + FS.F v q) * (star (FS.F u q) + star (FS.F v q))).re -
        ((FS.F u q - FS.F v q) * (star (FS.F u q) - star (FS.F v q))).re =
        (((FS.F u q + FS.F v q) * (star (FS.F u q) + star (FS.F v q))) -
         ((FS.F u q - FS.F v q) * (star (FS.F u q) - star (FS.F v q)))).re :=
      (Complex.sub_re _ _).symm
    rw [hsub_re, h1', Complex.add_re]
    have hre2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by
      simpa using Complex.re_ofReal_mul (2 : ℝ) z
    rw [hre2, hre2]
    have hsym : (FS.F v q * star (FS.F u q)).re = (FS.F u q * star (FS.F v q)).re := by
      have := (Complex.conj_re (FS.F u q * star (FS.F v q))).symm
      simpa [Complex.star_def, mul_comm] using this
    linarith
  have hdist : (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q + FS.F v q‖ ^ 2 -
      (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q - FS.F v q‖ ^ 2 =
      (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (‖FS.F u q + FS.F v q‖ ^ 2 - ‖FS.F u q - FS.F v q‖ ^ 2) := by
    ring
  rw [hdist, hpol]; ring

/-- Quadratic expansion of `U_el_aniso` along `u + t • v` for any `FiniteField u, v`. -/
theorem U_el_aniso_add_smul (FS : FourierScaling2D) {γ : R2 → ℝ} (hγ_pos : ∀ q, 0 < γ q)
    {u v : R2 → ℝ} (hu : FiniteField u) (hv : FiniteField v) (t : ℝ)
    (hint_u : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) volume)
    (hint_v : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume)
    (hint_uv : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u q * star (FS.F v q)).re) volume) :
    U_el_aniso γ (FS.F (fun x => u x + t * v x)) =
      U_el_aniso γ (FS.F u) + t * B_el_aniso γ (FS.F u) (FS.F v) + t ^ 2 * U_el_aniso γ (FS.F v) := by
  have hlin : FS.F (fun x => u x + t * v x) =ᵐ[volume] fun q => FS.F u q + (t : ℂ) * FS.F v q := by
    have := FS.linear_ae 1 t u v hu hv
    simpa only [one_mul, Complex.ofReal_one] using this
  unfold U_el_aniso B_el_aniso
  have hcongr : (∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F (fun x => u x + t * v x) q‖ ^ 2) =
      ∫ q : R2, ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2 +
        (2 * t) * ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u q * star (FS.F v q)).re) +
        t ^ 2 * ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2)) := by
    refine integral_congr_ae ?_
    filter_upwards [hlin] with q hq
    rw [hq]
    have hnorm_sq : ‖FS.F u q + (t : ℂ) * FS.F v q‖ ^ 2 =
        ‖FS.F u q‖ ^ 2 + 2 * t * (FS.F u q * star (FS.F v q)).re + t ^ 2 * ‖FS.F v q‖ ^ 2 := by
      have h1 : ‖FS.F u q + (t : ℂ) * FS.F v q‖ ^ 2 =
          ((FS.F u q + (t : ℂ) * FS.F v q) * star (FS.F u q + (t : ℂ) * FS.F v q)).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [h1, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
        mul_comm ((starRingEnd ℂ) (FS.F v q)) (t : ℂ)]
      have hexp : ((FS.F u q + (t : ℂ) * FS.F v q) *
            ((starRingEnd ℂ) (FS.F u q) + (t : ℂ) * (starRingEnd ℂ) (FS.F v q))).re =
          (FS.F u q * (starRingEnd ℂ) (FS.F u q)).re +
          t * (FS.F u q * (starRingEnd ℂ) (FS.F v q)).re +
          t * (FS.F v q * (starRingEnd ℂ) (FS.F u q)).re +
          t ^ 2 * (FS.F v q * (starRingEnd ℂ) (FS.F v q)).re := by
        have hmul : (FS.F u q + (t : ℂ) * FS.F v q) *
              ((starRingEnd ℂ) (FS.F u q) + (t : ℂ) * (starRingEnd ℂ) (FS.F v q)) =
            FS.F u q * (starRingEnd ℂ) (FS.F u q) +
            (t : ℂ) * (FS.F u q * (starRingEnd ℂ) (FS.F v q)) +
            (t : ℂ) * (FS.F v q * (starRingEnd ℂ) (FS.F u q)) +
            ((t ^ 2 : ℝ) : ℂ) * (FS.F v q * (starRingEnd ℂ) (FS.F v q)) := by
          push_cast; ring
        rw [hmul, Complex.add_re, Complex.add_re, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [hexp, Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hsym : (FS.F v q * (starRingEnd ℂ) (FS.F u q)).re = (FS.F u q * star (FS.F v q)).re := by
        have := (Complex.conj_re (FS.F u q * star (FS.F v q))).symm
        simpa [Complex.star_def, mul_comm] using this
      rw [hsym, ← Complex.star_def]; ring
    rw [hnorm_sq]; ring
  rw [hcongr]
  have h12 : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2 +
      (2 * t) * ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u q * star (FS.F v q)).re)) volume :=
    hint_u.add (hint_uv.const_mul (2 * t))
  rw [integral_add h12 (hint_v.const_mul (t ^ 2)),
    integral_add hint_u (hint_uv.const_mul (2 * t)),
    integral_const_mul, integral_const_mul]
  ring

/-- Cauchy–Schwarz inequality for `B_el_aniso`:
$(B_{\mathrm{el}}^{\mathrm{aniso}}(u, v))^2 \le 4 U_{\mathrm{el}}^{\mathrm{aniso}}[u]\,U_{\mathrm{el}}^{\mathrm{aniso}}[v]$. -/
theorem B_el_aniso_cauchy_schwarz (FS : FourierScaling2D) {γ : R2 → ℝ} (hγ_pos : ∀ q, 0 < γ q)
    {u v : R2 → ℝ} (hu : FiniteField u) (hv : FiniteField v)
    (hint_u : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) volume)
    (hint_v : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume)
    (hint_uv : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u q * star (FS.F v q)).re) volume) :
    (B_el_aniso γ (FS.F u) (FS.F v)) ^ 2 ≤ 4 * U_el_aniso γ (FS.F u) * U_el_aniso γ (FS.F v) := by
  have hnn : ∀ t : ℝ, 0 ≤ U_el_aniso γ (FS.F u) + t * B_el_aniso γ (FS.F u) (FS.F v) + t ^ 2 * U_el_aniso γ (FS.F v) := by
    intro t
    rw [← U_el_aniso_add_smul FS hγ_pos hu hv t hint_u hint_v hint_uv]
    exact U_el_aniso_nonneg hγ_pos _
  by_cases hV : U_el_aniso γ (FS.F v) = 0
  · rw [hV, mul_zero]
    have hB0 : B_el_aniso γ (FS.F u) (FS.F v) = 0 := by
      by_contra hne
      have h1 := hnn (-(U_el_aniso γ (FS.F u) + 1) / B_el_aniso γ (FS.F u) (FS.F v))
      rw [hV, mul_zero, add_zero, div_mul_cancel₀ _ hne] at h1
      linarith
    rw [hB0]; norm_num
  · have hV_pos : 0 < U_el_aniso γ (FS.F v) := lt_of_le_of_ne (U_el_aniso_nonneg hγ_pos _) (Ne.symm hV)
    have hmin := hnn (-B_el_aniso γ (FS.F u) (FS.F v) / (2 * U_el_aniso γ (FS.F v)))
    have hmul := mul_nonneg hmin (by positivity : 0 ≤ 4 * U_el_aniso γ (FS.F v))
    have hsimp : (U_el_aniso γ (FS.F u) + -B_el_aniso γ (FS.F u) (FS.F v) / (2 * U_el_aniso γ (FS.F v)) *
        B_el_aniso γ (FS.F u) (FS.F v) + (-B_el_aniso γ (FS.F u) (FS.F v) / (2 * U_el_aniso γ (FS.F v))) ^ 2 *
        U_el_aniso γ (FS.F v)) * (4 * U_el_aniso γ (FS.F v)) =
        4 * U_el_aniso γ (FS.F u) * U_el_aniso γ (FS.F v) - (B_el_aniso γ (FS.F u) (FS.F v)) ^ 2 := by
      field_simp [hV_pos.ne']; ring
    linarith

/-- Two-sided equivalence of `U_el_aniso` and isotropic `U_el` when $0 < \gamma_{\min} \le \gamma \le \gamma_{\max}$. -/
theorem U_el_aniso_two_sided_bounds (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min γ_max : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    {u : R2 → ℝ} (hu : FiniteField u) :
    U_el (2 / γ_max) u ≤ U_el_aniso γ (FS.F u) ∧
    U_el_aniso γ (FS.F u) ≤ U_el (2 / γ_min) u := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hγ_max : 0 < γ_max := lt_of_lt_of_le hγ_min ((hγ_ge 0).trans (hγ_le 0))
  have hint_a := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu
  have hint_i := FS.plancherel_int u hu
  constructor
  · rw [← FS.plancherel_U_el (2 / γ_max) (by positivity) u hu]
    exact U_el_aniso_ge_isotropic hγ_pos hγ_le (FS.F u) hint_i hint_a
  · rw [← FS.plancherel_U_el (2 / γ_min) (by positivity) u hu]
    unfold U_el_aniso U_el_fourier
    have hrew : (2 / γ_min / 4) * ∫ q : R2, (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F u q‖ ^ 2 =
        (1 / 2) * ∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ_min) * ‖FS.F u q‖ ^ 2 := by
      have h1 : (∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ_min) * ‖FS.F u q‖ ^ 2) =
          ∫ q : R2, γ_min⁻¹ * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F u q‖ ^ 2) := by
        congr 1; funext q; ring
      rw [h1, integral_const_mul]; ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine integral_mono hint_a ((hint_i.const_mul γ_min⁻¹).congr (Eventually.of_forall fun q => by ring)) fun q => ?_
    have hinv : (γ q)⁻¹ ≤ γ_min⁻¹ := inv_anti₀ hγ_min (hγ_ge q)
    have hfac : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F u q‖ ^ 2 := by positivity
    have h1 : (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2 =
        (γ q)⁻¹ * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F u q‖ ^ 2) := by ring
    have h2 : (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ_min) * ‖FS.F u q‖ ^ 2 =
        γ_min⁻¹ * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F u q‖ ^ 2) := by ring
    linarith [mul_le_mul_of_nonneg_right hinv hfac]

/-- A.e.-equal finite-energy fields have a.e.-equal Plancherel Fourier transforms. -/
theorem FourierScaling2D.congr_ae (FS : FourierScaling2D) {u v : R2 → ℝ}
    (hu : FiniteField u) (hv : FiniteField v) (hae : u =ᵐ[volume] v) :
    FS.F u =ᵐ[volume] FS.F v := by
  have hw_ff : FiniteField (fun x => u x - v x) := by
    have := hu.shift hv (-1); simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  have hw_zero : (fun x => u x - v x) =ᵐ[volume] 0 :=
    hae.mono fun x hx => by simp [hx]
  have hU0 : U_el 1 (fun x => u x - v x) = 0 := by
    have hgag : gagliardoEnergyENN univ (fun x => u x - v x) = 0 := by
      unfold gagliardoEnergyENN; rw [Measure.restrict_univ]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hw_zero] with x hx
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hw_zero] with y hy
      simp [hx, hy]
    unfold U_el U_gag U_gagENN; rw [hgag, mul_zero, ENNReal.toReal_zero]
  have hf0 : U_el_fourier 1 (FS.F (fun x => u x - v x)) = 0 := by
    rw [FS.plancherel_U_el 1 zero_lt_one _ hw_ff, hU0]
  unfold U_el_fourier at hf0
  have hint0 : ∫ q : R2, (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F (fun x => u x - v x) q‖ ^ 2 = 0 := by
    linarith
  have hae_int : (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖FS.F (fun x => u x - v x) q‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun q => by positivity) (FS.plancherel_int _ hw_ff)).mp hint0
  have hlin : FS.F (fun x => u x - v x) =ᵐ[volume] fun q => FS.F u q - FS.F v q := by
    filter_upwards [FS.linear_ae 1 (-1) u v hu hv] with q hq
    simpa [sub_eq_add_neg] using hq
  have hq_nz : ∀ᵐ q : R2 ∂volume, q ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hae_int, hlin, hq_nz] with q h0 hl hq
  dsimp only [Pi.zero_apply] at h0
  have hpos_c : 0 < (1 / (2 * Real.pi) ^ 2) * ‖q‖ := mul_pos (by positivity) (norm_pos_iff.mpr hq)
  have hnorm0 : ‖FS.F (fun x => u x - v x) q‖ ^ 2 = 0 :=
    (mul_eq_zero.mp h0).resolve_left hpos_c.ne'
  have hFz : FS.F (fun x => u x - v x) q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  rw [hFz] at hl
  exact (sub_eq_zero.mp hl.symm)

theorem U_el_aniso_congr_ae (FS : FourierScaling2D) (γ : R2 → ℝ) {u v : R2 → ℝ}
    (hu : FiniteField u) (hv : FiniteField v) (hae : u =ᵐ[volume] v) :
    U_el_aniso γ (FS.F u) = U_el_aniso γ (FS.F v) := by
  unfold U_el_aniso; congr 1
  refine integral_congr_ae ?_
  filter_upwards [FS.congr_ae hu hv hae] with q hq; rw [hq]

theorem B_el_aniso_congr_ae (FS : FourierScaling2D) (γ : R2 → ℝ) {u₁ u₂ v₁ v₂ : R2 → ℝ}
    (hu₁ : FiniteField u₁) (hu₂ : FiniteField u₂) (hv₁ : FiniteField v₁) (hv₂ : FiniteField v₂)
    (hu : u₁ =ᵐ[volume] u₂) (hv : v₁ =ᵐ[volume] v₂) :
    B_el_aniso γ (FS.F u₁) (FS.F v₁) = B_el_aniso γ (FS.F u₂) (FS.F v₂) := by
  unfold B_el_aniso
  refine integral_congr_ae ?_
  filter_upwards [FS.congr_ae hu₁ hu₂ hu, FS.congr_ae hv₁ hv₂ hv] with q h1 h2; rw [h1, h2]

theorem HdotHalf.reprFunc_finiteField (u : HdotHalf) : FiniteField (HdotHalf.reprFunc u) :=
  ⟨HdotHalf.reprFunc_measurable u, HdotHalf.reprFunc_memLp u,
   HdotHalf.gagliardoEnergyENN_lt_top_of_ae_toLp4 (HdotHalf.reprFunc_measurable u) (HdotHalf.reprFunc_ae_eq u)⟩

/-- Exact parallelogram law for `U_el_aniso` on `HdotHalf`! -/
theorem U_el_aniso_parallelogram_H (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    (u v : HdotHalf) :
    U_el_aniso γ (FS.F (HdotHalf.reprFunc (u + v))) +
    U_el_aniso γ (FS.F (HdotHalf.reprFunc (u - v))) =
    2 * U_el_aniso γ (FS.F (HdotHalf.reprFunc u)) +
    2 * U_el_aniso γ (FS.F (HdotHalf.reprFunc v)) := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hu := HdotHalf.reprFunc_finiteField u
  have hv := HdotHalf.reprFunc_finiteField v
  have hadd_ae : HdotHalf.reprFunc (u + v) =ᵐ[volume] fun x => HdotHalf.reprFunc u x + 1 * HdotHalf.reprFunc v x := by
    filter_upwards [HdotHalf.reprFunc_ae_eq (u + v), HdotHalf.reprFunc_ae_eq u, HdotHalf.reprFunc_ae_eq v,
      Lp.coeFn_add (HdotHalf.toLp4 u) (HdotHalf.toLp4 v)] with x h1 h2 h3 h4
    rw [h1, HdotHalf.toLp4_add, h4, Pi.add_apply, ← h2, ← h3, one_mul]
  have hsub_ae : HdotHalf.reprFunc (u - v) =ᵐ[volume] fun x => HdotHalf.reprFunc u x + (-1) * HdotHalf.reprFunc v x := by
    filter_upwards [HdotHalf.reprFunc_ae_eq (u - v), HdotHalf.reprFunc_ae_eq u, HdotHalf.reprFunc_ae_eq v,
      Lp.coeFn_sub (HdotHalf.toLp4 u) (HdotHalf.toLp4 v)] with x h1 h2 h3 h4
    rw [h1, HdotHalf.toLp4_sub, h4, Pi.sub_apply, ← h2, ← h3]; ring
  rw [U_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField (u + v)) (hu.shift hv 1) hadd_ae,
    U_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField (u - v)) (hu.shift hv (-1)) hsub_ae,
    U_el_aniso_add_smul FS hγ_pos hu hv 1
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu)
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv)
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu hv),
    U_el_aniso_add_smul FS hγ_pos hu hv (-1)
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu)
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv)
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu hv)]
  ring

/-- **Existence & uniqueness of the anisotropic energy minimizer on ANY closed convex nonempty
subset `C ⊆ HdotHalf`** (proved directly from `HdotHalf` completeness, two-sided equivalence
with `U_el`, and `U_el_aniso_parallelogram_H`!). -/
theorem exists_unique_aniso_minimizer_H (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min γ_max : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    {E : ℝ} {hE : 0 < E} (D : FractionalSobolevData E hE)
    {C : Set HdotHalf} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) :
    let Q : HdotHalf → ℝ := fun u => U_el_aniso γ (FS.F (HdotHalf.reprFunc u))
    ∃! u_star : HdotHalf, u_star ∈ C ∧ ∀ v ∈ C, Q u_star ≤ Q v := by
  intro Q
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hγ_max : 0 < γ_max := lt_of_lt_of_le hγ_min ((hγ_ge 0).trans (hγ_le 0))
  haveI : CompleteSpace HdotHalf := HdotHalf.completeSpace_HdotHalf D
  have hQ_bounds : ∀ u : HdotHalf,
      ((2 / γ_max) / 4) * ‖u‖ ^ 2 ≤ Q u ∧
      Q u ≤ ((2 / γ_min) / 4) * ‖u‖ ^ 2 := fun u => by
    obtain ⟨h1, h2⟩ := U_el_aniso_two_sided_bounds FS hγ_min hγ_meas hγ_ge hγ_le
      (HdotHalf.reprFunc_finiteField u)
    have hE1 := HdotHalf.U_el_eq_of_ae_toLp4 (E_star := 2 / γ_max) (by positivity) (HdotHalf.reprFunc_ae_eq u)
    have hE2 := HdotHalf.U_el_eq_of_ae_toLp4 (E_star := 2 / γ_min) (by positivity) (HdotHalf.reprFunc_ae_eq u)
    exact ⟨hE1 ▸ h1, hE2 ▸ h2⟩
  have hQ_smul : ∀ (c : ℝ) (u : HdotHalf), Q (c • u) = c ^ 2 * Q u := fun c u => by
    have hzero_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
    have hae : HdotHalf.reprFunc (c • u) =ᵐ[volume] fun x => c * HdotHalf.reprFunc u x + 0 * (0 : R2 → ℝ) x := by
      filter_upwards [HdotHalf.reprFunc_ae_eq (c • u), HdotHalf.reprFunc_ae_eq u,
        Lp.coeFn_smul c (HdotHalf.toLp4 u)] with x h1 h2 h3
      rw [h1, HdotHalf.toLp4_smul, h3, Pi.smul_apply, smul_eq_mul, ← h2]; ring
    have hff_c : FiniteField (fun x => c * HdotHalf.reprFunc u x + 0 * (0 : R2 → ℝ) x) := by
      have h1 : (fun x => c * HdotHalf.reprFunc u x + 0 * (0 : R2 → ℝ) x) = fun x => 0 + c * HdotHalf.reprFunc u x := by
        ext x; ring
      rw [h1]; exact hzero_ff.shift (HdotHalf.reprFunc_finiteField u) c
    have hlin := FS.linear_ae c 0 (HdotHalf.reprFunc u) 0 (HdotHalf.reprFunc_finiteField u) hzero_ff
    have hF_eq : FS.F (HdotHalf.reprFunc (c • u)) =ᵐ[volume] fun q => (c : ℂ) * FS.F (HdotHalf.reprFunc u) q := by
      filter_upwards [FS.congr_ae (HdotHalf.reprFunc_finiteField (c • u)) hff_c hae, hlin] with q h1 h2
      rw [h1, h2]; simp
    dsimp only [Q]; unfold U_el_aniso
    conv_rhs => rw [mul_left_comm (c ^ 2) (1 / 2 : ℝ), ← integral_const_mul]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hF_eq] with q hq
    rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow |c|, sq_abs]; ring
  have hQ_cont : Continuous Q := by
    rw [Metric.continuous_iff]
    intro u ε hε
    set M := (2 / γ_min) / 4
    have hM_pos : 0 < M := by unfold M; positivity
    set δ := min 1 (ε / (M * (2 * ‖u‖ + 2) + 1))
    refine ⟨δ, lt_min zero_lt_one (by positivity), fun v hv => ?_⟩
    rw [dist_eq_norm] at hv ⊢
    have hdiff_v : v = u + (v - u) := by abel
    have hsub_ae : HdotHalf.reprFunc v =ᵐ[volume] fun x => HdotHalf.reprFunc u x + 1 * HdotHalf.reprFunc (v - u) x := by
      filter_upwards [HdotHalf.reprFunc_ae_eq v, HdotHalf.reprFunc_ae_eq u, HdotHalf.reprFunc_ae_eq (v - u),
        Lp.coeFn_sub (HdotHalf.toLp4 v) (HdotHalf.toLp4 u)] with x h1 h2 h3 h4
      rw [h3, HdotHalf.toLp4_sub, h4, Pi.sub_apply, ← h1, ← h2]; ring
    have hexp : Q v - Q u = B_el_aniso γ (FS.F (HdotHalf.reprFunc u)) (FS.F (HdotHalf.reprFunc (v - u))) + Q (v - u) := by
      have h1 := U_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField v)
        ((HdotHalf.reprFunc_finiteField u).shift (HdotHalf.reprFunc_finiteField (v - u)) 1) hsub_ae
      have h2 := U_el_aniso_add_smul FS hγ_pos (HdotHalf.reprFunc_finiteField u)
        (HdotHalf.reprFunc_finiteField (v - u)) 1
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField u))
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField (v - u)))
        (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField u)
          (HdotHalf.reprFunc_finiteField (v - u)))
      dsimp only [Q]; linarith
    have hcs := B_el_aniso_cauchy_schwarz FS hγ_pos (HdotHalf.reprFunc_finiteField u)
      (HdotHalf.reprFunc_finiteField (v - u))
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField u))
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField (v - u)))
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField u)
        (HdotHalf.reprFunc_finiteField (v - u)))
    have hB_abs : |B_el_aniso γ (FS.F (HdotHalf.reprFunc u)) (FS.F (HdotHalf.reprFunc (v - u)))| ≤
        2 * M * ‖u‖ * ‖v - u‖ := by
      have hsq : (B_el_aniso γ (FS.F (HdotHalf.reprFunc u)) (FS.F (HdotHalf.reprFunc (v - u)))) ^ 2 ≤
          (2 * M * ‖u‖ * ‖v - u‖) ^ 2 := by
        calc (B_el_aniso γ (FS.F (HdotHalf.reprFunc u)) (FS.F (HdotHalf.reprFunc (v - u)))) ^ 2
            ≤ 4 * Q u * Q (v - u) := hcs
          _ ≤ 4 * (M * ‖u‖ ^ 2) * (M * ‖v - u‖ ^ 2) := by
              have hu_le := (hQ_bounds u).2
              have hvu_le := (hQ_bounds (v - u)).2
              have hu_nn := U_el_aniso_nonneg hγ_pos (FS.F (HdotHalf.reprFunc u))
              have hvu_nn := U_el_aniso_nonneg hγ_pos (FS.F (HdotHalf.reprFunc (v - u)))
              nlinarith [mul_le_mul hu_le hvu_le hvu_nn (by positivity)]
          _ = (2 * M * ‖u‖ * ‖v - u‖) ^ 2 := by ring
      nlinarith [sq_abs (B_el_aniso γ (FS.F (HdotHalf.reprFunc u)) (FS.F (HdotHalf.reprFunc (v - u)))),
        abs_nonneg (B_el_aniso γ (FS.F (HdotHalf.reprFunc u)) (FS.F (HdotHalf.reprFunc (v - u)))),
        show 0 ≤ 2 * M * ‖u‖ * ‖v - u‖ by positivity]
    have hQvu_le : Q (v - u) ≤ M * ‖v - u‖ ^ 2 := (hQ_bounds (v - u)).2
    have hQvu_nn : 0 ≤ Q (v - u) := U_el_aniso_nonneg hγ_pos _
    have hnorm_lt1 : ‖v - u‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hnorm_sq : ‖v - u‖ ^ 2 ≤ ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
    rw [Real.norm_eq_abs, hexp]
    calc |B_el_aniso γ (FS.F (HdotHalf.reprFunc u)) (FS.F (HdotHalf.reprFunc (v - u))) + Q (v - u)|
        ≤ |B_el_aniso γ (FS.F (HdotHalf.reprFunc u)) (FS.F (HdotHalf.reprFunc (v - u)))| + |Q (v - u)| := abs_add_le _ _
      _ ≤ 2 * M * ‖u‖ * ‖v - u‖ + M * ‖v - u‖ ^ 2 := by rw [abs_of_nonneg hQvu_nn]; linarith
      _ ≤ M * (2 * ‖u‖ + 2) * ‖v - u‖ := by nlinarith
      _ < (M * (2 * ‖u‖ + 2) + 1) * δ := by
          have h1 : M * (2 * ‖u‖ + 2) * ‖v - u‖ ≤ (M * (2 * ‖u‖ + 2) + 1) * ‖v - u‖ := by
            nlinarith [norm_nonneg (v - u)]
          exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hv (by positivity))
      _ ≤ ε := by
          have hδ_le : δ ≤ ε / (M * (2 * ‖u‖ + 2) + 1) := min_le_right _ _
          have := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ M * (2 * ‖u‖ + 2) + 1)
          rwa [mul_div_cancel₀ _ (by positivity)] at this
  set m₀ : ℝ := sInf (Q '' C)
  have hS_bdd : BddBelow (Q '' C) := ⟨0, fun _ ⟨u, _, hu⟩ => hu ▸ U_el_aniso_nonneg hγ_pos _⟩
  have hS_ne : (Q '' C).Nonempty := hC_ne.image Q
  have hex : ∀ n : ℕ, ∃ u ∈ C, Q u < m₀ + 1 / ((n : ℝ) + 1) := fun n => by
    have hlt : m₀ < m₀ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m₀ (by positivity)
    obtain ⟨_, ⟨u, huC, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨u, huC, hlt'⟩
  choose seq hseq_C hseq_lt using hex
  set c_lo := (2 / γ_max) / 4
  have hc_lo : 0 < c_lo := by unfold c_lo; positivity
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (c_lo * ε ^ 2))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have hmid_C : (1 / 2 : ℝ) • seq i + (1 / 2 : ℝ) • seq j ∈ C :=
      hC_conv (hseq_C i) (hseq_C j) (by norm_num) (by norm_num) (by norm_num)
    have hmid_ge : m₀ ≤ Q ((1 / 2 : ℝ) • (seq i + seq j)) := by
      rw [smul_add]; exact csInf_le hS_bdd ⟨_, hmid_C, rfl⟩
    rw [hQ_smul] at hmid_ge
    have hpar := U_el_aniso_parallelogram_H FS hγ_min hγ_meas hγ_ge (seq i) (seq j)
    have hQi : Q (seq i) < m₀ + 1 / ((N : ℝ) + 1) := lt_of_lt_of_le (hseq_lt i) (by
      have hni : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi; gcongr)
    have hQj : Q (seq j) < m₀ + 1 / ((N : ℝ) + 1) := lt_of_lt_of_le (hseq_lt j) (by
      have hnj : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj; gcongr)
    have hQdiff : Q (seq i - seq j) < 4 / ((N : ℝ) + 1) := by
      change Q (seq i + seq j) + Q (seq i - seq j) = 2 * Q (seq i) + 2 * Q (seq j) at hpar
      have h4 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      have h4N : 4 * (1 / ((N : ℝ) + 1)) = 4 / ((N : ℝ) + 1) := by ring
      rw [h4] at hmid_ge
      linarith
    have hnorm_sq : c_lo * ‖seq i - seq j‖ ^ 2 ≤ Q (seq i - seq j) := (hQ_bounds (seq i - seq j)).1
    have hsq : ‖seq i - seq j‖ ^ 2 < ε ^ 2 := by
      have h1 : 4 / ((N : ℝ) + 1) < c_lo * ε ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : 4 / (c_lo * ε ^ 2) < (N : ℝ) + 1 := lt_trans hN (by linarith)
        rw [div_lt_iff₀ (by positivity)] at hN'; nlinarith
      nlinarith
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at hrt
  obtain ⟨u_star, hu_tend⟩ := CompleteSpace.complete hcauchy
  have hu_C : u_star ∈ C := hC_closed.mem_of_tendsto hu_tend (Eventually.of_forall hseq_C)
  have hQ_eq : Q u_star = m₀ := by
    apply le_antisymm
    · refine le_of_tendsto_of_tendsto (hQ_cont.continuousAt.tendsto.comp hu_tend) ?_
        (Eventually.of_forall fun n => (hseq_lt n).le)
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m₀
    · exact csInf_le hS_bdd ⟨u_star, hu_C, rfl⟩
  refine ⟨u_star, ⟨hu_C, fun v hv => hQ_eq ▸ csInf_le hS_bdd ⟨v, hv, rfl⟩⟩, ?_⟩
  rintro w ⟨hwC, hwmin⟩
  have hQw : Q w = Q u_star := le_antisymm (hwmin u_star hu_C) (hQ_eq ▸ csInf_le hS_bdd ⟨w, hwC, rfl⟩)
  have hmid_C : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u_star ∈ C :=
    hC_conv hwC hu_C (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : m₀ ≤ Q ((1 / 2 : ℝ) • (w + u_star)) := by
    rw [smul_add]; exact csInf_le hS_bdd ⟨_, hmid_C, rfl⟩
  rw [hQ_smul] at hmid_ge
  have hpar := U_el_aniso_parallelogram_H FS hγ_min hγ_meas hγ_ge w u_star
  change Q (w + u_star) + Q (w - u_star) = 2 * Q w + 2 * Q u_star at hpar
  have hQ0 : Q (w - u_star) ≤ 0 := by linarith
  have hnorm0 : ‖w - u_star‖ ^ 2 ≤ 0 := by
    have := (hQ_bounds (w - u_star)).1; nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- **Anisotropic variational flat-punch stiffness $K_{\mathrm{aniso}}(\Omega)$** using the
paper's exact **equality** trace constraint $v = 1$ a.e. on $\Omega$ (valid for all 21-constant
anisotropic crystals, including non-Markovian crystals where $\sigma_\Omega$ may change sign!). -/
noncomputable def K_anisoENN (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2) : ENNReal :=
  2 * ⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : ∀ᵐ x ∂volume.restrict Ω, v x = 1)
    (_ : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume),
    ENNReal.ofReal (U_el_aniso γ (FS.F v))

/-- Obstacle version $K_{\mathrm{aniso,obs}}(\Omega)$ with $v \ge 1$ a.e. on $\Omega$
(proved equal to `K_anisoENN` in the Markovian-convex regime $k \ge 0$ below!). -/
noncomputable def K_anisoENN_obs (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2) : ENNReal :=
  2 * ⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x)
    (_ : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume),
    ENNReal.ofReal (U_el_aniso γ (FS.F v))

theorem K_anisoENN_obs_le (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2) :
    K_anisoENN_obs FS γ Ω ≤ K_anisoENN FS γ Ω := by
  unfold K_anisoENN_obs K_anisoENN
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun heq => le_iInf fun hint => ?_
  exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le (heq.mono fun _ hx => hx.ge) (iInf_le _ hint)))

/-- Exact translation invariance of `K_anisoENN`: $K_{\mathrm{aniso}}(\Omega + a) = K_{\mathrm{aniso}}(\Omega)$. -/
theorem K_anisoENN_translate (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2) (a : R2) :
    K_anisoENN FS γ ((fun x => x + a) '' Ω) = K_anisoENN FS γ Ω := by
  have hle : ∀ (S : Set R2) (b : R2), K_anisoENN FS γ ((fun x => x + b) '' S) ≤ K_anisoENN FS γ S := by
    intro S b
    unfold K_anisoENN
    apply mul_le_mul_of_nonneg_left _ bot_le
    refine le_iInf fun v => le_iInf fun hv => le_iInf fun heq => le_iInf fun hint => ?_
    let w : R2 → ℝ := translate (-b) v
    have hw : FiniteField w := (translation_motion (-b)).finite hv
    have hw_eq : ∀ᵐ x ∂volume.restrict ((fun x => x + b) '' S), w x = 1 := by
      rw [ae_iff]
      have hm_w : MeasurableSet {x : R2 | ¬ (w x = 1)} := (measurableSet_eq_fun hw.1 measurable_const).compl
      have hm_v : MeasurableSet {x : R2 | ¬ (v x = 1)} := (measurableSet_eq_fun hv.1 measurable_const).compl
      rw [Measure.restrict_apply hm_w]
      have hpre : {x : R2 | ¬ (w x = 1)} ∩ ((fun x => x + b) '' S) =
          (fun x : R2 => x + (-b)) ⁻¹' ({y : R2 | ¬ (v y = 1)} ∩ S) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, w, translate]
        constructor
        · rintro ⟨hn, y, hyS, rfl⟩; rw [add_neg_cancel_right] at hn ⊢; exact ⟨hn, hyS⟩
        · rintro ⟨hn, hS⟩; exact ⟨hn, x + (-b), hS, neg_add_cancel_right x b⟩
      rw [hpre, (measurePreserving_add_right (volume : Measure R2) (-b)).measure_preimage_emb
        (MeasurableEquiv.addRight (-b)).measurableEmbedding]
      have := ae_iff.mp heq; rwa [Measure.restrict_apply hm_v] at this
    have hw_int : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F w q‖ ^ 2) volume := by
      rw [FS.translate_eq]
      have hrew : (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖fourierTranslate (-b) (FS.F v) q‖ ^ 2) =
          fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2 := by
        ext q; unfold fourierTranslate
        have hexp : ‖Complex.exp (Complex.I * ((inner ℝ q (-b) : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, one_mul]
      rwa [hrew]
    have hU : U_el_aniso γ (FS.F w) = U_el_aniso γ (FS.F v) := by
      rw [FS.translate_eq, U_el_aniso_translate]
    rw [← hU]
    exact iInf_le_of_le w (iInf_le_of_le hw (iInf_le_of_le hw_eq (iInf_le _ hw_int)))
  apply le_antisymm (hle Ω a)
  have hback := hle ((fun x => x + a) '' Ω) (-a)
  have heq : (fun x : R2 => x + (-a)) '' ((fun x => x + a) '' Ω) = Ω := by
    ext x; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ => by rwa [add_neg_cancel_right] at hyx ▸ hy,
           fun hx => ⟨x + a, ⟨x, hx, rfl⟩, add_neg_cancel_right x a⟩⟩
  rwa [heq] at hback

/-- Exact linear scaling of `K_anisoENN`: $K_{\mathrm{aniso}}(\lambda \Omega) = \lambda K_{\mathrm{aniso}}(\Omega)$. -/
theorem K_anisoENN_scale (FS : FourierScaling2D) {γ : R2 → ℝ}
    (hγ_pos : ∀ q, 0 < γ q)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    (Ω : Set R2) {lam : ℝ} (hlam : 0 < lam) :
    K_anisoENN FS γ ((fun x => lam • x) '' Ω) = ENNReal.ofReal lam * K_anisoENN FS γ Ω := by
  have hle : ∀ (S : Set R2) {t : ℝ} (ht : 0 < t),
      K_anisoENN FS γ ((fun x => t • x) '' S) ≤ ENNReal.ofReal t * K_anisoENN FS γ S := by
    intro S t ht
    unfold K_anisoENN
    rw [mul_left_comm (ENNReal.ofReal t) 2]
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun v => ?_
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun hv => ?_
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun heq => ?_
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun hint => ?_
    let w : R2 → ℝ := dilate t⁻¹ v
    have hw : FiniteField w := (dilation_motion (inv_pos.mpr ht)).finite hv
    have hw_eq : ∀ᵐ x ∂volume.restrict ((fun x => t • x) '' S), w x = 1 := by
      rw [ae_iff]
      have hm_w : MeasurableSet {x : R2 | ¬ (w x = 1)} := (measurableSet_eq_fun hw.1 measurable_const).compl
      have hm_v : MeasurableSet {x : R2 | ¬ (v x = 1)} := (measurableSet_eq_fun hv.1 measurable_const).compl
      rw [Measure.restrict_apply hm_w]
      have hpre : {x : R2 | ¬ (w x = 1)} ∩ ((fun x => t • x) '' S) =
          (fun x : R2 => t⁻¹ • x) ⁻¹' ({y : R2 | ¬ (v y = 1)} ∩ S) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, w, dilate]
        constructor
        · rintro ⟨hn, y, hyS, rfl⟩; rw [inv_smul_smul₀ ht.ne'] at hn ⊢; exact ⟨hn, hyS⟩
        · rintro ⟨hn, hS⟩; exact ⟨hn, t⁻¹ • x, hS, smul_inv_smul₀ ht.ne' x⟩
      rw [hpre]
      have h0 : volume ({y : R2 | ¬ (v y = 1)} ∩ S) = 0 := by
        have := ae_iff.mp heq; rwa [Measure.restrict_apply hm_v] at this
      exact (Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr ht).ne').preimage_null h0
    have hw_int : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F w q‖ ^ 2) volume := by
      rw [FS.dilate_eq v t⁻¹ (inv_pos.mpr ht)]
      have hrew : (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖fourierDilate t⁻¹ (FS.F v) q‖ ^ 2) =
          fun q : R2 => t ^ 3 * ((1 / (2 * Real.pi) ^ 2) * (‖t • q‖ / γ (t • q)) * ‖FS.F v (t • q)‖ ^ 2) := by
        ext q; unfold fourierDilate
        rw [inv_inv, hγ_hom t ht q, norm_smul, Real.norm_of_nonneg ht.le, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (t⁻¹) ^ 2), inv_pow, inv_inv, mul_pow]
        field_simp [ht.ne', (hγ_pos q).ne']
      rw [hrew]; exact (hint.comp_smul ht.ne').const_mul (t ^ 3)
    have hU_eq : U_el_aniso γ (FS.F w) = t * U_el_aniso γ (FS.F v) := by
      rw [FS.dilate_eq v t⁻¹ (inv_pos.mpr ht), U_el_aniso_dilate hγ_hom (FS.F v) (inv_pos.mpr ht), inv_inv]
    calc (⨅ (u : R2 → ℝ) (_ : FiniteField u) (_ : ∀ᵐ x ∂volume.restrict ((fun x => t • x) '' S), u x = 1)
            (_ : Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) volume),
            ENNReal.ofReal (U_el_aniso γ (FS.F u)))
        ≤ ENNReal.ofReal (U_el_aniso γ (FS.F w)) :=
          iInf_le_of_le w (iInf_le_of_le hw (iInf_le_of_le hw_eq (iInf_le _ hw_int)))
      _ = ENNReal.ofReal t * ENNReal.ofReal (U_el_aniso γ (FS.F v)) := by
          rw [hU_eq, ENNReal.ofReal_mul ht.le]
  apply le_antisymm (hle Ω hlam)
  have hback := hle ((fun x => lam • x) '' Ω) (inv_pos.mpr hlam)
  have hset_eq : (fun x : R2 => lam⁻¹ • x) '' ((fun x => lam • x) '' Ω) = Ω := by
    ext x; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ => by rw [inv_smul_smul₀ hlam.ne'] at hyx; exact hyx ▸ hy,
           fun hx => ⟨lam • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ hlam.ne' x⟩⟩
  rw [hset_eq] at hback
  have hmul := mul_le_mul_of_nonneg_left hback (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal lam)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hlam.le, mul_inv_cancel₀ hlam.ne', ENNReal.ofReal_one, one_mul] at hmul

/-! ### Part 1: Theorem 6(a)(i) — All Anisotropic Transfers (1(a), 1(b), 1(c), 1(d), 2(a), 2(b), 5(a), 5(b)) -/

/-- **Anisotropic Signorini contact pressure structure** (exact anisotropic twin of `ContactPressure`
in `Proofs/ContactPressure.lean`): stores the quasi-continuous finite-energy displacement `u`,
the compactly supported finite positive contact pressure measure `p`, contact coincidence
`u = d - h` `p`-a.e., and the weak anisotropic equilibrium pairing
`B_el_aniso γ (FS.F u) (FS.F v) = ∫ v dp` for all finite-energy quasi-continuous test fields `v`. -/
structure AnisoContactPressure (FS : FourierScaling2D) (γ : R2 → ℝ) (d : ℝ)
    (h u : R2 → ℝ) (p : Measure R2) : Prop where
  field : FiniteField u
  quasi : HalfQuasiContinuous u
  obstacle : outerHalfCap {x | u x < d - h x} = 0
  support : ∃ S : Set R2, IsCompact S ∧ ∀ᵐ x ∂p, x ∈ S
  contact : ∀ᵐ x ∂p, u x = d - h x
  weak : ∀ v : R2 → ℝ, FiniteField v → HalfQuasiContinuous v →
    Integrable v p ∧ B_el_aniso γ (FS.F u) (FS.F v) = ∫ x, v x ∂p

namespace AnisoContactPressure

variable {FS : FourierScaling2D} {γ : R2 → ℝ} {d : ℝ} {h u : R2 → ℝ} {p : Measure R2} [IsFiniteMeasure p]

theorem ignores_polar (P : AnisoContactPressure FS γ d h u p) {S : Set R2}
    (hm : MeasurableSet S) (hs : outerHalfCap S = 0) : p S = 0 := by
  let v := S.indicator (fun _ => (1 : ℝ))
  have ha : ∀ᵐ x ∂volume, v x = 0 := by
    have hex : ∀ᵐ x ∂volume, x ∉ S := ae_iff.mpr (by simpa using volume_zero_of_polar hs)
    filter_upwards [hex] with x hx; exact Set.indicator_of_notMem hx _
  have hq : HalfQuasiContinuous v := by
    intro ε hε
    obtain ⟨O, ho, hsub, hlt⟩ := polar_open hs hε
    refine ⟨O, ho, hlt, (continuousOn_const (c := (0 : ℝ))).congr ?_⟩
    intro x hx; exact Set.indicator_of_notMem (fun h => hx (hsub h)) _
  have hv : FiniteField v := by
    have hm' : Measurable v := measurable_const.indicator hm
    refine ⟨hm', ?_, ?_⟩
    · rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ENNReal) ≤ 4),
        eLpNorm_congr_ae (show v =ᵐ[volume] (0 : R2 → ℝ) from ha)]; simp
    suffices gagliardoEnergyENN univ v = 0 by rw [this]; exact ENNReal.zero_lt_top
    unfold gagliardoEnergyENN; rw [Measure.restrict_univ]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ha] with x hx
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ha] with y hy; simp [hx, hy]
  have hzero_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
  have hF0 : FS.F (0 : R2 → ℝ) = 0 := by
    rw [FS.eq_fourierTransform2D 0 (integrable_zero _ _ _)]
    ext q; simp [fourierTransform2D]
  have hz : B_el_aniso γ (FS.F u) (FS.F v) = 0 := by
    rw [B_el_aniso_congr_ae FS γ P.field P.field hv hzero_ff EventuallyEq.rfl ha, hF0]
    unfold B_el_aniso; simp
  have he := (P.weak v hv hq).2
  unfold v at he
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one, hz] at he
  exact (measureReal_eq_zero_iff).mp he.symm

theorem compact_integral (P : AnisoContactPressure FS γ d h u p) {f : R2 → ℝ} (hf : Continuous f) :
    Integrable f p := by
  obtain ⟨S, hS, hp⟩ := P.support
  have hi : IntegrableOn f S p := hf.continuousOn.integrableOn_compact hS
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hp] at hi

omit [IsFiniteMeasure p] in
theorem work (P : AnisoContactPressure FS γ d h u p) :
    (∫ x, d - h x ∂p) = 2 * U_el_aniso γ (FS.F u) := by
  rw [← integral_congr_ae P.contact, ← (P.weak u P.field P.quasi).2, B_el_aniso_self]

theorem minimum {γ_min : ℝ} (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    (P : AnisoContactPressure FS γ d h u p) (hh : Continuous h)
    {v : R2 → ℝ} (hv : FiniteField v) (hq : HalfQuasiContinuous v)
    (ho : outerHalfCap {x | v x < d - h x} = 0) :
    U_el_aniso γ (FS.F u) ≤ U_el_aniso γ (FS.F v) := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hz := P.ignores_polar (measurableSet_lt hv.1 (measurable_const.sub hh.measurable)) ho
  have hle : u ≤ᵐ[p] v := by
    filter_upwards [P.contact, show ∀ᵐ x ∂p, ¬ v x < d - h x from ae_iff.mpr (by
      simpa only [not_not, Pi.sub_apply] using hz)] with x hx hnv
    exact hx.le.trans (le_of_not_gt hnv)
  obtain ⟨hi, hb⟩ := P.weak v hv hq
  obtain ⟨hi', hb'⟩ := P.weak u P.field P.quasi
  have hB_le : 2 * U_el_aniso γ (FS.F u) ≤ B_el_aniso γ (FS.F u) (FS.F v) := by
    rw [← B_el_aniso_self, hb', hb]; exact integral_mono_ae hi' hi hle
  have hcs := B_el_aniso_cauchy_schwarz FS hγ_pos P.field hv
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge P.field)
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv)
    (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge P.field hv)
  have hUu := U_el_aniso_nonneg hγ_pos (FS.F u)
  have hUv := U_el_aniso_nonneg hγ_pos (FS.F v)
  nlinarith [sq_nonneg (U_el_aniso γ (FS.F u) - U_el_aniso γ (FS.F v))]

theorem test_motion {E γ_min : ℝ} {hE : 0 < E} (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (D : FractionalSobolevData E hE)
    (P : AnisoContactPressure FS γ d h u p) (hh : Continuous h)
    {T : R2 → R2} {r : ℝ} (M : Motion T r) :
    (∫ x, d - h (T x) ∂p) ≤ U_el_aniso γ (FS.F u) + U_el_aniso γ (FS.F (u ∘ T)) := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  let v := u ∘ T
  have hv : FiniteField v := M.finite P.field
  obtain ⟨hi, hpair⟩ := P.weak v hv (M.quasi D P.quasi)
  have hm : MeasurableSet {x | u x < d - h x} :=
    measurableSet_lt P.field.1 (measurable_const.sub hh.measurable)
  have hz : p (T ⁻¹' {x | u x < d - h x}) = 0 :=
    P.ignores_polar (hm.preimage M.cont.measurable) (M.polar D P.obstacle)
  have hle : (fun x => d - h (T x)) ≤ᵐ[p] v := by
    have hge : ∀ᵐ x ∂p, ¬ u (T x) < d - h (T x) := by
      rw [ae_iff]
      have hset : {a : R2 | ¬ ¬ u (T a) < d - h (T a)} = T ⁻¹' {x | u x < d - h x} := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_preimage, not_not]
      rw [hset]; exact hz
    exact hge.mono fun _ hx => le_of_not_gt hx
  have hB_le : B_el_aniso γ (FS.F u) (FS.F v) ≤ U_el_aniso γ (FS.F u) + U_el_aniso γ (FS.F v) := by
    have hcs := B_el_aniso_cauchy_schwarz FS hγ_pos P.field hv
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge P.field)
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv)
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge P.field hv)
    have hUu := U_el_aniso_nonneg hγ_pos (FS.F u)
    have hUv := U_el_aniso_nonneg hγ_pos (FS.F v)
    nlinarith [sq_nonneg (U_el_aniso γ (FS.F u) - U_el_aniso γ (FS.F v))]
  exact (integral_mono_ae (P.compact_integral (continuous_const.sub (hh.comp M.cont))) hi hle).trans
    (hpair ▸ hB_le)

theorem variation (P : AnisoContactPressure FS γ d h u p)
    (F G : ℝ → R2 → ℝ) (a : ℝ) {J : Set ℝ}
    (hJ : J ∈ 𝓝 a) (hj : IsCompact J)
    (hF : ∀ t, Continuous (F t)) (hG : ContinuousOn G.uncurry (J ×ˢ univ))
    (hg : Continuous (G a))
    (hd : ∀ t ∈ J, ∀ x : R2, HasDerivAt (fun s => F s x) (G t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂p) (∫ x, G a x ∂p) a := by
  obtain ⟨S, hS, hp⟩ := P.support
  obtain ⟨C, hC⟩ := (hj.prod hS).exists_bound_of_continuousOn
    (hG.mono (Set.prod_mono Subset.rfl (subset_univ S)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C) hJ (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (P.compact_integral (hF a)) hg.aestronglyMeasurable
    (hp.mono fun x hx t ht => hC (t, x) ⟨ht, hx⟩) (integrable_const C)
    (Eventually.of_forall fun x t ht => hd t ht x)).2

theorem radial_work {E γ_min : ℝ} {hE : 0 < E} (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    (D : FractionalSobolevData E hE) (P : AnisoContactPressure FS γ d h u p)
    (hh : Continuous h) (hd : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hg : Continuous (fun x => fderiv ℝ h x x)) :
    U_el_aniso γ (FS.F u) = ∫ x, fderiv ℝ h x x ∂p := by
  let g := fun t : ℝ => U_el_aniso γ (FS.F u) + t⁻¹ * U_el_aniso γ (FS.F u) - ∫ x, d - h (t • x) ∂p
  have hmin : IsLocalMin g 1 := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
    have h0 : g 1 = 0 := by simp [g, P.work]; ring
    rw [h0]
    have ht_m := P.test_motion hγ_min hγ_meas hγ_ge D hh (dilation_motion ht)
    have hU : U_el_aniso γ (FS.F (dilate t u)) = t⁻¹ * U_el_aniso γ (FS.F u) := by
      rw [FS.dilate_eq u t ht, U_el_aniso_dilate hγ_hom (FS.F u) ht]
    dsimp only [g]
    have hcomp : u ∘ (fun x : R2 => t • x) = dilate t u := rfl
    rw [hcomp, hU] at ht_m; linarith
  have hI : HasDerivAt (fun t : ℝ => ∫ x, d - h (t • x) ∂p) (-(∫ x, fderiv ℝ h x x ∂p)) 1 := by
    have hJ : Set.Icc ((1 : ℝ) / 2) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hv := P.variation (fun t x => d - h (t • x))
      (fun t x => -(fderiv ℝ h (t • x) (t • x) / t)) 1 hJ isCompact_Icc
      (fun t => continuous_const.sub (hh.comp (continuous_const_smul t)))
      (by
        have hcomp : ContinuousOn (fun q : ℝ × R2 => fderiv ℝ h (q.1 • q.2) (q.1 • q.2)) (Set.Icc (1 / 2) 2 ×ˢ univ) :=
          hg.continuousOn.comp (continuous_fst.smul continuous_snd).continuousOn (mapsTo_univ _ _)
        exact (hcomp.div continuous_fst.continuousOn (fun q hq => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hq.1.1))).neg)
      (by
        have h1 : (fun x : R2 => -(fderiv ℝ h ((1 : ℝ) • x) ((1 : ℝ) • x) / 1)) = fun x => -(fderiv ℝ h x x) := by
          ext x; simp
        rw [h1]; exact hg.neg)
      (fun t ht x => ((ContactPressure.radial_deriv (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht.1) x hd).const_sub d))
    simpa only [one_smul, div_one, integral_neg] using hv
  have hg_d : HasDerivAt g (-(U_el_aniso γ (FS.F u)) + ∫ x, fderiv ℝ h x x ∂p) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => U_el_aniso γ (FS.F u) + t⁻¹ * U_el_aniso γ (FS.F u))
        (-(U_el_aniso γ (FS.F u))) 1 := by
      simpa using ((hasDerivAt_inv one_ne_zero).mul_const (U_el_aniso γ (FS.F u))).const_add (U_el_aniso γ (FS.F u))
    simpa [sub_neg_eq_add] using h1.fun_sub hI
  linarith [hmin.hasDerivAt_eq_zero hg_d]

theorem horizontal {E γ_min : ℝ} {hE : 0 < E} (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (D : FractionalSobolevData E hE)
    (P : AnisoContactPressure FS γ d h u p) (hh : ContDiff ℝ 1 h) (z : R2) :
    (∫ x, fderiv ℝ h x z ∂p) = 0 := by
  let g := fun t : ℝ => 2 * U_el_aniso γ (FS.F u) - ∫ x, d - h (x + t • z) ∂p
  have hmin : IsLocalMin g 0 := by
    refine Eventually.of_forall fun t => ?_
    have h0 : g 0 = 0 := by simp [g, P.work]
    rw [h0]
    have ht := P.test_motion hγ_min hγ_meas hγ_ge D hh.continuous (translation_motion (t • z))
    have hcomp : u ∘ (fun x : R2 => x + t • z) = translate (t • z) u := rfl
    have hU : U_el_aniso γ (FS.F (translate (t • z) u)) = U_el_aniso γ (FS.F u) := by
      rw [FS.translate_eq, U_el_aniso_translate]
    rw [hcomp, hU] at ht; dsimp only [g]; linarith
  have hI : HasDerivAt (fun t : ℝ => ∫ x, d - h (x + t • z) ∂p) (-(∫ x, fderiv ℝ h x z ∂p)) 0 := by
    have hJ : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hfc : Continuous (fun x : R2 => fderiv ℝ h x z) :=
      (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hv := P.variation (fun t x => d - h (x + t • z))
      (fun t x => -(fderiv ℝ h (x + t • z) z)) 0 hJ isCompact_Icc
      (fun t => continuous_const.sub (hh.continuous.comp (continuous_id.add continuous_const)))
      (hfc.continuousOn.comp (continuous_snd.add (continuous_fst.smul continuous_const)).continuousOn
        (mapsTo_univ _ _)).neg
      (by simpa using hfc.neg)
      (fun t _ x => by
        have h1 : HasDerivAt (fun s : ℝ => x + s • z) z t := by
          simpa using ((hasDerivAt_id' t).smul_const z).const_add x
        exact ((hh.differentiable one_ne_zero (x + t • z)).hasFDerivAt.comp_hasDerivAt t h1).const_sub d)
    simpa only [zero_smul, add_zero, integral_neg] using hv
  have hg_d : HasDerivAt g (∫ x, fderiv ℝ h x z ∂p) 0 := by
    simpa [sub_neg_eq_add] using (hasDerivAt_const (0 : ℝ) (2 * U_el_aniso γ (FS.F u))).fun_sub hI
  exact hmin.hasDerivAt_eq_zero hg_d

end AnisoContactPressure

namespace Paper

/-- Local minimum in the ambient energy topology, anisotropic energy. -/
def AnisoEnergyMinimum (FS : FourierScaling2D) (γ : R2 → ℝ) (E d : ℝ) (A : Set ℝ)
    (φ : ℝ → ℝ) (u h : R2 → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ v : R2 → ℝ, FiniteField v →
    (∀ᵐ x ∂volume, v x + h x - d ∈ A) →
    Integrable (fun x => φ (v x + h x - d)) volume →
    U_el E (fun x => v x - u x) < η →
    U_el_aniso γ (FS.F u) + Phi_cohesive φ u h d ≤ U_el_aniso γ (FS.F v) + Phi_cohesive φ v h d

open Cohesive in
/-- Theorem 6(a), dilation. Both alternatives of the paper, a minimizer in the energy
topology or a dilation-stationary state, with the chain rule derived. -/
theorem thm_6a_dilation (FS : FourierScaling2D) {γ : R2 → ℝ}
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {E d ε : ℝ} (hε : 0 < ε) (he : ε < 1/2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hu : FiniteField u) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, u y + h (t⁻¹ • y) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      ‖deriv φ (u y + h (t⁻¹ • y) - d) * fderiv ℝ h (t⁻¹ • y) y‖ ≤ B y)
    (hs : AnisoEnergyMinimum FS γ E d A φ u h ∨ HasDerivAt (fun t : ℝ =>
      U_el_aniso γ (FS.F (dilate t u)) + Phi_cohesive φ (dilate t u) h d) 0 1) :
    U_el_aniso γ (FS.F u) - ∫ x, (-deriv φ (u x + h x - d)) * fderiv ℝ h x x =
      2 * U_adh φ u h d := by
  let F := fun t : ℝ => fun y : R2 => φ (u y + h (t⁻¹ • y) - d)
  let G := fun t : ℝ => fun y : R2 =>
    deriv φ (u y + h (t⁻¹ • y) - d) * (-(t⁻¹^2*fderiv ℝ h (t⁻¹ • y) y))
  have hcd := hh.continuous_fderiv one_ne_zero
  have hgap : Measurable (fun x => u x+h x-d) :=
    (hu.1.add hh.continuous.measurable).sub measurable_const
  have hF (t : ℝ) : Measurable (F t) := hm.comp
    ((hu.1.add (hh.continuous.measurable.comp (by fun_prop))).sub measurable_const)
  have hG : AEStronglyMeasurable (fun x => deriv φ (u x+h x-d) * (-(fderiv ℝ h x x))) volume :=
    (((measurable_deriv φ).comp hgap).mul
      (hcd.clm_apply continuous_id).measurable.neg).aestronglyMeasurable
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      HasDerivAt (fun s => F s y) (G t y) t := by
    filter_upwards [hwall] with y hy t ht
    exact radial_chain ((by norm_num : (0:ℝ) < 1/2).trans (pos_near_one he ht)) hh y (hp _ (hy t ht))
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, ‖G t y‖ ≤ 4*B y := by
    filter_upwards [hdom] with y hy t ht
    have ht' := pos_near_one he ht
    have hpos : 0 < t := by linarith
    have ht2 : t⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hpos]; linarith
    have ht4 : t⁻¹^2 ≤ 4 := by nlinarith [inv_pos.mpr hpos]
    unfold G
    rw [norm_mul,norm_neg,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_left_comm,
      ← norm_mul]
    exact mul_le_mul ht4 (hy t ht) (norm_nonneg _) (by norm_num)
  have hmb := hb.const_mul 4
  have hx : ∀ᶠ t in 𝓝 1, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t => (hF t).aestronglyMeasurable
  have hev : (fun t : ℝ => U_el_aniso γ (FS.F (dilate t u)) + Phi_cohesive φ (dilate t u) h d)
      =ᶠ[𝓝 (1 : ℝ)]
      (fun t : ℝ => U_el_aniso γ (fourierDilate t (FS.F u)) + Phi_cohesive φ (dilate t u) h d) := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
    rw [FS.dilate_eq u t ht]
  rcases hs with ⟨η, hη, hmin⟩ | hst
  · have hall := near_integrable hε (by simpa [F] using hi : Integrable (F 1) volume)
      hmb hF hdiff hbound
    have hloc : IsLocalMin (fun t : ℝ =>
        U_el_aniso γ (FS.F (dilate t u)) + Phi_cohesive φ (dilate t u) h d) 1 := by
      filter_upwards [Metric.ball_mem_nhds (1:ℝ) hε,
        (strong_energy_dilate hu E).eventually (gt_mem_nhds hη)] with t ht hnear
      have hpt : 0 < t := (by norm_num : (0:ℝ) < 1/2).trans (pos_near_one he ht)
      have hone : dilate 1 u = u := by ext x; simp [dilate]
      rw [hone]
      refine hmin _ ((dilation_motion hpt).finite hu) ?_ ?_ hnear
      · filter_upwards [(Measure.quasiMeasurePreserving_smul volume hpt.ne').ae hwall] with x hx
        simpa [dilate,inv_smul_smul₀ hpt.ne'] using hx t ht
      · simpa [F, dilate,inv_smul_smul₀ hpt.ne'] using (hall t ht).comp_smul hpt.ne'
    exact theorem_6a_aniso_virial_localMin hγ_hom hε (fun _ => rfl) hx hi hG hmb hbound hdiff
      (hloc.congr hev)
  · exact theorem_6a_aniso_virial hγ_hom (fun _ => rfl)
      (hasDerivAt_Phi_dilate_integral hε hx hi hG hmb hbound hdiff)
      (hst.congr_of_eventuallyEq hev.symm)

open Cohesive in
/-- Force balance for translations of an anisotropic equilibrium, and
the same virial identity with the origin shifted by v. -/
theorem thm_6a_translation (FS : FourierScaling2D) {γ : R2 → ℝ} {E d ε : ℝ} (hε : 0 < ε) (v : R2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hu : FiniteField u) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε, u y + h (y-t • v) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε,
      ‖deriv φ (u y + h (y-t • v) - d) * fderiv ℝ h (y-t • v) v‖ ≤ B y)
    (hs : AnisoEnergyMinimum FS γ E d A φ u h ∨
      HasDerivAt (fun t : ℝ => U_el_aniso γ (FS.F (translate (t • v) u)) + Phi_cohesive φ (translate (t • v) u) h d) 0 0) :
    let p := fun x => -deriv φ (u x + h x - d)
    Integrable (fun x => p x * fderiv ℝ h x v) volume ∧
    (∫ x, p x * fderiv ℝ h x v) = 0 ∧
    (Integrable (fun x => p x * fderiv ℝ h x x) volume →
      U_el_aniso γ (FS.F u) - (∫ x, p x * fderiv ℝ h x x) = 2 * U_adh φ u h d →
      U_el_aniso γ (FS.F u) - (∫ x, p x * fderiv ℝ h x (x-v)) = 2 * U_adh φ u h d) := by
  intro p
  let F := fun t : ℝ => fun y : R2 => φ (u y + h (y-t • v) - d)
  let G := fun t : ℝ => fun y : R2 =>
    deriv φ (u y + h (y-t • v) - d) * (-(fderiv ℝ h (y-t • v) v))
  have hcd := hh.continuous_fderiv one_ne_zero
  have hgap : Measurable (fun x => u x+h x-d) := (hu.1.add hh.continuous.measurable).sub measurable_const
  have hF (t : ℝ) : Measurable (F t) := hm.comp
    ((hu.1.add (hh.continuous.measurable.comp (by fun_prop))).sub measurable_const)
  have hG : AEStronglyMeasurable (fun x => deriv φ (u x+h x-d) * (-(fderiv ℝ h x v))) volume :=
    (((measurable_deriv φ).comp hgap).mul
      (hcd.clm_apply continuous_const).measurable.neg).aestronglyMeasurable
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε,
      HasDerivAt (fun s => F s y) (G t y) t := by
    filter_upwards [hwall] with y hy t ht
    exact translation_chain hh v y (hp _ (hy t ht))
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0:ℝ) ε, ‖G t y‖ ≤ B y := by
    simpa only [G,mul_neg,norm_neg] using hdom
  have hx : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t => (hF t).aestronglyMeasurable
  have htmp : Integrable (G 0) volume :=
    hb.mono' (by simpa [G] using hG) (hbound.mono fun _ h => h 0 (Metric.mem_ball_self hε))
  have hint : Integrable (fun x => p x * fderiv ℝ h x v) volume := by
    simpa [p,G,neg_mul] using htmp
  have hphi : ∀ t : ℝ, Phi_cohesive φ (translate (t • v) u) h d = ∫ y : R2, F t y := fun t => by
    unfold Phi_cohesive translate F
    simpa only [add_sub_cancel_right] using integral_add_right_eq_self (μ := (volume : Measure R2))
      (fun y : R2 => φ (u y + h (y - t • v) - d)) (t • v)
  have hd : HasDerivAt (fun t : ℝ => U_el_aniso γ (FS.F (translate (t • v) u)) +
      Phi_cohesive φ (translate (t • v) u) h d) (∫ x : R2, p x * fderiv ℝ h x v) 0 := by
    simp_rw [hphi, FS.translate_eq, U_el_aniso_translate]
    simpa [F,p,neg_mul,mul_neg] using
      (hasDerivAt_Phi_translate_integral v hε hx hi hG hb hbound hdiff).const_add (U_el_aniso γ (FS.F u))
  have hbal : (∫ x, p x * fderiv ℝ h x v) = 0 := by
    rcases hs with ⟨η,hη,hmin⟩ | hst
    · have hall := near_integrable hε (by simpa [F] using hi : Integrable (F 0) volume)
        hb hF hdiff hbound
      have hl : IsLocalMin (fun t : ℝ => U_el_aniso γ (FS.F (translate (t • v) u)) +
          Phi_cohesive φ (translate (t • v) u) h d) 0 := by
        filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε,
          (strong_energy_translate hu E v).eventually (gt_mem_nhds hη)] with t ht hnear
        have hzero : translate ((0:ℝ) • v) u = u := by ext x; simp [translate]
        rw [hzero]
        refine hmin _ ((translation_motion (t • v)).finite hu) ?_ ?_ hnear
        · filter_upwards [(measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae hwall]
            with x hx'
          simpa [translate] using hx' t ht
        · simpa [translate,F,Function.comp_def] using
            (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable (hall t ht)
      exact hl.hasDerivAt_eq_zero hd
    · exact hd.unique hst
  refine ⟨hint, hbal, fun h₁ h₂ => ?_⟩
  simp_rw [map_sub, mul_sub]
  rw [integral_sub h₁ hint, hbal, sub_zero]; exact h₂

/-- Homogeneous cohesive virial at a minimum or a stationary state. -/
theorem thm_6a_homogeneous_equilibrium (FS : FourierScaling2D) {γ : R2 → ℝ}
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {E d ε : ℝ} (hε : 0 < ε) (he : ε < 1/2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hu : FiniteField u) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, u y + h (t⁻¹ • y) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      ‖deriv φ (u y + h (t⁻¹ • y) - d) * fderiv ℝ h (t⁻¹ • y) y‖ ≤ B y)
    (hs : AnisoEnergyMinimum FS γ E d A φ u h ∨ HasDerivAt (fun t : ℝ =>
      U_el_aniso γ (FS.F (dilate t u)) + Phi_cohesive φ (dilate t u) h d) 0 1)
    {α : ℝ} (heuler : ∀ x : R2, x ≠ 0 → fderiv ℝ h x x = α * h x) :
    U_el_aniso γ (FS.F u) - α * ∫ x : R2, (-deriv φ (u x + h x - d)) * h x = 2 * U_adh φ u h d := by
  have hv := thm_6a_dilation FS hγ_hom hε he hu hh hm hp hi hb hwall hdom hs
  rw [← integral_const_mul, ← hv]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x : R2 ∂volume, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
  rw [heuler x hx]; ring

/-- **Theorem 6(a)(i) — 1(a) Anisotropic Cohesive Virial Law & Horizontal Force Balance (Non-$L^1$):**
Derives BOTH the dilation virial $U_{\mathrm{el}}^{\mathrm{aniso}}[u] - \int p (\mathbf{x}\cdot\nabla h) = 2 U_{\mathrm{adh}}[u]$
AND the horizontal force balance $\int p (\mathbf{a}\cdot\nabla h) = 0$ directly via dominated convergence. -/
theorem thm_6a_cohesive_virial_and_trans (FS : FourierScaling2D) {γ : R2 → ℝ}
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
      (fun lam : ℝ => U_el_aniso γ (FS.F (dilate lam u)) + Phi_cohesive φ (dilate lam u) h d) 1) :
    U_el_aniso γ (FS.F u) - ∫ x : R2, p x * fderiv ℝ h x x = 2 * U_adh φ u h d ∧
    (∀ (a : R2) (bound_t : R2 → ℝ),
      (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun y : R2 => φ (u y + h (y - t • a) - d)) volume) →
      AEStronglyMeasurable (fun y : R2 => deriv φ (u y + h y - d) * (-(fderiv ℝ h y a))) volume →
      Integrable bound_t volume →
      (∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
        ‖deriv φ (u y + h (y - t • a) - d) * (-(fderiv ℝ h (y - t • a) a))‖ ≤ bound_t y) →
      (∀ᵐ y : R2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
        HasDerivAt (fun s : ℝ => φ (u y + h (y - s • a) - d))
          (deriv φ (u y + h (y - t • a) - d) * (-(fderiv ℝ h (y - t • a) a))) t) →
      IsLocalMin (fun t : ℝ => U_el_aniso γ (FS.F (translate (t • a) u)) +
        Phi_cohesive φ (translate (t • a) u) h d) 0 →
      ∫ x : R2, p x * fderiv ℝ h x a = 0) := by
  constructor
  · have hloc' : IsLocalMin
        (fun lam : ℝ => U_el_aniso γ (fourierDilate lam (FS.F u)) + Phi_cohesive φ (dilate lam u) h d) 1 := by
      have hev : (fun lam : ℝ => U_el_aniso γ (FS.F (dilate lam u)) + Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
          (fun lam : ℝ => U_el_aniso γ (fourierDilate lam (FS.F u)) + Phi_cohesive φ (dilate lam u) h d) := by
        filter_upwards [eventually_gt_nhds zero_lt_one] with lam hlam
        rw [FS.dilate_eq u lam hlam]
      exact h_loc_min.congr hev
    exact theorem_6a_aniso_virial_localMin hγ_hom hε hp h_meas h_int_phi h_meas' h_bound_int h_dom h_diff hloc'
  · intro a bound_t h_mt h_mt' h_bt h_domt h_difft hmin_t
    have hphi_shift : ∀ t : ℝ, Phi_cohesive φ (translate (t • a) u) h d =
        ∫ y : R2, φ (u y + h (y - t • a) - d) := fun t => by
      unfold Phi_cohesive translate
      have h := integral_add_right_eq_self (μ := (volume : Measure R2))
        (fun y : R2 => φ (u y + h (y - t • a) - d)) (t • a)
      simpa only [add_sub_cancel_right] using h
    have h_int0 : Integrable (fun y : R2 => φ (u y + h (y - (0 : ℝ) • a) - d)) volume := by
      simpa using h_int_phi
    have h_dct := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) hε)
      h_mt h_int0 (by simpa using h_mt') h_domt h_bt h_difft).2
    have hphi_d : HasDerivAt (fun t : ℝ => Phi_cohesive φ (translate (t • a) u) h d)
        (∫ x : R2, p x * fderiv ℝ h x a) 0 := by
      simp_rw [hphi_shift]
      convert h_dct using 1
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [zero_smul, sub_zero, hp y]; ring
    have hU_const : ∀ t : ℝ, U_el_aniso γ (FS.F (translate (t • a) u)) = U_el_aniso γ (FS.F u) := fun t => by
      rw [FS.translate_eq, U_el_aniso_translate]
    have hd : HasDerivAt (fun t : ℝ => U_el_aniso γ (FS.F (translate (t • a) u)) +
        Phi_cohesive φ (translate (t • a) u) h d) (∫ x : R2, p x * fderiv ℝ h x a) 0 := by
      simp_rw [hU_const]
      simpa using hphi_d.const_add (U_el_aniso γ (FS.F u))
    exact hmin_t.hasDerivAt_eq_zero hd

/-- **Theorem 6(a)(i) — 1(b) Complete Anisotropic Signorini Pressure & Scaling Laws:**
Proves ALL FIVE parts of Theorem 1(b) directly on `U_el_aniso` and `AnisoContactPressure`:
1. $U_{\mathrm{el}}^{\mathrm{aniso}}[u] = \int \mathbf{x}\cdot\nabla h\,dp$;
2. Load identity $\int (2\mathbf{x}\cdot\nabla h + h)\,dp = F d$ with total load $F = p(\mathbb{R}^2)$;
3. Horizontal balance $\int \mathbf{z}\cdot\nabla h\,dp = 0$ for $C^1$ profiles;
4. Homogeneous virial $U_{\mathrm{el}}^{\mathrm{aniso}}[u] = \frac{\alpha}{2\alpha+1} F d$;
5. Exact power-law scaling $U_{\mathrm{el}}^{\mathrm{aniso}}[u] = d^{2+1/\alpha} U_{\mathrm{el}}^{\mathrm{aniso}}[v]$
   and $F(d) = d^{1+1/\alpha} F(1)$! -/
theorem thm_6a_signorini_complete (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min d : ℝ}
    {hE : 0 < E} (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    (D : FractionalSobolevData E hE)
    {h u : R2 → ℝ} (hh : Continuous h)
    (hd : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hg : Continuous (fun x => fderiv ℝ h x x))
    {p : Measure R2} [IsFiniteMeasure p] (P : AnisoContactPressure FS γ d h u p) :
    U_el_aniso γ (FS.F u) = (∫ x, fderiv ℝ h x x ∂p) ∧
    (∫ x, 2 * fderiv ℝ h x x + h x ∂p) = p.real univ * d ∧
    (ContDiff ℝ 1 h → ∀ z : R2, (∫ x, fderiv ℝ h x z ∂p) = 0) ∧
    (∀ α : ℝ, 0 < α → (∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α * h x) →
      U_el_aniso γ (FS.F u) = α / (2 * α + 1) * p.real univ * d) ∧
    (∀ (α : ℝ) (v : R2 → ℝ) (q : Measure R2) [IsFiniteMeasure q],
      0 < d → 0 < α → (∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α * h x) →
      AnisoContactPressure FS γ 1 h v q →
      U_el_aniso γ (FS.F u) = d ^ (2 + 1 / α) * U_el_aniso γ (FS.F v) ∧
      p.real univ = d ^ (1 + 1 / α) * q.real univ) := by
  have hw := P.work
  have hi := P.compact_integral hh
  have hr := P.radial_work hγ_min hγ_meas hγ_ge hγ_hom D hh hd hg
  rw [integral_sub (integrable_const d) hi, integral_const, smul_eq_mul] at hw
  have hhom_vir : ∀ {d' : ℝ} {u' : R2 → ℝ} {p' : Measure R2} [IsFiniteMeasure p'],
      AnisoContactPressure FS γ d' h u' p' → ∀ α : ℝ, 0 < α →
      (∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α * h x) →
      U_el_aniso γ (FS.F u') = α / (2 * α + 1) * p'.real univ * d' := by
    intro d' u' p' _ P' α hα hom
    have hw' := P'.work
    have hi' := P'.compact_integral hh
    have hr' := P'.radial_work hγ_min hγ_meas hγ_ge hγ_hom D hh hd hg
    rw [integral_sub (integrable_const d') hi', integral_const, smul_eq_mul] at hw'
    have he (x : R2) : fderiv ℝ h x x = α * h x := by
      have hvar := ContactPressure.radial_deriv zero_lt_one x hd
      simp only [one_smul, div_one] at hvar
      have htrial := (Real.hasDerivAt_rpow_const (x := 1) (p := α) (Or.inl one_ne_zero)).mul_const (h x)
      simp only [Real.one_rpow, mul_one] at htrial
      exact hvar.unique (htrial.congr_of_eventuallyEq
        ((eventually_gt_nhds zero_lt_one).mono fun t ht => hom t ht x))
    simp_rw [he, integral_const_mul] at hr'
    have h2α : 2 * α + 1 ≠ 0 := by linarith
    field_simp [h2α]; linear_combination α * (-hw') + hr'
  have hcomp_aniso : ∀ {α a b c t : ℝ} {u' v' : R2 → ℝ} {p' q' : Measure R2} [IsFiniteMeasure p'],
      (∀ s : ℝ, 0 < s → ∀ x, h (s • x) = s ^ α * h x) →
      AnisoContactPressure FS γ a h u' p' → AnisoContactPressure FS γ b h v' q' →
      0 < c → 0 < t → a = c * b → c * t ^ α = 1 →
      U_el_aniso γ (FS.F u') ≤ c ^ 2 * (t⁻¹ * U_el_aniso γ (FS.F v')) := by
    intro α a b c t u' v' p' q' _ hom P' Q' hc ht ha hs
    let w := dilate t v'
    have hw_ff : FiniteField w := (dilation_motion ht).finite Q'.field
    have hqw : HalfQuasiContinuous w := (dilation_motion ht).quasi D Q'.quasi
    have hcw : FiniteField (fun x => c * w x) := by
      have he : (fun x => w x + (c - 1) * w x) = fun x => c * w x := by funext x; ring
      rw [← he]; exact hw_ff.shift hw_ff _
    have hqc : HalfQuasiContinuous (fun x => c * w x) := by
      intro ε hε; obtain ⟨O, ho, hsmall, hcont⟩ := hqw ε hε
      exact ⟨O, ho, hsmall, continuousOn_const.mul hcont⟩
    have heq : {x | c * w x < a - h x} = (fun x => t • x) ⁻¹' {x | v' x < b - h x} := by
      ext x; change c * v' (t • x) < a - h x ↔ v' (t • x) < b - h (t • x)
      conv_rhs => rw [← mul_lt_mul_iff_right₀ hc, mul_sub, hom t ht x, ← mul_assoc, hs, one_mul]
      rw [ha]
    have hmin := P'.minimum hγ_min hγ_meas hγ_ge hh hcw hqc (heq.symm ▸ (dilation_motion ht).polar D Q'.obstacle)
    refine hmin.trans_eq ?_
    have hzero_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
    have hF_c : FS.F (fun x => c * w x) =ᵐ[volume] fun q => (c : ℂ) * FS.F w q := by
      have h1 := FS.linear_ae c 0 w 0 hw_ff hzero_ff
      simpa only [zero_mul, add_zero, Complex.ofReal_zero] using h1
    have hUc : U_el_aniso γ (FS.F (fun x => c * w x)) = c ^ 2 * U_el_aniso γ (FS.F w) := by
      unfold U_el_aniso
      conv_rhs => rw [mul_left_comm (c ^ 2) (1 / 2 : ℝ), ← integral_const_mul]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hF_c] with q hq
      rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow |c|, sq_abs]; ring
    rw [hUc, FS.dilate_eq v' t ht, U_el_aniso_dilate hγ_hom (FS.F v') ht]
  refine ⟨hr, ?_, fun hC1 z => P.horizontal hγ_min hγ_meas hγ_ge D hC1 z, hhom_vir P, ?_⟩
  · rw [integral_add ((P.compact_integral hg).const_mul 2) hi, integral_const_mul]; linarith
  · intro α v q _ hd_pos hα hom Q
    let t := d ^ (1 / α)
    have ht : 0 < t := by unfold t; positivity
    have hpow : t ^ α = d := by
      unfold t; rw [← Real.rpow_mul hd_pos.le, div_mul_cancel₀ _ hα.ne', Real.rpow_one]
    have ht' : d * (t⁻¹) ^ α = 1 := by
      rw [Real.inv_rpow ht.le, hpow, mul_inv_cancel₀ hd_pos.ne']
    have h₁ := hcomp_aniso hom P Q hd_pos (inv_pos.mpr ht) (mul_one d).symm ht'
    have h₂ := hcomp_aniso hom Q P (inv_pos.mpr hd_pos) ht (inv_mul_cancel₀ hd_pos.ne').symm
      (by rw [hpow, inv_mul_cancel₀ hd_pos.ne'])
    rw [inv_inv] at h₁
    have he : U_el_aniso γ (FS.F u) = d ^ 2 * (t * U_el_aniso γ (FS.F v)) := by
      apply le_antisymm h₁
      field_simp [hd_pos.ne', ht.ne'] at h₂ ⊢; linarith
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_add hd_pos, Real.rpow_two, he, mul_assoc]
    · rw [hhom_vir P α hα hom, hhom_vir Q α hα hom] at he
      rw [Real.rpow_add hd_pos, Real.rpow_one]
      have hfac : α / (2 * α + 1) * d ≠ 0 := by positivity
      have : (α / (2 * α + 1) * d) * p.real univ = (α / (2 * α + 1) * d) * (d * t * q.real univ) := by
        linarith
      exact mul_left_cancel₀ hfac this

/-- Anisotropic two-parameter Dirichlet minimum on $\lambda_1 \Omega$ with profile $h(\lambda_2^{-1}\cdot)$. -/
noncomputable def E_twoParam_aniso (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2)
    (h : R2 → ℝ) (d lam1 lam2 : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
    Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
    (∀ᵐ x ∂volume.restrict ((fun x => lam1 • x) '' Ω), v x = d - h (lam2⁻¹ • x)) ∧
    y = U_el_aniso γ (FS.F v)}

/-- Anisotropic fixed-domain pullback minimum on $\Omega$ with profile $h(r^{-1}\cdot)$. -/
noncomputable def E_pullback_aniso (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2)
    (h : R2 → ℝ) (d r : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
    Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
    (∀ᵐ x ∂volume.restrict Ω, v x = d - h (r⁻¹ • x)) ∧
    y = U_el_aniso γ (FS.F v)}

/-- Exact two-parameter anisotropic scaling $\mathcal{E}_{\mathrm{aniso}}(\lambda_1, \lambda_2)
= \lambda_1 \varphi_{\mathrm{aniso}}(\lambda_2 / \lambda_1)$. -/
theorem E_twoParam_aniso_scale (FS : FourierScaling2D) {γ : R2 → ℝ} (hγ_pos : ∀ q, 0 < γ q)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {Ω : Set R2} (ho : IsOpen Ω) (h : R2 → ℝ) (d : ℝ) {lam1 lam2 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2)
    (hne : {y : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
      Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
      (∀ᵐ x ∂volume.restrict Ω, v x = d - h ((lam2 / lam1)⁻¹ • x)) ∧
      y = U_el_aniso γ (FS.F v)}.Nonempty) :
    E_twoParam_aniso FS γ Ω h d lam1 lam2 = lam1 * E_pullback_aniso FS γ Ω h d (lam2 / lam1) := by
  have hto : IsOpen ((fun x : R2 => lam1 • x) '' Ω) :=
    (Homeomorph.smulOfNeZero lam1 h1.ne').isOpenMap Ω ho
  have hset : {y : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
        Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
        (∀ᵐ x ∂volume.restrict ((fun x => lam1 • x) '' Ω), v x = d - h (lam2⁻¹ • x)) ∧
        y = U_el_aniso γ (FS.F v)} =
      (fun z => lam1 * z) '' {z : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
        Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
        (∀ᵐ x ∂volume.restrict Ω, v x = d - h ((lam2 / lam1)⁻¹ • x)) ∧
        z = U_el_aniso γ (FS.F v)} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨v, hv, hint, ht, rfl⟩
      let w : R2 → ℝ := dilate lam1 v
      have hw : FiniteField w := (dilation_motion h1).finite hv
      have hw_tr : ∀ᵐ x ∂volume.restrict Ω, w x = d - h ((lam2 / lam1)⁻¹ • x) := by
        apply (ae_restrict_iff' ho.measurableSet).mpr
        filter_upwards [(Measure.quasiMeasurePreserving_smul volume h1.ne').ae
          ((ae_restrict_iff' hto.measurableSet).mp ht)] with x hx hxΩ
        have heq := hx ⟨x, hxΩ, rfl⟩
        have hsc : lam2⁻¹ • (lam1 • x) = (lam2 / lam1)⁻¹ • x := by
          rw [smul_smul]; congr 1; field_simp [h1.ne', h2.ne']
        simpa [w, dilate, hsc] using heq
      have hw_int : Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F w q‖ ^ 2) volume := by
        rw [FS.dilate_eq v lam1 h1]
        have hrew : (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖fourierDilate lam1 (FS.F v) q‖ ^ 2) =
            fun q => lam1⁻¹ ^ 3 * ((1 / (2 * Real.pi) ^ 2) * (‖lam1⁻¹ • q‖ / γ (lam1⁻¹ • q)) * ‖FS.F v (lam1⁻¹ • q)‖ ^ 2) := by
          ext q; unfold fourierDilate
          rw [hγ_hom lam1⁻¹ (inv_pos.mpr h1) q, norm_smul, Real.norm_of_nonneg (inv_pos.mpr h1).le,
            norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg lam1), mul_pow]
          field_simp [h1.ne', (hγ_pos q).ne']
        rw [hrew]; exact (hint.comp_smul (inv_pos.mpr h1).ne').const_mul _
      have hU : U_el_aniso γ (FS.F w) = lam1⁻¹ * U_el_aniso γ (FS.F v) := by
        rw [FS.dilate_eq v lam1 h1, U_el_aniso_dilate hγ_hom (FS.F v) h1]
      refine ⟨U_el_aniso γ (FS.F w), ⟨w, hw, hw_int, hw_tr, rfl⟩, ?_⟩
      rw [hU]; field_simp [h1.ne']
    · rintro ⟨_, ⟨v, hv, hint, ht, rfl⟩, rfl⟩
      let w : R2 → ℝ := dilate lam1⁻¹ v
      have hw : FiniteField w := (dilation_motion (inv_pos.mpr h1)).finite hv
      have hw_tr : ∀ᵐ x ∂volume.restrict ((fun x => lam1 • x) '' Ω), w x = d - h (lam2⁻¹ • x) := by
        apply (ae_restrict_iff' hto.measurableSet).mpr
        filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr h1).ne').ae
          ((ae_restrict_iff' ho.measurableSet).mp ht)] with x hx hxΩ
        obtain ⟨z, hzΩ, rfl⟩ := hxΩ
        have heq := hx (by rwa [inv_smul_smul₀ h1.ne'])
        have hsc : (lam2 / lam1)⁻¹ • (lam1⁻¹ • (lam1 • z)) = lam2⁻¹ • (lam1 • z) := by
          rw [inv_smul_smul₀ h1.ne', smul_smul]; congr 1; field_simp [h1.ne', h2.ne']
        rwa [hsc] at heq
      have hw_int : Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F w q‖ ^ 2) volume := by
        rw [FS.dilate_eq v lam1⁻¹ (inv_pos.mpr h1)]
        have hrew : (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖fourierDilate lam1⁻¹ (FS.F v) q‖ ^ 2) =
            fun q => lam1 ^ 3 * ((1 / (2 * Real.pi) ^ 2) * (‖lam1 • q‖ / γ (lam1 • q)) * ‖FS.F v (lam1 • q)‖ ^ 2) := by
          ext q; unfold fourierDilate
          rw [inv_inv, hγ_hom lam1 h1 q, norm_smul, Real.norm_of_nonneg h1.le, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (lam1⁻¹) ^ 2), inv_pow, inv_inv, mul_pow]
          field_simp [h1.ne', (hγ_pos q).ne']
        rw [hrew]; exact (hint.comp_smul h1.ne').const_mul _
      have hU : U_el_aniso γ (FS.F w) = lam1 * U_el_aniso γ (FS.F v) := by
        rw [FS.dilate_eq v lam1⁻¹ (inv_pos.mpr h1), U_el_aniso_dilate hγ_hom (FS.F v) (inv_pos.mpr h1), inv_inv]
      exact ⟨w, hw, hw_int, hw_tr, hU.symm⟩
  let S2 : Set ℝ := {z : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
      Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
      (∀ᵐ x ∂volume.restrict Ω, v x = d - h ((lam2 / lam1)⁻¹ • x)) ∧ z = U_el_aniso γ (FS.F v)}
  have hbdd : BddBelow S2 := ⟨0, fun _ ⟨v, _, _, _, hy⟩ => hy ▸ U_el_aniso_nonneg hγ_pos _⟩
  unfold E_twoParam_aniso E_pullback_aniso; rw [hset]
  have hmono : Monotone (fun z : ℝ => lam1 * z) := fun _ _ hab => mul_le_mul_of_nonneg_left hab h1.le
  have hbdd_im : BddBelow ((fun z => lam1 * z) '' S2) := by
    obtain ⟨b, hb⟩ := hbdd; exact ⟨lam1 * b, fun _ ⟨w, hw, he⟩ => he ▸ hmono (hb hw)⟩
  change sInf ((fun z => lam1 * z) '' S2) = lam1 * sInf S2
  apply le_antisymm
  · have hinv : lam1⁻¹ * sInf ((fun z => lam1 * z) '' S2) ≤ sInf S2 := by
      refine le_csInf hne fun z hz => ?_
      have h1' := csInf_le hbdd_im ⟨z, hz, rfl⟩
      have h2' := mul_le_mul_of_nonneg_left h1' (inv_pos.mpr h1).le
      rwa [inv_mul_cancel_left₀ h1.ne'] at h2'
    have h3 := mul_le_mul_of_nonneg_left hinv h1.le
    rwa [mul_inv_cancel_left₀ h1.ne'] at h3
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩; exact hmono (csInf_le hbdd hz)

/-- **Theorem 6(a)(i) — 1(c) Complete Shifted-Origin Anisotropic Sharp-JKR Virial Law
(ZERO assumed `φ'`, full `u₀` & `g_ext` trace & minimal-energy identification, arbitrary origin `x₀`!):**
Constructs the $C^1$ trace-extension curve via `exists_C1_trace_curve`, derives the unique
anisotropic energy minimizer `u₀` ($u_0 = d - h$ a.e. on $\Omega$, $U_{\mathrm{el}}^{\mathrm{aniso}}[u_0] = \varphi_{\mathrm{aniso}}(1)$)
and extension `g_ext` ($g_{\mathrm{ext}} = r_h$ a.e. on $\Omega$), **PROVES**
`HasDerivAt (fun r => E_pullback_aniso ...) (B_el_aniso γ (FS.F u₀) (FS.F g_ext)) 1`,
and concludes the exact anisotropic sharp-JKR virial identity for EVERY shifted origin $x_0$! -/
theorem thm_6a_sharp_jkr_complete {B : Type*} [MeasurableSpace B]
    (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min γ_max w_adh d : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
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
      (fun lam1 => E_twoParam_aniso FS γ ((fun x : R2 => x - x₀) '' Ω) (fun y => h (y + x₀)) d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1) :
    ∃ (u₀ g_ext : R2 → ℝ),
      FiniteField u₀ ∧ FiniteField g_ext ∧
      (∀ᵐ x ∂volume.restrict Ω, u₀ x = d - h x) ∧
      (∀ᵐ x ∂volume.restrict Ω, g_ext x = r_h x) ∧
      U_el_aniso γ (FS.F u₀) = E_pullback_aniso FS γ Ω h d 1 ∧
      E_pullback_aniso FS γ Ω h d 1 - B_el_aniso γ (FS.F u₀) (FS.F g_ext) =
        ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB ∧
      ((∀ s : B, G_loc s = w_adh) →
        ((1 / 2) * ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = volume.real Ω) →
        E_pullback_aniso FS γ Ω h d 1 - B_el_aniso γ (FS.F u₀) (FS.F g_ext) =
          2 * w_adh * volume.real Ω) := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hγ_max : 0 < γ_max := lt_of_lt_of_le hγ_min ((hγ_ge 0).trans (hγ_le 0))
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
      convert h using 2; ext y; simp only [show (x + x₀) - (y + x₀) = x - y by abel]
    simp_rw [hinner]
    exact hmp_U.lintegral_comp_emb (MeasurableEquiv.addRight x₀).measurableEmbedding
      (fun x : R2 => ∫⁻ y in U, ENNReal.ofReal ((f x - f y) ^ 2 / ‖x - y‖ ^ 3))
  have hh₀_L2 : MemLp h₀ 2 (volume.restrict U₀) := hh_L2.comp_measurePreserving hmp_U
  have hh₀_gag : gagliardoEnergyENN U₀ h₀ < ⊤ := by dsimp only [h₀]; rw [hgag_shift h]; exact hh_gag
  have hr₀_meas : Measurable r₀ := hrh_meas.comp (measurable_id.add measurable_const)
  have hr₀_L2 : MemLp r₀ 2 (volume.restrict U₀) := hrh_L2.comp_measurePreserving hmp_U
  have hr₀_gag : gagliardoEnergyENN U₀ r₀ < ⊤ := by dsimp only [r₀]; rw [hgag_shift r_h]; exact hrh_gag
  have hray := shifted_ray_identity A ho hbdd x₀ hU hsub hh_L2 hrh_L2 hrh_meas hr
  obtain ⟨w, w', hw_tr, hw_deriv, hw'_cont, hw'1_tr⟩ :=
    exists_C1_trace_curve D hΩ₀_open hΩ₀_bdd hΩ₀_fin hU₀_open hsub₀ X₀
      hh₀_L2 hh₀_gag hr₀_meas hr₀_L2 hr₀_gag hU₀_fin hray
  -- Closed subspace K₀ = {v ∈ HdotHalf | v = 0 a.e. on Ω₀}
  let K₀ : Submodule ℝ HdotHalf := {
    carrier := {v : HdotHalf | ∀ᵐ y ∂volume.restrict Ω₀, (HdotHalf.toLp4 v : R2 → ℝ) y = 0}
    add_mem' := fun {a b} ha hb => by
      change ∀ᵐ y ∂volume.restrict Ω₀, (HdotHalf.toLp4 (a + b) : R2 → ℝ) y = 0
      rw [HdotHalf.toLp4_add]
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (HdotHalf.toLp4 a) (HdotHalf.toLp4 b)), ha, hb] with y h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, add_zero]
    zero_mem' := by
      change ∀ᵐ y ∂volume.restrict Ω₀, (HdotHalf.toLp4 0 : R2 → ℝ) y = 0
      rw [HdotHalf.toLp4_zero]
      exact ae_restrict_of_ae (Lp.coeFn_zero ℝ 4 (volume : Measure R2))
    smul_mem' := fun c {a} ha => by
      change ∀ᵐ y ∂volume.restrict Ω₀, (HdotHalf.toLp4 (c • a) : R2 → ℝ) y = 0
      rw [HdotHalf.toLp4_smul]
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (HdotHalf.toLp4 a)), ha] with y h1 h2
      rw [h1, Pi.smul_apply, h2, smul_zero]
  }
  have hK₀_closed : IsClosed (K₀ : Set HdotHalf) :=
    HdotHalf.isClosed_of_ae_closed D Ω₀ (fun _ t => t = 0) (fun _ => isClosed_singleton)
  -- Anisotropic energy functional on HdotHalf and its unique minimizer on each affine fiber w(r) + K₀!
  let Q : HdotHalf → ℝ := fun v => U_el_aniso γ (FS.F (HdotHalf.reprFunc v))
  have hfiber : ∀ r : ℝ, ∃! u : HdotHalf, u - w r ∈ K₀ ∧ ∀ v ∈ K₀, Q u ≤ Q (w r + v) := by
    intro r
    let C_r : Set HdotHalf := {u : HdotHalf | u - w r ∈ K₀}
    have hCr_cl : IsClosed C_r := hK₀_closed.preimage (continuous_id.sub continuous_const)
    have hCr_conv : Convex ℝ C_r := by
      intro x hx y hy a b ha hb hab
      change a • x + b • y - w r ∈ K₀
      have hrew : a • x + b • y - w r = a • (x - w r) + b • (y - w r) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hrew]; exact K₀.add_mem (K₀.smul_mem a hx) (K₀.smul_mem b hy)
    have hCr_ne : C_r.Nonempty := ⟨w r, by simp [C_r]⟩
    obtain ⟨u, ⟨huC, humin⟩, hu_uniq⟩ := exists_unique_aniso_minimizer_H FS hγ_min hγ_meas hγ_ge hγ_le D hCr_cl hCr_conv hCr_ne
    refine ⟨u, ⟨huC, fun v hv => humin (w r + v) (by simpa [C_r] using hv)⟩, fun u' ⟨hu'1, hu'2⟩ => ?_⟩
    exact hu_uniq u' ⟨hu'1, fun v hv => by
      have := hu'2 (v - w r) hv; rwa [add_sub_cancel] at this⟩
  classical
  let u_opt : ℝ → HdotHalf := fun r => (hfiber r).choose
  have hu_spec : ∀ r : ℝ, u_opt r - w r ∈ K₀ ∧ ∀ v ∈ K₀, Q (u_opt r) ≤ Q (w r + v) :=
    fun r => (hfiber r).choose_spec.1
  -- Show E_pullback_aniso FS γ Ω₀ h₀ d r = Q (u_opt r) for r near 1!
  have hE_eq_Q : ∀ᶠ r in 𝓝 (1 : ℝ), E_pullback_aniso FS γ Ω₀ h₀ d r = Q (u_opt r) := by
    filter_upwards [hw_tr] with r hr_tr
    have hu_tr : ∀ᵐ y ∂volume.restrict Ω₀, HdotHalf.reprFunc (u_opt r) y = d - h₀ (r⁻¹ • y) := by
      have hsub : ∀ᵐ y ∂volume.restrict Ω₀, (HdotHalf.toLp4 (u_opt r - w r) : R2 → ℝ) y = 0 := (hu_spec r).1
      rw [HdotHalf.toLp4_sub] at hsub
      filter_upwards [hr_tr, ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq (u_opt r)),
        ae_restrict_of_ae (Lp.coeFn_sub (HdotHalf.toLp4 (u_opt r)) (HdotHalf.toLp4 (w r))), hsub]
        with y h1 h2 h4 h5
      rw [h4, Pi.sub_apply] at h5
      rw [h2, sub_eq_zero.mp h5, h1]
    unfold E_pullback_aniso
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ ⟨v, _, _, _, hy⟩ => hy ▸ U_el_aniso_nonneg hγ_pos _⟩
        ⟨HdotHalf.reprFunc (u_opt r), HdotHalf.reprFunc_finiteField _,
         integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _),
         hu_tr, rfl⟩
    · refine le_csInf ⟨Q (u_opt r), HdotHalf.reprFunc (u_opt r), HdotHalf.reprFunc_finiteField _,
        integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _), hu_tr, rfl⟩ ?_
      rintro _ ⟨v, hv, _, hv_tr, rfl⟩
      obtain ⟨V, hV⟩ := HdotHalf.exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
      have hV_mem : V - w r ∈ K₀ := by
        change ∀ᵐ y ∂volume.restrict Ω₀, (HdotHalf.toLp4 (V - w r) : R2 → ℝ) y = 0
        rw [HdotHalf.toLp4_sub]
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (HdotHalf.toLp4 V) (HdotHalf.toLp4 (w r))),
          ae_restrict_of_ae hV, hv_tr, hr_tr] with y h1 h2 h4 h5
        rw [h1, Pi.sub_apply, h2, h4, h5, sub_self]
      have hmin := (hu_spec r).2 (V - w r) hV_mem
      rw [add_sub_cancel] at hmin
      have hae_v : HdotHalf.reprFunc V =ᵐ[volume] v := (HdotHalf.reprFunc_ae_eq V).trans hV
      rwa [show Q V = U_el_aniso γ (FS.F v) from U_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField V) hv hae_v] at hmin
  -- Anisotropic Euler–Lagrange orthogonality: B_el_aniso (u_opt r) η = 0 for all η ∈ K₀!
  have hEL : ∀ (r : ℝ) (η : HdotHalf), η ∈ K₀ →
      B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt r))) (FS.F (HdotHalf.reprFunc η)) = 0 := by
    intro r η hη
    by_contra hne
    set t : ℝ := -B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt r))) (FS.F (HdotHalf.reprFunc η)) /
        (2 * Q η + 1)
    have hQη_nn : 0 ≤ Q η := U_el_aniso_nonneg hγ_pos _
    have hmem : (u_opt r - w r) + t • η ∈ K₀ := K₀.add_mem (hu_spec r).1 (K₀.smul_mem t hη)
    have hmin := (hu_spec r).2 _ hmem
    have hrew : w r + ((u_opt r - w r) + t • η) = u_opt r + t • η := by abel
    rw [hrew] at hmin
    have hae : HdotHalf.reprFunc (u_opt r + t • η) =ᵐ[volume]
        fun x => HdotHalf.reprFunc (u_opt r) x + t * HdotHalf.reprFunc η x := by
      filter_upwards [HdotHalf.reprFunc_ae_eq (u_opt r + t • η), HdotHalf.reprFunc_ae_eq (u_opt r),
        HdotHalf.reprFunc_ae_eq η, Lp.coeFn_add (HdotHalf.toLp4 (u_opt r)) (HdotHalf.toLp4 (t • η)),
        Lp.coeFn_smul t (HdotHalf.toLp4 η)] with x h1 h2 h3 h4 h5
      rw [h1, HdotHalf.toLp4_add, h4, Pi.add_apply, HdotHalf.toLp4_smul, h5, Pi.smul_apply, smul_eq_mul, ← h2, ← h3]
    have hexp := U_el_aniso_add_smul FS hγ_pos (HdotHalf.reprFunc_finiteField (u_opt r))
      (HdotHalf.reprFunc_finiteField η) t
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField (u_opt r)))
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField η))
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField (u_opt r))
        (HdotHalf.reprFunc_finiteField η))
    rw [← U_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField (u_opt r + t • η))
      ((HdotHalf.reprFunc_finiteField (u_opt r)).shift (HdotHalf.reprFunc_finiteField η) t) hae] at hexp
    have hEq_t : t * (2 * Q η + 1) = -B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt r))) (FS.F (HdotHalf.reprFunc η)) :=
      div_mul_cancel₀ _ (by linarith)
    have hsq_pos : 0 < (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt r))) (FS.F (HdotHalf.reprFunc η))) ^ 2 :=
      sq_pos_of_ne_zero hne
    dsimp only [Q] at hmin hexp hEq_t hQη_nn
    nlinarith [mul_pos (by linarith : 0 < 2 * U_el_aniso γ (FS.F (HdotHalf.reprFunc η)) + 1) hsq_pos]
  -- Envelope derivative of r ↦ Q (u_opt r) at r = 1: Q'(1) = B_el_aniso (u_opt 1) (w' 1)!
  have hQ_deriv : HasDerivAt (fun r => Q (u_opt r))
      (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1)))) 1 := by
    set M := (2 / γ_min) / 4
    set c_lo := (2 / γ_max) / 4
    have hM_pos : 0 < M := by unfold M; positivity
    have hc_lo : 0 < c_lo := by unfold c_lo; positivity
    have hQ_bounds : ∀ v : HdotHalf, c_lo * ‖v‖ ^ 2 ≤ Q v ∧ Q v ≤ M * ‖v‖ ^ 2 := fun v => by
      obtain ⟨h1, h2⟩ := U_el_aniso_two_sided_bounds FS hγ_min hγ_meas hγ_ge hγ_le
        (HdotHalf.reprFunc_finiteField v)
      exact ⟨(HdotHalf.U_el_eq_of_ae_toLp4 (E_star := 2 / γ_max) (by positivity) (HdotHalf.reprFunc_ae_eq v)) ▸ h1,
             (HdotHalf.U_el_eq_of_ae_toLp4 (E_star := 2 / γ_min) (by positivity) (HdotHalf.reprFunc_ae_eq v)) ▸ h2⟩
    -- Helper: Q(a + b) = Q(a) + B(a, b) + Q(b) on HdotHalf
    have hQ_add : ∀ a b : HdotHalf, Q (a + b) = Q a + B_el_aniso γ (FS.F (HdotHalf.reprFunc a)) (FS.F (HdotHalf.reprFunc b)) + Q b := by
      intro a b
      have hae : HdotHalf.reprFunc (a + b) =ᵐ[volume] fun x => HdotHalf.reprFunc a x + 1 * HdotHalf.reprFunc b x := by
        filter_upwards [HdotHalf.reprFunc_ae_eq (a + b), HdotHalf.reprFunc_ae_eq a, HdotHalf.reprFunc_ae_eq b,
          Lp.coeFn_add (HdotHalf.toLp4 a) (HdotHalf.toLp4 b)] with x h1 h2 h3 h4
        rw [h1, HdotHalf.toLp4_add, h4, Pi.add_apply, ← h2, ← h3, one_mul]
      have hexp := U_el_aniso_add_smul FS hγ_pos (HdotHalf.reprFunc_finiteField a) (HdotHalf.reprFunc_finiteField b) 1
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField a))
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField b))
        (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField a) (HdotHalf.reprFunc_finiteField b))
      rw [← U_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField (a + b))
        ((HdotHalf.reprFunc_finiteField a).shift (HdotHalf.reprFunc_finiteField b) 1) hae] at hexp
      simpa [Q] using hexp
    -- Upper & lower bounds: for any r, δw := w r - w 1,
    -- u_opt 1 + δw is feasible at r, u_opt r - δw is feasible at 1!
    -- By EL orthogonality: B(u_opt 1, (u_opt r - u_opt 1) - δw) = 0, so
    -- Q(u_opt r) - Q(u_opt 1) = B(u_opt 1, δw) + Q(u_opt r - u_opt 1),
    -- AND Q(u_opt r) - Q(u_opt 1) ≤ B(u_opt 1, δw) + Q(δw)!
    -- Combining both gives 0 ≤ Q(u_opt r - u_opt 1) ≤ Q(δw) ≤ M * ‖w r - w 1‖²!
    have hsandwich : ∀ r : ℝ,
        B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w r - w 1))) ≤ Q (u_opt r) - Q (u_opt 1) ∧
        Q (u_opt r) - Q (u_opt 1) ≤
          B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w r - w 1))) + Q (w r - w 1) := by
      intro r
      let δw : HdotHalf := w r - w 1
      let η : HdotHalf := (u_opt r - u_opt 1) - δw
      have hη_K : η ∈ K₀ := by
        have hrew : η = (u_opt r - w r) - (u_opt 1 - w 1) := by dsimp only [η, δw]; abel
        rw [hrew]; exact K₀.sub_mem (hu_spec r).1 (hu_spec 1).1
      have hB_split : B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (u_opt r - u_opt 1))) =
          B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc δw)) := by
        have hae : HdotHalf.reprFunc (u_opt r - u_opt 1) =ᵐ[volume]
            fun x => 1 * HdotHalf.reprFunc δw x + 1 * HdotHalf.reprFunc η x := by
          have heq : u_opt r - u_opt 1 = δw + η := by dsimp only [η]; abel
          rw [heq]
          filter_upwards [HdotHalf.reprFunc_ae_eq (δw + η), HdotHalf.reprFunc_ae_eq δw, HdotHalf.reprFunc_ae_eq η,
            Lp.coeFn_add (HdotHalf.toLp4 δw) (HdotHalf.toLp4 η)] with x h1 h2 h3 h4
          rw [h1, HdotHalf.toLp4_add, h4, Pi.add_apply, ← h2, ← h3]; ring
        have hff_sum := (HdotHalf.reprFunc_finiteField δw).shift (HdotHalf.reprFunc_finiteField η) 1
        have hlin := FS.linear_ae 1 1 (HdotHalf.reprFunc δw) (HdotHalf.reprFunc η)
          (HdotHalf.reprFunc_finiteField δw) (HdotHalf.reprFunc_finiteField η)
        have hF_eq : FS.F (HdotHalf.reprFunc (u_opt r - u_opt 1)) =ᵐ[volume]
            fun q => FS.F (HdotHalf.reprFunc δw) q + FS.F (HdotHalf.reprFunc η) q := by
          filter_upwards [FS.congr_ae (HdotHalf.reprFunc_finiteField _) (by simpa only [one_mul] using hff_sum) hae,
            hlin] with q h1 h2
          rw [h1, h2]; simp
        have hB_add : B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (u_opt r - u_opt 1))) =
            B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc δw)) +
            B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc η)) := by
          unfold B_el_aniso
          have hcongr : (∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) *
                (FS.F (HdotHalf.reprFunc (u_opt 1)) q * star (FS.F (HdotHalf.reprFunc (u_opt r - u_opt 1)) q)).re) =
              ∫ q : R2, ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) *
                (FS.F (HdotHalf.reprFunc (u_opt 1)) q * star (FS.F (HdotHalf.reprFunc δw) q)).re +
                (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) *
                (FS.F (HdotHalf.reprFunc (u_opt 1)) q * star (FS.F (HdotHalf.reprFunc η) q)).re) := by
            refine integral_congr_ae ?_
            filter_upwards [hF_eq] with q hq
            rw [hq, star_add, mul_add, Complex.add_re]; ring
          rw [hcongr, integral_add
            (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _) (HdotHalf.reprFunc_finiteField _))
            (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _) (HdotHalf.reprFunc_finiteField _))]
        rw [hB_add, hEL 1 η hη_K, add_zero]
      have hlow : Q (u_opt r) = Q (u_opt 1) +
          B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc δw)) + Q (u_opt r - u_opt 1) := by
        have h1 := hQ_add (u_opt 1) (u_opt r - u_opt 1)
        rw [add_sub_cancel, hB_split] at h1; exact h1
      have hup : Q (u_opt r) ≤ Q (u_opt 1 + δw) := by
        have hrew : u_opt 1 + δw = w r + (u_opt 1 - w 1) := by dsimp only [δw]; abel
        rw [hrew]; exact (hu_spec r).2 _ (hu_spec 1).1
      rw [hQ_add (u_opt 1) δw] at hup
      exact ⟨by linarith [U_el_aniso_nonneg hγ_pos (FS.F (HdotHalf.reprFunc (u_opt r - u_opt 1)))], by linarith⟩
    -- Linear functional L(v) = B_el_aniso (u_opt 1) v is continuous linear on HdotHalf, so HasDerivAt (L ∘ w) (L (w' 1)) 1!
    have hL_deriv : HasDerivAt (fun r => B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w r - w 1))))
        (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1)))) 1 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hwd : HasDerivAt w (w' 1) 1 := hw_deriv.self_of_nhds
      have hslope_w : Tendsto (fun r => (r - 1)⁻¹ • (w r - w 1)) (𝓝[≠] 1) (𝓝 (w' 1)) :=
        hasDerivAt_iff_tendsto_slope.mp hwd
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have hB_bound : ∀ v : HdotHalf,
          |B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc v))| ≤
            2 * M * ‖u_opt 1‖ * ‖v‖ := fun v => by
        have hcs := B_el_aniso_cauchy_schwarz FS hγ_pos (HdotHalf.reprFunc_finiteField (u_opt 1))
          (HdotHalf.reprFunc_finiteField v)
          (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _))
          (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _))
          (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _) (HdotHalf.reprFunc_finiteField _))
        have hsq : (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc v))) ^ 2 ≤
            (2 * M * ‖u_opt 1‖ * ‖v‖) ^ 2 := by
          calc _ ≤ 4 * Q (u_opt 1) * Q v := hcs
            _ ≤ 4 * (M * ‖u_opt 1‖ ^ 2) * (M * ‖v‖ ^ 2) := by
                have h1 := (hQ_bounds (u_opt 1)).2; have h2 := (hQ_bounds v).2
                nlinarith [mul_le_mul h1 h2 (U_el_aniso_nonneg hγ_pos _) (by positivity)]
            _ = (2 * M * ‖u_opt 1‖ * ‖v‖) ^ 2 := by ring
        nlinarith [sq_abs (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc v))),
          abs_nonneg (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc v))),
          show 0 ≤ 2 * M * ‖u_opt 1‖ * ‖v‖ by positivity]
      have hnear := Metric.tendsto_nhds.mp hslope_w (ε / (2 * M * ‖u_opt 1‖ + 1)) (by positivity)
      filter_upwards [hnear, self_mem_nhdsWithin] with r hr hr_ne
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
      have hB_smul_sub : (r - 1)⁻¹ * B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w r - w 1))) -
          B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1))) =
          B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc ((r - 1)⁻¹ • (w r - w 1) - w' 1))) := by
        have hae : HdotHalf.reprFunc ((r - 1)⁻¹ • (w r - w 1) - w' 1) =ᵐ[volume]
            fun x => (r - 1)⁻¹ * HdotHalf.reprFunc (w r - w 1) x + (-1) * HdotHalf.reprFunc (w' 1) x := by
          filter_upwards [HdotHalf.reprFunc_ae_eq ((r - 1)⁻¹ • (w r - w 1) - w' 1),
            HdotHalf.reprFunc_ae_eq (w r - w 1), HdotHalf.reprFunc_ae_eq (w' 1),
            Lp.coeFn_sub (HdotHalf.toLp4 ((r - 1)⁻¹ • (w r - w 1))) (HdotHalf.toLp4 (w' 1)),
            Lp.coeFn_smul (r - 1)⁻¹ (HdotHalf.toLp4 (w r - w 1))] with x h1 h2 h3 h4 h5
          rw [h1, HdotHalf.toLp4_sub, h4, Pi.sub_apply, HdotHalf.toLp4_smul, h5, Pi.smul_apply, smul_eq_mul, ← h2, ← h3]; ring
        have hzero_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
        have hff_c : FiniteField (fun x => (r - 1)⁻¹ * HdotHalf.reprFunc (w r - w 1) x) := by
          have h1 : (fun x => (r - 1)⁻¹ * HdotHalf.reprFunc (w r - w 1) x) = fun x => 0 + (r - 1)⁻¹ * HdotHalf.reprFunc (w r - w 1) x := by ext x; ring
          rw [h1]; exact hzero_ff.shift (HdotHalf.reprFunc_finiteField _) _
        have hlin := FS.linear_ae (r - 1)⁻¹ (-1) (HdotHalf.reprFunc (w r - w 1)) (HdotHalf.reprFunc (w' 1))
          (HdotHalf.reprFunc_finiteField _) (HdotHalf.reprFunc_finiteField _)
        have hF_eq : FS.F (HdotHalf.reprFunc ((r - 1)⁻¹ • (w r - w 1) - w' 1)) =ᵐ[volume]
            fun q => (((r - 1)⁻¹ : ℝ) : ℂ) * FS.F (HdotHalf.reprFunc (w r - w 1)) q - FS.F (HdotHalf.reprFunc (w' 1)) q := by
          filter_upwards [FS.congr_ae (HdotHalf.reprFunc_finiteField _) (hff_c.shift (HdotHalf.reprFunc_finiteField _) (-1)) hae, hlin] with q h1 h2
          rw [h1, h2]; push_cast; ring
        unfold B_el_aniso
        have hcongr : (∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) *
              (FS.F (HdotHalf.reprFunc (u_opt 1)) q * star (FS.F (HdotHalf.reprFunc ((r - 1)⁻¹ • (w r - w 1) - w' 1)) q)).re) =
            ∫ q : R2, ((r - 1)⁻¹ * ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) *
              (FS.F (HdotHalf.reprFunc (u_opt 1)) q * star (FS.F (HdotHalf.reprFunc (w r - w 1)) q)).re) -
              (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) *
              (FS.F (HdotHalf.reprFunc (u_opt 1)) q * star (FS.F (HdotHalf.reprFunc (w' 1)) q)).re) := by
          refine integral_congr_ae ?_
          filter_upwards [hF_eq] with q hq
          rw [hq, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, mul_sub, Complex.sub_re]
          have hre : (FS.F (HdotHalf.reprFunc (u_opt 1)) q *
              ((starRingEnd ℂ) (FS.F (HdotHalf.reprFunc (w r - w 1)) q) * (((r - 1)⁻¹ : ℝ) : ℂ))).re =
              (r - 1)⁻¹ * (FS.F (HdotHalf.reprFunc (u_opt 1)) q *
                (starRingEnd ℂ) (FS.F (HdotHalf.reprFunc (w r - w 1)) q)).re := by
            rw [← mul_assoc, mul_comm _ (((r - 1)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul]
          rw [hre, ← Complex.star_def]; ring
        rw [hcongr, integral_sub
          ((integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _) (HdotHalf.reprFunc_finiteField _)).const_mul _)
          (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _) (HdotHalf.reprFunc_finiteField _)),
          integral_const_mul]
      have hB0 : B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w 1 - w 1))) = 0 := by
        rw [sub_self]
        have h0_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
        have hae0 : HdotHalf.reprFunc (0 : HdotHalf) =ᵐ[volume] 0 :=
          (HdotHalf.reprFunc_ae_eq 0).trans (by rw [HdotHalf.toLp4_zero]; exact Lp.coeFn_zero ℝ 4 volume)
        have hF0 : FS.F (0 : R2 → ℝ) = 0 := by
          rw [FS.eq_fourierTransform2D 0 (integrable_zero _ _ _)]; ext q; simp [fourierTransform2D]
        rw [B_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField _) (HdotHalf.reprFunc_finiteField _)
          (HdotHalf.reprFunc_finiteField 0) h0_ff EventuallyEq.rfl hae0, hF0]; unfold B_el_aniso; simp
      rw [Real.dist_eq, slope_def_field, hB0, sub_zero, div_eq_inv_mul, hB_smul_sub]
      rw [dist_eq_norm] at hr
      calc |B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc ((r - 1)⁻¹ • (w r - w 1) - w' 1)))|
          ≤ 2 * M * ‖u_opt 1‖ * ‖(r - 1)⁻¹ • (w r - w 1) - w' 1‖ := hB_bound _
        _ < (2 * M * ‖u_opt 1‖ + 1) * (ε / (2 * M * ‖u_opt 1‖ + 1)) := by
            have h1 : 2 * M * ‖u_opt 1‖ * ‖(r - 1)⁻¹ • (w r - w 1) - w' 1‖ ≤
                (2 * M * ‖u_opt 1‖ + 1) * ‖(r - 1)⁻¹ • (w r - w 1) - w' 1‖ := by nlinarith [norm_nonneg ((r - 1)⁻¹ • (w r - w 1) - w' 1)]
            exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hr (by positivity))
        _ = ε := mul_div_cancel₀ _ (by positivity)
    -- Show Q(w r - w 1) / (r - 1) → 0 as r → 1 (since Q(w r - w 1) ≤ M ‖w r - w 1‖² = O((r-1)²))!
    have hrem_zero : Tendsto (fun r : ℝ => (Q (u_opt r) - Q (u_opt 1)) / (r - 1) -
        B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w r - w 1))) / (r - 1))
        (𝓝[≠] 1) (𝓝 0) := by
      have hwd : HasDerivAt w (w' 1) 1 := hw_deriv.self_of_nhds
      have hslope_w : Tendsto (fun r => ‖(r - 1)⁻¹ • (w r - w 1)‖) (𝓝[≠] 1) (𝓝 ‖w' 1‖) :=
        (hasDerivAt_iff_tendsto_slope.mp hwd).norm
      have hnorm_zero : Tendsto (fun r : ℝ => M * ‖(r - 1)⁻¹ • (w r - w 1)‖ ^ 2 * |r - 1|) (𝓝[≠] 1) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => |r - 1|) (𝓝[≠] 1) (𝓝 0) := by
          have hc : Continuous (fun r : ℝ => |r - 1|) := continuous_abs.comp (continuous_id.sub continuous_const)
          simpa [sub_self, abs_zero] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        simpa using ((hslope_w.pow 2).const_mul M).mul h1
      refine squeeze_zero_norm' ?_ hnorm_zero
      filter_upwards [self_mem_nhdsWithin] with r hr_ne
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
      have hsand := hsandwich r
      have hdiff_le : |(Q (u_opt r) - Q (u_opt 1)) -
          B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w r - w 1)))| ≤ Q (w r - w 1) := by
        rw [abs_of_nonneg (by linarith [hsand.1])]; linarith [hsand.2]
      rw [Real.norm_eq_abs, ← sub_div, abs_div]
      calc |(Q (u_opt r) - Q (u_opt 1)) - B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w r - w 1)))| / |r - 1|
          ≤ Q (w r - w 1) / |r - 1| := div_le_div_of_nonneg_right hdiff_le (abs_nonneg _)
        _ ≤ (M * ‖w r - w 1‖ ^ 2) / |r - 1| := div_le_div_of_nonneg_right (hQ_bounds _).2 (abs_nonneg _)
        _ = M * ‖(r - 1)⁻¹ • (w r - w 1)‖ ^ 2 * |r - 1| := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow]
            have habs : |r - 1| ≠ 0 := abs_ne_zero.mpr hne
            field_simp [habs]
    rw [hasDerivAt_iff_tendsto_slope]
    have hL_sl := hasDerivAt_iff_tendsto_slope.mp hL_deriv
    have hB0 : B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w 1 - w 1))) = 0 := by
      rw [sub_self]
      have h0_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
      have hae0 : HdotHalf.reprFunc (0 : HdotHalf) =ᵐ[volume] 0 :=
        (HdotHalf.reprFunc_ae_eq 0).trans (by rw [HdotHalf.toLp4_zero]; exact Lp.coeFn_zero ℝ 4 volume)
      have hF0 : FS.F (0 : R2 → ℝ) = 0 := by
        rw [FS.eq_fourierTransform2D 0 (integrable_zero _ _ _)]; ext q; simp [fourierTransform2D]
      rw [B_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField _) (HdotHalf.reprFunc_finiteField _)
        (HdotHalf.reprFunc_finiteField 0) h0_ff EventuallyEq.rfl hae0, hF0]; unfold B_el_aniso; simp
    have hsum := hrem_zero.add hL_sl
    rw [zero_add] at hsum
    exact hsum.congr fun r => by simp only [slope_def_field, hB0, sub_zero]; ring
  -- Combine with E_twoParam_aniso_scale and shift back from Ω₀ to Ω!
  have hE_pull_deriv : HasDerivAt (fun r => E_pullback_aniso FS γ Ω₀ h₀ d r)
      (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1)))) 1 :=
    hQ_deriv.congr_of_eventuallyEq hE_eq_Q
  have hne_ev : ∀ᶠ lam1 in 𝓝 (1 : ℝ),
      {y : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
        Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
        (∀ᵐ y' ∂volume.restrict Ω₀, v y' = d - h₀ ((1 / lam1)⁻¹ • y')) ∧
        y = U_el_aniso γ (FS.F v)}.Nonempty := by
    have hcont_inv : ContinuousAt (fun lam1 : ℝ => 1 / lam1) 1 := continuousAt_const.div continuousAt_id one_ne_zero
    have htr1 : ∀ᶠ r in 𝓝 ((1 : ℝ) / 1),
        ∀ᵐ y' ∂volume.restrict Ω₀, HdotHalf.reprFunc (w r) y' = d - h₀ (r⁻¹ • y') := by
      rw [div_one]
      filter_upwards [hw_tr] with r hr
      filter_upwards [ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq (w r)), hr] with y' h1 h2
      rw [h1, h2]
    have hev_r : ∀ᶠ lam1 in 𝓝 (1 : ℝ), ∀ᵐ y' ∂volume.restrict Ω₀, HdotHalf.reprFunc (w (1 / lam1)) y' = d - h₀ ((1 / lam1)⁻¹ • y') :=
      hcont_inv.eventually htr1
    filter_upwards [hev_r] with lam1 htr1
    exact ⟨Q (w (1 / lam1)), HdotHalf.reprFunc (w (1 / lam1)), HdotHalf.reprFunc_finiteField _,
      integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (HdotHalf.reprFunc_finiteField _), htr1, rfl⟩
  have hprod : HasDerivAt (fun lam1 => E_twoParam_aniso FS γ Ω₀ h₀ d lam1 1)
      (E_pullback_aniso FS γ Ω₀ h₀ d 1 -
        B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1)))) 1 := by
    have hinv : HasDerivAt (fun lam1 : ℝ => 1 / lam1) (-1 : ℝ) 1 := by
      simpa [one_div] using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hcomp : HasDerivAt (fun lam1 => E_pullback_aniso FS γ Ω₀ h₀ d (1 / lam1))
        (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1))) * (-1)) 1 := by
      have hd' : HasDerivAt (fun r => E_pullback_aniso FS γ Ω₀ h₀ d r)
          (B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1)))) (1 / 1) := by
        simpa only [div_one] using hE_pull_deriv
      exact HasDerivAt.comp (h₂ := fun r => E_pullback_aniso FS γ Ω₀ h₀ d r) 1 hd' hinv
    have hmul := (hasDerivAt_id' (1 : ℝ)).fun_mul hcomp
    have hmul' : HasDerivAt (fun lam1 => lam1 * E_pullback_aniso FS γ Ω₀ h₀ d (1 / lam1))
        (E_pullback_aniso FS γ Ω₀ h₀ d 1 -
          B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1)))) 1 := by
      convert hmul using 1; rw [div_one]; ring
    refine hmul'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one, hne_ev] with lam1 hlam1 hne1
    exact E_twoParam_aniso_scale FS hγ_pos hγ_hom hΩ₀_open h₀ d hlam1 zero_lt_one hne1
  have hvir0 := hprod.unique hHadamard
  -- Shift u_opt 1 and w' 1 back from Ω₀ to Ω via translate (-x₀)!
  let u₀ : R2 → ℝ := translate (-x₀) (HdotHalf.reprFunc (u_opt 1))
  let g_ext : R2 → ℝ := translate (-x₀) (HdotHalf.reprFunc (w' 1))
  have hu₀_ff : FiniteField u₀ := (translation_motion (-x₀)).finite (HdotHalf.reprFunc_finiteField _)
  have hg_ff : FiniteField g_ext := (translation_motion (-x₀)).finite (HdotHalf.reprFunc_finiteField _)
  have hmp_Ω : MeasurePreserving (fun x : R2 => x + (-x₀)) (volume.restrict Ω) (volume.restrict Ω₀) := by
    have hpreΩ : Ω = (fun x : R2 => x + (-x₀)) ⁻¹' Ω₀ := by
      ext x; simp only [Set.mem_preimage, Ω₀, Set.mem_image]
      exact ⟨fun hx => ⟨x, hx, by abel⟩, fun ⟨y, hy, hyx⟩ => by
        have : y = x := by rw [← sub_eq_add_neg] at hyx; exact sub_left_inj.mp hyx
        rwa [← this]⟩
    rw [hpreΩ]
    exact (measurePreserving_add_right (volume : Measure R2) (-x₀)).restrict_preimage hΩ₀_open.measurableSet
  have hu₀_tr : ∀ᵐ x ∂volume.restrict Ω, u₀ x = d - h x := by
    have hu1_tr : ∀ᵐ y ∂volume.restrict Ω₀, HdotHalf.reprFunc (u_opt 1) y = d - h₀ y := by
      have hsub1 : ∀ᵐ y ∂volume.restrict Ω₀, (HdotHalf.toLp4 (u_opt 1 - w 1) : R2 → ℝ) y = 0 := (hu_spec 1).1
      rw [HdotHalf.toLp4_sub] at hsub1
      filter_upwards [hw_tr.self_of_nhds, ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq (u_opt 1)),
        ae_restrict_of_ae (Lp.coeFn_sub (HdotHalf.toLp4 (u_opt 1)) (HdotHalf.toLp4 (w 1))), hsub1]
        with y h1 h2 h4 h5
      rw [inv_one, one_smul] at h1
      rw [h4, Pi.sub_apply] at h5
      rw [h2, sub_eq_zero.mp h5, h1]
    filter_upwards [hmp_Ω.quasiMeasurePreserving.ae hu1_tr] with x hx
    simpa [u₀, translate, h₀, add_neg_cancel_right] using hx
  have hg_tr : ∀ᵐ x ∂volume.restrict Ω, g_ext x = r_h x := by
    filter_upwards [hmp_Ω.quasiMeasurePreserving.ae hw'1_tr] with x hx
    simpa [g_ext, translate, r₀, add_neg_cancel_right] using hx
  have hU_eq : U_el_aniso γ (FS.F u₀) = U_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) := by
    dsimp only [u₀]; rw [FS.translate_eq, U_el_aniso_translate]
  have hB_eq : B_el_aniso γ (FS.F u₀) (FS.F g_ext) =
      B_el_aniso γ (FS.F (HdotHalf.reprFunc (u_opt 1))) (FS.F (HdotHalf.reprFunc (w' 1))) := by
    dsimp only [u₀, g_ext]; rw [FS.translate_eq, FS.translate_eq]
    unfold B_el_aniso fourierTranslate
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only; congr 1
    set z : ℂ := Complex.exp (Complex.I * ((inner ℝ q (-x₀) : ℝ) : ℂ))
    have hz_norm : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : ‖z‖ = 1 := by unfold z; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [this]; norm_num
    rw [star_mul, show z * FS.F (HdotHalf.reprFunc (u_opt 1)) q *
        (star (FS.F (HdotHalf.reprFunc (w' 1)) q) * star z) =
        (z * star z) * (FS.F (HdotHalf.reprFunc (u_opt 1)) q * star (FS.F (HdotHalf.reprFunc (w' 1)) q)) by ring,
      hz_norm, one_mul]
  have hE_shift : E_pullback_aniso FS γ Ω h d 1 = E_pullback_aniso FS γ Ω₀ h₀ d 1 := by
    unfold E_pullback_aniso
    congr 1; ext y; simp only [Set.mem_ofPred_eq, inv_one, one_smul]
    constructor
    · rintro ⟨v, hv, hint, htr, rfl⟩
      let v₀ := translate x₀ v
      have hv₀ : FiniteField v₀ := (translation_motion x₀).finite hv
      have hv₀_tr : ∀ᵐ z ∂volume.restrict Ω₀, v₀ z = d - h₀ z := by
        have hmp' : MeasurePreserving (fun z : R2 => z + x₀) (volume.restrict Ω₀) (volume.restrict Ω) := by
          rw [show Ω₀ = (fun z : R2 => z + x₀) ⁻¹' Ω from hpre_eq Ω]
          exact (measurePreserving_add_right (volume : Measure R2) x₀).restrict_preimage ho.measurableSet
        exact hmp'.quasiMeasurePreserving.ae htr
      have hv₀_int : Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v₀ q‖ ^ 2) volume :=
        integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₀
      exact ⟨v₀, hv₀, hv₀_int, hv₀_tr, by dsimp only [v₀]; rw [FS.translate_eq, U_el_aniso_translate]⟩
    · rintro ⟨v, hv, hint, htr, rfl⟩
      let v₁ := translate (-x₀) v
      have hv₁ : FiniteField v₁ := (translation_motion (-x₀)).finite hv
      have hv₁_tr : ∀ᵐ x ∂volume.restrict Ω, v₁ x = d - h x := by
        filter_upwards [hmp_Ω.quasiMeasurePreserving.ae htr] with x hx
        simpa [v₁, translate, h₀, add_neg_cancel_right] using hx
      have hv₁_int : Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v₁ q‖ ^ 2) volume :=
        integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₁
      exact ⟨v₁, hv₁, hv₁_int, hv₁_tr, by dsimp only [v₁]; rw [FS.translate_eq, U_el_aniso_translate]⟩
  have hE1_eq : U_el_aniso γ (FS.F u₀) = E_pullback_aniso FS γ Ω h d 1 := by
    rw [hU_eq, hE_shift, hE_eq_Q.self_of_nhds]
  refine ⟨u₀, g_ext, hu₀_ff, hg_ff, hu₀_tr, hg_tr, hE1_eq, ?_, ?_⟩
  · rw [hE_shift, hB_eq]; exact hvir0
  · intro hGw hdiv
    rw [hE_shift, hB_eq, hvir0]
    have hint_w : (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) =
        w_adh * ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB := by
      simp_rw [hGw]; exact integral_const_mul w_adh _
    have h2v : ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = 2 * volume.real Ω := by linarith
    rw [hint_w, h2v]; ring

/-- **Anisotropic periodic elastic energy PER UNIT AREA** on a square torus of period $L > 0$:
$$u_{\mathrm{per}}^{\mathrm{aniso}}(\gamma, L, u)
  = \frac{1}{2 L} \sum_{\mathbf{m} \in \mathbb{Z}^2}
    \frac{|\mathbf{q}_{\mathbf{m}}|}{\gamma(\mathbf{m})} |\hat{u}(\mathbf{m})|^2$$
Check isotropic limit $\gamma \equiv 2 / E^*$: $\frac{1}{2L} \frac{|\mathbf{q}_{\mathbf{m}}|}{2/E^*} = \frac{E^*}{4 L} |\mathbf{q}_{\mathbf{m}}| = \frac{1}{L} U_{\mathrm{el},1}[u]$! -/
noncomputable def U_per_aniso (γ : R2 → ℝ) (L : ℝ) (u : TorusL2) : ℝ :=
  (1 / (2 * L)) * ∑' m : TorusIdx,
    (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
      ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2

/-- Spectral estimates for the anisotropic periodic energy. Lower
semicontinuity follows by passing to the limit in finite Fourier sums
before taking the supremum over modes. -/
theorem torusElasticControl_aniso {γ : R2 → ℝ} {γ_min γ_max : ℝ}
    (hγ_min : 0 < γ_min) (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max) :
    TorusElasticControl (2 / γ_max) ((1 / (2 * 1)) * γ_min⁻¹) (U_per_aniso γ 1) := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hγ_max : 0 < γ_max := lt_of_lt_of_le hγ_min ((hγ_ge 0).trans (hγ_le 0))
  have hE_min : 0 < 2 / γ_max := by positivity
  have hU_summ : ∀ u : TorusL2, InHhalfTorus u →
      Summable (fun m : TorusIdx =>
        (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
          ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := fun u hu => by
    refine Summable.of_nonneg_of_le (fun m => by
      have := torusFreq_nonneg m; have := hγ_pos (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))); positivity)
      (fun m => ?_) (hu.mul_left γ_min⁻¹)
    have hinv : (γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))))⁻¹ ≤ γ_min⁻¹ := inv_anti₀ hγ_min (hγ_ge _)
    have hf_le : torusFreq m ≤ 1 + torusFreq m := by linarith
    have h1 : (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 =
        (γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))))⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hinv (by have := torusFreq_nonneg m; positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_le (sq_nonneg _)) (by positivity))
  have hU_ge_iso : ∀ u : TorusL2, InHhalfTorus u →
      U_el_torusL2 (2 / γ_max) u ≤ U_per_aniso γ 1 u := fun u hu => by
    unfold U_el_torusL2 U_per_aniso
    have hrew : (2 / γ_max / 4) * ∑' m, torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 =
        (1 / (2 * 1)) * ∑' m, (torusFreq m / γ_max) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 := by
      have h1 : ∀ m : TorusIdx, (torusFreq m / γ_max) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 =
          γ_max⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := fun m => by ring
      simp_rw [h1, tsum_mul_left]; ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Summable.tsum_le_tsum (fun m => ?_) ?_ (hU_summ u hu)
    · have hinv : γ_max⁻¹ ≤ (γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))))⁻¹ :=
        inv_anti₀ (hγ_pos _) (hγ_le _)
      have h1 : (torusFreq m / γ_max) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 =
          γ_max⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by ring
      have h2 : (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 =
          (γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))))⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_right hinv (by have := torusFreq_nonneg m; positivity)
    · refine Summable.of_nonneg_of_le (fun m => by have := torusFreq_nonneg m; positivity) (fun m => ?_)
        (hu.mul_left γ_max⁻¹)
      have hf_le : torusFreq m ≤ 1 + torusFreq m := by linarith
      have h1 : (torusFreq m / γ_max) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 =
          γ_max⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_le (sq_nonneg _)) (by positivity)
  have hU_nn : ∀ u : TorusL2, 0 ≤ U_per_aniso γ 1 u := fun u =>
    mul_nonneg (by norm_num) (tsum_nonneg fun m => by
      have := torusFreq_nonneg m; have := hγ_pos (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))); positivity)
  have hupper : ∀ {M : ℝ} u, InHhalfTorus u → torusHhalfNormSq u ≤ M →
      U_per_aniso γ 1 u ≤ ((1 / (2 * 1)) * γ_min⁻¹) * M := by
    intro M u hu hb
    have hle : ∀ m : TorusIdx,
        (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
          ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 ≤
        γ_min⁻¹ * ((1 + torusFreq m) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by
      intro m
      have hinv : (γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))))⁻¹ ≤ γ_min⁻¹ := inv_anti₀ hγ_min (hγ_ge _)
      have hf_le : torusFreq m ≤ 1 + torusFreq m := by linarith
      have h1 : (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 =
          (γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))))⁻¹ * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hinv (by have := torusFreq_nonneg m; positivity)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_le (sq_nonneg _)) (by positivity))
    have hle' := (hU_summ u hu).tsum_le_tsum hle (hu.mul_left γ_min⁻¹)
    rw [tsum_mul_left] at hle'
    unfold U_per_aniso
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle'.trans
      (mul_le_mul_of_nonneg_left hb (by positivity))) (by norm_num)
  refine ⟨by positivity, hU_nn, hU_ge_iso, hupper, ?_⟩
  intro L M hL hM seq hseq hbound
  obtain ⟨u_star, φ_sub, hφ_mono, hu_L2, hu_ae, hu_summ, hlim_bdd, _⟩ :=
    torus_rellich_kondrachov hE_min.le hM seq hseq hbound
  refine ⟨u_star, φ_sub, hφ_mono, hu_L2, hu_ae, hu_summ, hlim_bdd, ?_⟩
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun k => L * U_per_aniso γ 1 (seq (φ_sub k))) :=
    ⟨L * (((1 / (2 * 1)) * γ_min⁻¹) * M), Filter.eventually_map.mpr
      (Eventually.of_forall fun k => mul_le_mul_of_nonneg_left
        (hupper _ (hseq _) (hbound _)) hL.le)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hF_ex : ∃ F : Finset TorusIdx,
      U_per_aniso γ 1 u_star - ε / L <
        (1 / (2 * 1)) * ∑ m ∈ F, (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
          ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2 := by
    have hlt_s : ∑' m : TorusIdx, (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
        ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2 - 2 * (ε / L) <
        ∑' m : TorusIdx, (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
        ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2 := by linarith [div_pos hε hL]
    obtain ⟨F, hF⟩ := ((hU_summ u_star hu_summ).hasSum.eventually (Ioi_mem_nhds hlt_s)).exists
    refine ⟨F, ?_⟩; unfold U_per_aniso; linarith [show _ < ∑ m ∈ F, _ from hF]
  obtain ⟨F, hF⟩ := hF_ex
  have hU_ev : ∀ᶠ k in atTop, U_per_aniso γ 1 u_star - ε / L < U_per_aniso γ 1 (seq (φ_sub k)) := by
    have hcoeff_tend : ∀ m : TorusIdx,
        Tendsto (fun k => ‖mFourierCoeff ((seq (φ_sub k) : TorusL2) : Torus2 → ℂ) m‖ ^ 2) atTop
          (𝓝 (‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2)) := fun m => by
      have h1 : Tendsto (fun k => mFourierCoeff ((seq (φ_sub k) : TorusL2) : Torus2 → ℂ) m) atTop
          (𝓝 (mFourierCoeff (u_star : Torus2 → ℂ) m)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_L2 δ hδ
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_eq_norm]
        have hdiff_c : mFourierCoeff ((seq (φ_sub k) : TorusL2) : Torus2 → ℂ) m -
            mFourierCoeff (u_star : Torus2 → ℂ) m =
            (UnitAddTorus.mFourierBasis.repr (seq (φ_sub k) - u_star) : TorusIdx → ℂ) m := by
          rw [map_sub, FunLike.coe_sub, Pi.sub_apply, UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
        rw [hdiff_c]
        calc ‖(UnitAddTorus.mFourierBasis.repr (seq (φ_sub k) - u_star) : TorusIdx → ℂ) m‖
            ≤ ‖UnitAddTorus.mFourierBasis.repr (seq (φ_sub k) - u_star)‖ :=
              lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) _ m
          _ = ‖seq (φ_sub k) - u_star‖ := UnitAddTorus.mFourierBasis.repr.norm_map _
          _ < δ := by simpa [dist_eq_norm] using hN k hk
      exact (h1.norm).pow 2
    have hsum_tend : Tendsto (fun k => (1 / (2 * 1)) * ∑ m ∈ F,
        (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
          ‖mFourierCoeff ((seq (φ_sub k) : TorusL2) : Torus2 → ℂ) m‖ ^ 2) atTop
        (𝓝 ((1 / (2 * 1)) * ∑ m ∈ F,
        (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
          ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2)) := by
      have hind : ∀ s : Finset TorusIdx, Tendsto (fun k => ∑ m ∈ s,
          (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
            ‖mFourierCoeff ((seq (φ_sub k) : TorusL2) : Torus2 → ℂ) m‖ ^ 2) atTop
          (𝓝 (∑ m ∈ s, (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
            ‖mFourierCoeff (u_star : Torus2 → ℂ) m‖ ^ 2)) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((hcoeff_tend a).const_mul _).add ih
      exact (hind F).const_mul (1 / (2 * 1))
    filter_upwards [hsum_tend.eventually (Ioi_mem_nhds hF)] with k hk
    have hle_tsum : ∑ m ∈ F, (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
          ‖mFourierCoeff ((seq (φ_sub k) : TorusL2) : Torus2 → ℂ) m‖ ^ 2 ≤
        ∑' m : TorusIdx, (torusFreq m / γ (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ)))) *
          ‖mFourierCoeff ((seq (φ_sub k) : TorusL2) : Torus2 → ℂ) m‖ ^ 2 :=
      Summable.sum_le_tsum F (fun m _ => by
        have := torusFreq_nonneg m; have := hγ_pos (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))); positivity)
        (hU_summ _ (hseq (φ_sub k)))
    exact lt_of_lt_of_le hk (mul_le_mul_of_nonneg_left hle_tsum (by norm_num))
  have hev : ∀ᶠ k in atTop, L * U_per_aniso γ 1 u_star - ε ≤
      L * U_per_aniso γ 1 (seq (φ_sub k)) := by
    filter_upwards [hU_ev] with k hk
    have hx := mul_lt_mul_of_pos_left hk hL
    rw [mul_sub, mul_div_cancel₀ _ hL.ne'] at hx
    exact hx.le
  exact sub_le_iff_le_add.mp (Filter.le_liminf_of_le hb.isCoboundedUnder_ge hev)

/-- Anisotropic form of Theorem 1(d) at prescribed mean. At a unique
minimizer the period derivative exists with the stated virial value. -/
theorem thm_6a_periodic_torus {γ : R2 → ℝ} {γ_min γ_max w d ubar : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    (hγ_min : 0 < γ_min) (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (hφ_cont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    {h_tilde : Torus2 → ℝ} (hh_meas : Measurable h_tilde)
    (hh_L2 : MemLp h_tilde 2 (volume : Measure Torus2))
    (hh_Hhalf : InHhalfTorus (realToTorusL2 hh_L2))
    (hclear : g_wall < ((ubar + (∫ x : Torus2, h_tilde x) - d : ℝ) : EReal)) :
    let Adm := {u : TorusL2 | IsRealTorus u ∧ InHhalfTorus u ∧ torusMean u = ubar ∧
      Phi1ENN g_wall w φ h_tilde d u < ⊤}
    let PiStar : ℝ → ℝ := fun L =>
      sInf {y : ℝ | ∃ u ∈ Adm, y = L * U_per_aniso γ 1 u + L ^ 2 * Phi1 g_wall w φ h_tilde d u}
    -- (1) Exact 1/L scaling of per-unit-area anisotropic elastic energy & L * U_per_aniso(1) total cell energy
    (∀ (u : TorusL2) (L : ℝ), 0 < L → U_per_aniso γ L u = L⁻¹ * U_per_aniso γ 1 u) ∧
    -- (2) Exact isotropic calibration check: when γ ≡ 2/E*, U_per_aniso γ L u = L⁻¹ * U_el_torusL2 E* u
    (∀ (E_star : ℝ) (u : TorusL2) (L : ℝ), 0 < E_star → 0 < L →
      U_per_aniso (fun _ => 2 / E_star) L u = L⁻¹ * U_el_torusL2 E_star u) ∧
    -- (3) Global minimizer attainment at EVERY period L > 0 on H^{1/2}(𝕋₁²; ℝ)
    (∀ L : ℝ, 0 < L → ∃ u_star ∈ Adm,
      PiStar L = L * U_per_aniso γ 1 u_star + L ^ 2 * Phi1 g_wall w φ h_tilde d u_star ∧
      ((∀ v ∈ Adm, L * U_per_aniso γ 1 v + L ^ 2 * Phi1 g_wall w φ h_tilde d v ≤ PiStar L → v = u_star) →
        HasDerivAt PiStar (U_per_aniso γ 1 u_star + 2 * L * Phi1 g_wall w φ h_tilde d u_star) L)) ∧
    -- (4) Concavity of s ↦ PiStar(s⁻¹) * s², one-sided derivatives everywhere, AND countable exceptional set!
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun s => PiStar s⁻¹ * s ^ 2) ∧
    (∀ L : ℝ, 0 < L →
      (∃ Dp : ℝ, HasDerivWithinAt PiStar Dp (Set.Ici L) L) ∧
      (∃ Dm : ℝ, HasDerivWithinAt PiStar Dm (Set.Iic L) L)) ∧
    Set.Countable {L ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ PiStar L} ∧
    -- (5) Exact periodic virial sandwich at every minimizer & virial equality off the countable set!
    (∀ (L : ℝ) (u_star : TorusL2), 0 < L → u_star ∈ Adm →
      PiStar L = L * U_per_aniso γ 1 u_star + L ^ 2 * Phi1 g_wall w φ h_tilde d u_star →
      let U_el_L := L * U_per_aniso γ 1 u_star
      let U_adh_L := -(L ^ 2 * Phi1 g_wall w φ h_tilde d u_star)
      (∀ Dp : ℝ, HasDerivWithinAt PiStar Dp (Set.Ici L) L → L * Dp ≤ U_el_L - 2 * U_adh_L) ∧
      (∀ Dm : ℝ, HasDerivWithinAt PiStar Dm (Set.Iic L) L → U_el_L - 2 * U_adh_L ≤ L * Dm) ∧
      (∀ D : ℝ, HasDerivAt PiStar D L → L * D = U_el_L - 2 * U_adh_L)) := by
  intro Adm PiStar
  have hγ_max : 0 < γ_max := lt_of_lt_of_le hγ_min ((hγ_ge 0).trans (hγ_le 0))
  have hE_min : 0 < 2 / γ_max := by positivity
  have hsc : ∀ (u : TorusL2) (L : ℝ), 0 < L → U_per_aniso γ L u = L⁻¹ * U_per_aniso γ 1 u := fun u L hL => by
    unfold U_per_aniso; field_simp [hL.ne']
  have hiso_cal : ∀ (E_star : ℝ) (u : TorusL2) (L : ℝ), 0 < E_star → 0 < L →
      U_per_aniso (fun _ => 2 / E_star) L u = L⁻¹ * U_el_torusL2 E_star u := fun E_star u L hE hL => by
    unfold U_per_aniso U_el_torusL2
    have hrew : ∀ m : TorusIdx,
        (torusFreq m / (2 / E_star)) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2 =
        (E_star / 2) * (torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2) := fun m => by
      field_simp [hE.ne']
    simp_rw [hrew, tsum_mul_left]; field_simp [hL.ne']; ring
  have ctrl := torusElasticControl_aniso hγ_min hγ_ge hγ_le
  have hU_nn := ctrl.nonneg
  let g := fun s : ℝ => sInf ((fun v : TorusL2 =>
    s * U_per_aniso γ 1 v + Phi1 g_wall w φ h_tilde d v) '' Adm)
  obtain ⟨hAdm_ne, _, _, _, hget⟩ :=
    weighted_1d_prescribed_mean ctrl hE_min hφ_cont hwall hh_meas hh_L2 hh_Hhalf hclear
  have hscale : ∀ (L : ℝ), 0 < L → ∀ u : TorusL2,
      L ^ 2 * (L⁻¹ * U_per_aniso γ 1 u + Phi1 g_wall w φ h_tilde d u) =
        L * U_per_aniso γ 1 u + L ^ 2 * Phi1 g_wall w φ h_tilde d u := by
    intro L hL u
    field_simp [hL.ne']
  have htotal : ∀ L : ℝ, 0 < L → PiStar L = L ^ 2 * g L⁻¹ := by
    intro L hL
    obtain ⟨u, hu, hu_min, _⟩ := hget L hL
    have hbb : BddBelow ((fun v : TorusL2 =>
        L⁻¹ * U_per_aniso γ 1 v + Phi1 g_wall w φ h_tilde d v) '' Adm) := by
      refine ⟨-w, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact (Phi1_ge_neg_w g_wall w φ h_tilde d v).trans
        (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr hL).le (hU_nn v)))
    have hlo : ∀ v ∈ Adm, L ^ 2 * g L⁻¹ ≤
        L * U_per_aniso γ 1 v + L ^ 2 * Phi1 g_wall w φ h_tilde d v := by
      intro v hv
      rw [← hscale L hL v]
      exact mul_le_mul_of_nonneg_left (csInf_le hbb ⟨v, hv, rfl⟩) (sq_nonneg _)
    apply le_antisymm
    · have hm : g L⁻¹ = _ := hu_min
      exact csInf_le ⟨L ^ 2 * g L⁻¹, by rintro _ ⟨v, hv, rfl⟩; exact hlo v hv⟩
        ⟨u, hu, by rw [hm, hscale L hL u]⟩
    · refine le_csInf ⟨_, u, hu, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hlo v hv
  have hatt : ∀ L : ℝ, 0 < L → ∃ u ∈ Adm,
      PiStar L = L * U_per_aniso γ 1 u + L ^ 2 * Phi1 g_wall w φ h_tilde d u ∧
      ((∀ v ∈ Adm, L * U_per_aniso γ 1 v + L ^ 2 * Phi1 g_wall w φ h_tilde d v ≤ PiStar L → v = u) →
        HasDerivAt PiStar (U_per_aniso γ 1 u + 2 * L * Phi1 g_wall w φ h_tilde d u) L) := by
    intro L hL
    obtain ⟨u, hu, hm, hd⟩ := hget L hL
    have hm' : g L⁻¹ = _ := hm
    refine ⟨u, hu, by rw [htotal L hL, hm', hscale L hL u], fun huniq => ?_⟩
    refine (hd ?_).congr_of_eventuallyEq ?_
    · intro v hv hle
      apply huniq v hv
      rw [htotal L hL, ← hscale L hL v]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    · filter_upwards [Ioi_mem_nhds hL] with t ht
      exact htotal t ht
  have : Nonempty Adm := ⟨⟨hAdm_ne.choose, hAdm_ne.choose_spec⟩⟩
  let a : Adm → ℝ := fun u => U_per_aniso γ 1 u.1
  let b : Adm → ℝ := fun u => -(Phi1 g_wall w φ h_tilde d u.1)
  have h_inf : ∀ L : ℝ, 0 < L → IsGLB (Set.range (fun v : Adm => L * a v - L ^ 2 * b v)) (PiStar L) := by
    intro L hL
    have hrange : Set.range (fun v : Adm => L * a v - L ^ 2 * b v) =
        {y : ℝ | ∃ u ∈ Adm, y = L * U_per_aniso γ 1 u + L ^ 2 * Phi1 g_wall w φ h_tilde d u} := by
      ext y; simp only [Set.mem_range, Set.mem_ofPred_eq, a, b, mul_neg, sub_neg_eq_add]
      exact ⟨fun ⟨⟨u, hu⟩, he⟩ => ⟨u, hu, he.symm⟩, fun ⟨u, hu, he⟩ => ⟨⟨u, hu⟩, he.symm⟩⟩
    rw [hrange]
    obtain ⟨u_s, hu_s, _, _⟩ := hatt L hL
    have hbdd : BddBelow {y : ℝ | ∃ u ∈ Adm, y = L * U_per_aniso γ 1 u + L ^ 2 * Phi1 g_wall w φ h_tilde d u} := by
      refine ⟨-(L ^ 2 * w), ?_⟩
      rintro _ ⟨u, _, rfl⟩
      nlinarith [hU_nn u, Phi1_ge_neg_w g_wall w φ h_tilde d u, sq_nonneg L]
    exact isGLB_csInf ⟨_, u_s, hu_s, rfl⟩ hbdd
  have hvir_core := theorem_1d_periodic_virial a b PiStar h_inf
  have hreg := theorem_1d_periodic_virial_regularity a b PiStar h_inf
  refine ⟨hsc, hiso_cal, hatt, hvir_core.1, hreg.1, hreg.2, fun L u_star hL hu_adm hmin => ?_⟩
  have hmin' : PiStar L = L * a ⟨u_star, hu_adm⟩ - L ^ 2 * b ⟨u_star, hu_adm⟩ := by
    dsimp only [a, b]; linarith
  have hsand := hvir_core.2 L hL ⟨u_star, hu_adm⟩ hmin'
  refine ⟨fun Dp hDp => ?_, fun Dm hDm => ?_, fun D hD => ?_⟩
  · have h1 := hsand.1 Dp hDp; dsimp only [a, b] at h1; linarith
  · have h2 := hsand.2.1 Dm hDm; dsimp only [a, b] at h2; linarith
  · have h3 := hsand.2.2 D hD; dsimp only [a, b] at h3; linarith

/-- Free mean at a period admitting a strictly negative trial energy.
Escape of the mean is excluded by the isotropic lower comparison. -/
theorem thm_6a_periodic_torus_unconstrained {γ : R2 → ℝ} {γ_min γ_max w d L0 H_max : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde : Torus2 → ℝ}
    (hγ_min : 0 < γ_min) (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (hL0 : 0 < L0) (hH : 0 ≤ H_max)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hlim_top : Tendsto φ atTop (𝓝 0))
    (hh_meas : Measurable h_tilde)
    (hh_bdd : ∀ x : Torus2, |h_tilde x| ≤ H_max)
    (hneg : ∃ u₀ ∈ AdmFree g_wall w φ h_tilde d,
      L0⁻¹ * U_per_aniso γ 1 u₀ + Phi1 g_wall w φ h_tilde d u₀ < 0) :
    let Adm := AdmFree g_wall w φ h_tilde d
    let g := fun s : ℝ => sInf ((fun v : TorusL2 => s * U_per_aniso γ 1 v + Phi1 g_wall w φ h_tilde d v) '' Adm)
    let PiStar := fun L : ℝ => L ^ 2 * g L⁻¹
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) g ∧
    ∃ u_L ∈ Adm,
      g L0⁻¹ = L0⁻¹ * U_per_aniso γ 1 u_L + Phi1 g_wall w φ h_tilde d u_L ∧
      ((∀ v ∈ Adm, L0⁻¹ * U_per_aniso γ 1 v + Phi1 g_wall w φ h_tilde d v ≤ g L0⁻¹ → v = u_L) →
        HasDerivAt PiStar (U_per_aniso γ 1 u_L + 2 * L0 * Phi1 g_wall w φ h_tilde d u_L) L0) := by
  have hmax := hγ_min.trans_le ((hγ_ge 0).trans (hγ_le 0))
  exact weighted_1d_unconstrained_mean (torusElasticControl_aniso hγ_min hγ_ge hγ_le)
    (by positivity) hL0 hH hcont hwall hlim_top hh_meas hh_bdd hneg

/-- Periodic virial at any nonempty admissible class, including either mean constraint. -/
theorem thm_6a_periodic_any_class {γ : R2 → ℝ} {γ_min w d : ℝ} (hγ_min : 0 < γ_min)
    (hγ_ge : ∀ q, γ_min ≤ γ q) {g_wall : EReal} {φ : ℝ → ℝ} {h_tilde : Torus2 → ℝ}
    {Adm : Set TorusL2} (hne : Adm.Nonempty) :
    let PiStar : ℝ → ℝ := fun L =>
      sInf {y : ℝ | ∃ u ∈ Adm, y = L * U_per_aniso γ 1 u + L ^ 2 * Phi1 g_wall w φ h_tilde d u}
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun s => PiStar s⁻¹ * s ^ 2) ∧
    (∀ L : ℝ, 0 < L →
      (∃ Dp : ℝ, HasDerivWithinAt PiStar Dp (Set.Ici L) L) ∧
      (∃ Dm : ℝ, HasDerivWithinAt PiStar Dm (Set.Iic L) L)) ∧
    Set.Countable {L ∈ Set.Ioi (0 : ℝ) | ¬ DifferentiableAt ℝ PiStar L} ∧
    (∀ (L : ℝ) (u : TorusL2), 0 < L → u ∈ Adm →
      PiStar L = L * U_per_aniso γ 1 u + L ^ 2 * Phi1 g_wall w φ h_tilde d u →
      let Ue := L * U_per_aniso γ 1 u
      let Ua := -(L ^ 2 * Phi1 g_wall w φ h_tilde d u)
      (∀ Dp : ℝ, HasDerivWithinAt PiStar Dp (Set.Ici L) L → L * Dp ≤ Ue - 2 * Ua) ∧
      (∀ Dm : ℝ, HasDerivWithinAt PiStar Dm (Set.Iic L) L → Ue - 2 * Ua ≤ L * Dm) ∧
      (∀ D : ℝ, HasDerivAt PiStar D L → Ue - 2 * Ua = L * D)) := by
  intro PiStar
  have hU : ∀ u : TorusL2, 0 ≤ U_per_aniso γ 1 u := fun u =>
    mul_nonneg (by norm_num) (tsum_nonneg fun m => by
      have := torusFreq_nonneg m
      have := hγ_min.trans_le (hγ_ge (WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))))
      positivity)
  have : Nonempty Adm := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let a : Adm → ℝ := fun u => U_per_aniso γ 1 u.1
  let b : Adm → ℝ := fun u => -(Phi1 g_wall w φ h_tilde d u.1)
  have h_inf : ∀ L : ℝ, 0 < L →
      IsGLB (Set.range (fun v : Adm => L * a v - L ^ 2 * b v)) (PiStar L) := by
    intro L hL
    have hrange : Set.range (fun v : Adm => L * a v - L ^ 2 * b v) =
        {y : ℝ | ∃ u ∈ Adm, y = L * U_per_aniso γ 1 u + L ^ 2 * Phi1 g_wall w φ h_tilde d u} := by
      ext y; simp only [Set.mem_range, Set.mem_ofPred_eq, a, b, mul_neg, sub_neg_eq_add]
      exact ⟨fun ⟨⟨u, hu⟩, he⟩ => ⟨u, hu, he.symm⟩, fun ⟨u, hu, he⟩ => ⟨⟨u, hu⟩, he.symm⟩⟩
    rw [hrange]
    refine isGLB_csInf ⟨_, hne.choose, hne.choose_spec, rfl⟩ ⟨-(L ^ 2 * w), ?_⟩
    rintro _ ⟨u, _, rfl⟩
    nlinarith [mul_nonneg hL.le (hU u), mul_le_mul_of_nonneg_left
      (Phi1_ge_neg_w g_wall w φ h_tilde d u) (sq_nonneg L)]
  have hv := theorem_1d_periodic_virial a b PiStar h_inf
  have hr := theorem_1d_periodic_virial_regularity a b PiStar h_inf
  refine ⟨hv.1, hr.1, hr.2, fun L u hL hu hm => ?_⟩
  have hm' : PiStar L = L * a ⟨u, hu⟩ - L ^ 2 * b ⟨u, hu⟩ := by dsimp only [a, b]; linarith
  have hs := hv.2 L hL ⟨u, hu⟩ hm'
  refine ⟨fun D hD => ?_, fun D hD => ?_, fun D hD => ?_⟩
  · have h1 := hs.1 D hD; dsimp only [a, b] at h1; linarith
  · have h1 := hs.2.1 D hD; dsimp only [a, b] at h1; linarith
  · have h1 := hs.2.2 D hD; dsimp only [a, b] at h1; linarith

set_option maxHeartbeats 800000 in
/-- Under gap clearance and local domination, the free mean enforces
zero net load for the anisotropic spectrum as well. -/
theorem thm_6a_periodic_zero_load {γ : R2 → ℝ} {w d s ε : ℝ} {g_wall : EReal} {φ : ℝ → ℝ}
    {h_tilde B : Torus2 → ℝ} {u_star : TorusL2}
    (hε : 0 < ε)
    (hcont : ContinuousOn φ {g : ℝ | g_wall < (g : EReal)})
    (hwall : HasCoerciveWall g_wall φ)
    (hφ_diff : ∀ g : ℝ, g_wall < (g : EReal) → DifferentiableAt ℝ φ g)
    (hφ_lb : ∀ g : ℝ, g_wall < (g : EReal) → -w ≤ φ g)
    (hh_meas : Measurable h_tilde)
    (hu_mem : u_star ∈ AdmFree g_wall w φ h_tilde d)
    (hu_min : ∀ v ∈ AdmFree g_wall w φ h_tilde d,
      s * U_per_aniso γ 1 u_star + Phi1 g_wall w φ h_tilde d u_star ≤
        s * U_per_aniso γ 1 v + Phi1 g_wall w φ h_tilde d v)
    (hclear : ∀ᵐ x : Torus2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      g_wall < ((((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d) : EReal))
    (hB_int : Integrable B volume)
    (hdom : ∀ᵐ x : Torus2 ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖deriv φ (((u_star : Torus2 → ℂ) x).re + t + h_tilde x - d)‖ ≤ B x) :
    ∫ x : Torus2, deriv φ (((u_star : Torus2 → ℂ) x).re + h_tilde x - d) = 0 := by
  have hshift : ∀ u t, U_per_aniso γ 1 (u + torusConst t) = U_per_aniso γ 1 u := by
    intro u c
    unfold U_per_aniso
    congr 1
    refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · subst hm; simp [torusFreq_zero]
    · have hc_add : mFourierCoeff ((u + torusConst c : TorusL2) : Torus2 → ℂ) m =
          mFourierCoeff (u : Torus2 → ℂ) m + mFourierCoeff (torusConst c : Torus2 → ℂ) m := by
        have h1 := mFourierBasis_repr (u + torusConst c) m
        have h2 := mFourierBasis_repr u m
        have h3 := mFourierBasis_repr (torusConst c) m
        rw [← h1, ← h2, ← h3, map_add, FunLike.coe_add, Pi.add_apply]
      rw [hc_add, mFourierCoeff_torusConst, ite_eq_right hm, add_zero]
  exact periodic_zero_load_of_shift_invariant (U_per_aniso γ 1) hshift
    hε hcont hwall hφ_diff hφ_lb hh_meas hu_mem hu_min hclear hB_int hdom

/-- Anisotropic variational zero-load roughness conformation energy `U_rough_anisoENN`. -/
noncomputable def U_rough_anisoENN (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2) (h : R2 → ℝ) : ENNReal :=
  ⨅ (d : ℝ) (u : R2 → ℝ) (_ : FiniteField u)
    (_ : ∀ᵐ x ∂volume.restrict Ω, u x = d - h x)
    (_ : Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) volume),
    ENNReal.ofReal (U_el_aniso γ (FS.F u))

/-- Anisotropic flat-punch dilation energy $\lambda \mapsto \frac{1}{2} K_{\mathrm{aniso}}(x_0 + \lambda(\Omega - x_0)) d^2$. -/
noncomputable def flatEnergy_aniso (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2)
    (x₀ : R2) (d lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (K_anisoENN FS γ ((fun x : R2 => x₀ + lam • (x - x₀)) '' Ω)).toReal * d ^ 2

lemma aniso_B_shift (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    {u v w : R2 → ℝ} (hu : FiniteField u) (hv : FiniteField v) (hw : FiniteField w) (c : ℝ) :
    B_el_aniso γ (FS.F (fun x => u x + c * v x)) (FS.F w) =
      B_el_aniso γ (FS.F u) (FS.F w) + c * B_el_aniso γ (FS.F v) (FS.F w) := by
  let u₀ : R2 → ℝ := fun x => u x + c * v x
  have hlin' : FS.F u₀ =ᵐ[volume] fun q => FS.F u q + ((c : ℝ) : ℂ) * FS.F v q := by
    simpa only [u₀, one_mul, Complex.ofReal_one] using FS.linear_ae 1 (c) u v hu hv
  unfold B_el_aniso
  have hcongr : (∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u₀ q * star (FS.F w q)).re) =
      ∫ q : R2, ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u q * star (FS.F w q)).re +
        (c) * ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F v q * star (FS.F w q)).re)) := by
    refine integral_congr_ae ?_
    filter_upwards [hlin'] with q hq
    rw [hq, add_mul, Complex.add_re, mul_assoc ((c : ℝ) : ℂ), Complex.re_ofReal_mul]; ring
  rw [hcongr, integral_add
    (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu hw)
    ((integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hv hw).const_mul (c)),
    integral_const_mul]

/-- **Theorem 6(a)(i) — 2(a) Complete Orthogonal Pythagorean Decomposition (with $v_\Omega = 1$ on $\Omega$,
$d = d_0 - F/K$, and attainment of `U_rough_anisoENN` by $u_0$), 2(b) Hadamard–Kendall Identity &
Pinned Flat-Punch Ceiling, and 5(a)(i)-(ii) Cohesive Flat-Punch Envelope — ALL TIED DIRECTLY TO
`U_el_aniso`, `B_el_aniso`, and `K_anisoENN`!** -/
theorem thm_6a_pythagorean_and_flat_punch {B : Type*} [MeasurableSpace B]
    (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min : ℝ} (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {Ω : Set R2} (hm : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {w σ₀ K F_pull d : ℝ} (hw : 0 < w) (hK : 0 < K)
    (hK_eq : K_anisoENN FS γ Ω = ENNReal.ofReal K)
    {v_Ω : R2 → ℝ} (hv_fin : FiniteField v_Ω)
    (hv_tr : ∀ᵐ x ∂volume.restrict Ω, v_Ω x = 1)
    (hv_en : 2 * U_el_aniso γ (FS.F v_Ω) = K) :
    -- (1) Theorem 2(a): Orthogonality, Pythagorean decomposition, d = d₀ - F/K, AND u₀ attains U_rough_anisoENN!
    (∀ (u h : R2 → ℝ), FiniteField u →
      (∀ᵐ x ∂volume.restrict Ω, u x = d - h x) →
      (∀ v : R2 → ℝ, FiniteField v → (∀ᵐ x ∂volume.restrict Ω, v x = d - h x) →
        U_el_aniso γ (FS.F u) ≤ U_el_aniso γ (FS.F v)) →
      F_pull = -B_el_aniso γ (FS.F u) (FS.F v_Ω) →
      let d₀ : ℝ := d + F_pull / K
      let u₀ : R2 → ℝ := fun x => u x + (F_pull / K) * v_Ω x
      d = d₀ - F_pull / K ∧
      (∀ᵐ x ∂volume.restrict Ω, u₀ x = d₀ - h x) ∧
      B_el_aniso γ (FS.F u₀) (FS.F v_Ω) = 0 ∧
      U_el_aniso γ (FS.F u) = U_el_aniso γ (FS.F u₀) + F_pull ^ 2 / (2 * K) ∧
      U_rough_anisoENN FS γ Ω h = ENNReal.ofReal (U_el_aniso γ (FS.F u₀))) ∧
    -- (2) Theorem 5(a)(i)-(ii): Cohesive flat-punch envelope deriving F ≤ σ₀|Ω| and U ≤ w|Ω| directly!
    (0 ≤ F_pull → ∀ (u p : R2 → ℝ) (φ : ℝ → ℝ), FiniteField u →
      Integrable p (volume.restrict Ω) →
      Integrable (fun x => φ (u x - d)) (volume.restrict Ω) →
      F_pull = -B_el_aniso γ (FS.F u) (FS.F v_Ω) →
      F_pull = ∫ x in Ω, p x →
      (∀ x ∈ Ω, p x ≤ σ₀) →
      U_el_aniso γ (FS.F u) + ∫ x in Ω, φ (u x - d) ≤ 0 →
      (∀ x ∈ Ω, -w ≤ φ (u x - d)) →
      F_pull ≤ min (σ₀ * volume.real Ω) (Real.sqrt (2 * w * K * volume.real Ω))) ∧
    -- (3) Theorem 2(b): Hadamard–Kendall identity (DERIVED from K_anisoENN_scale + translate!),
    --     pinned positive-projection ceiling, and star-shaped bound F_pull ≤ F_EB(w, K, |Ω|)!
    (0 ≤ F_pull → F_pull = K * (-d) →
      ∀ (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ),
        (∀ s, 0 ≤ G_loc s) → (∀ s, G_loc s ≤ w) →
        (∀ x₀ : R2, Integrable (fun s => G_loc s * inner ℝ (pos s - x₀) (normal s)) μB) →
        (∀ x₀ : R2, Integrable (fun s => max (inner ℝ (pos s - x₀) (normal s)) 0) μB) →
        (∀ x₀ : R2, HasDerivAt (flatEnergy_aniso FS γ Ω x₀ d)
          (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1) →
        (∀ x₀ : R2, F_pull ^ 2 / (2 * K) =
          ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) ∧
        F_pull ≤ projectionCeiling w K μB pos normal ∧
        (∀ x₀ : R2, (∀ s, 0 ≤ inner ℝ (pos s - x₀) (normal s)) →
          (1 / 2 : ℝ) * (∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB) = volume.real Ω →
          F_pull ≤ F_EB w K (volume.real Ω))) := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hv_int := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv_fin
  have hfin_Ω : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  -- Euler–Lagrange orthogonality of v_Ω against any η = 0 on Ω!
  have hv_EL : ∀ η : R2 → ℝ, FiniteField η → (∀ᵐ x ∂volume.restrict Ω, η x = 0) →
      B_el_aniso γ (FS.F v_Ω) (FS.F η) = 0 := by
    intro η hη hη0
    by_contra hne
    set t : ℝ := -B_el_aniso γ (FS.F v_Ω) (FS.F η) / (2 * U_el_aniso γ (FS.F η) + 1)
    have hUη := U_el_aniso_nonneg hγ_pos (FS.F η)
    have hw_ff := hv_fin.shift hη t
    have hw_tr : ∀ᵐ x ∂volume.restrict Ω, v_Ω x + t * η x = 1 := by
      filter_upwards [hv_tr, hη0] with x h1 h2; rw [h1, h2]; ring
    have hK_le : K_anisoENN FS γ Ω ≤ ENNReal.ofReal (2 * U_el_aniso γ (FS.F (fun x => v_Ω x + t * η x))) := by
      have h1 : K_anisoENN FS γ Ω ≤ 2 * ENNReal.ofReal (U_el_aniso γ (FS.F (fun x => v_Ω x + t * η x))) :=
        mul_le_mul_of_nonneg_left (iInf_le_of_le _ (iInf_le_of_le hw_ff (iInf_le_of_le hw_tr
          (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hw_ff))))) bot_le
      rwa [show 2 * ENNReal.ofReal (U_el_aniso γ (FS.F (fun x => v_Ω x + t * η x))) =
        ENNReal.ofReal (2 * U_el_aniso γ (FS.F (fun x => v_Ω x + t * η x))) by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num] at h1
    rw [hK_eq] at hK_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by linarith [U_el_aniso_nonneg hγ_pos (FS.F (fun x => v_Ω x + t * η x))])).mp hK_le
    have hexp := U_el_aniso_add_smul FS hγ_pos hv_fin hη t hv_int
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hη)
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hv_fin hη)
    have hEq_t : t * (2 * U_el_aniso γ (FS.F η) + 1) = -B_el_aniso γ (FS.F v_Ω) (FS.F η) :=
      div_mul_cancel₀ _ (by linarith)
    have h0_le : 0 ≤ t * B_el_aniso γ (FS.F v_Ω) (FS.F η) + t ^ 2 * U_el_aniso γ (FS.F η) := by linarith
    have hmul := mul_nonneg h0_le (sq_nonneg (2 * U_el_aniso γ (FS.F η) + 1))
    have hsimp : (t * B_el_aniso γ (FS.F v_Ω) (FS.F η) + t ^ 2 * U_el_aniso γ (FS.F η)) *
        (2 * U_el_aniso γ (FS.F η) + 1) ^ 2 =
        -(B_el_aniso γ (FS.F v_Ω) (FS.F η)) ^ 2 * (U_el_aniso γ (FS.F η) + 1) := by
      have h1 := congrArg (fun z => z * B_el_aniso γ (FS.F v_Ω) (FS.F η) * (2 * U_el_aniso γ (FS.F η) + 1)) hEq_t
      have h2 := congrArg (fun z => z ^ 2 * U_el_aniso γ (FS.F η)) hEq_t
      linarith
    rw [hsimp] at hmul
    nlinarith [sq_pos_of_ne_zero hne]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Theorem 2(a): Orthogonality, Pythagorean decomposition, d = d₀ - F/K, AND u₀ attains U_rough_anisoENN!
    intro u h hu hu_tr hu_min hF_eq d₀ u₀
    have hint_u := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu
    have hint_uv := integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu hv_fin
    have hu₀_ff : FiniteField u₀ := hu.shift hv_fin (F_pull / K)
    have hu₀_tr : ∀ᵐ x ∂volume.restrict Ω, u₀ x = d₀ - h x := by
      filter_upwards [hu_tr, hv_tr] with x h1 h2; dsimp only [u₀, d₀]; rw [h1, h2]; ring
    have hB_lin : ∀ (w_test : R2 → ℝ), FiniteField w_test →
        B_el_aniso γ (FS.F u₀) (FS.F w_test) =
        B_el_aniso γ (FS.F u) (FS.F w_test) + (F_pull / K) * B_el_aniso γ (FS.F v_Ω) (FS.F w_test) := by
      intro w_test hw_test
      exact aniso_B_shift FS hγ_min hγ_meas hγ_ge hu hv_fin hw_test (F_pull / K)
    have horth : B_el_aniso γ (FS.F u₀) (FS.F v_Ω) = 0 := by
      rw [hB_lin v_Ω hv_fin, B_el_aniso_self, hv_en, show B_el_aniso γ (FS.F u) (FS.F v_Ω) = -F_pull by linarith]
      field_simp [hK.ne']; ring
    have hexp := U_el_aniso_add_smul FS hγ_pos hu hv_fin (F_pull / K) hint_u hv_int hint_uv
    have hpyth : U_el_aniso γ (FS.F u) = U_el_aniso γ (FS.F u₀) + F_pull ^ 2 / (2 * K) := by
      change U_el_aniso γ (FS.F u₀) = U_el_aniso γ (FS.F u) +
          (F_pull / K) * B_el_aniso γ (FS.F u) (FS.F v_Ω) + (F_pull / K) ^ 2 * U_el_aniso γ (FS.F v_Ω) at hexp
      have hUv : U_el_aniso γ (FS.F v_Ω) = K / 2 := by linarith
      rw [hUv, show B_el_aniso γ (FS.F u) (FS.F v_Ω) = -F_pull by linarith] at hexp
      have halg : (F_pull / K) * (-F_pull) + (F_pull / K) ^ 2 * (K / 2) = -(F_pull ^ 2 / (2 * K)) := by
        field_simp [hK.ne']; ring
      linarith
    -- Euler–Lagrange orthogonality of u (hence u₀) against any η = 0 on Ω!
    have hu_EL : ∀ η : R2 → ℝ, FiniteField η → (∀ᵐ x ∂volume.restrict Ω, η x = 0) →
        B_el_aniso γ (FS.F u) (FS.F η) = 0 := by
      intro η hη hη0
      by_contra hne
      set t : ℝ := -B_el_aniso γ (FS.F u) (FS.F η) / (2 * U_el_aniso γ (FS.F η) + 1)
      have hUη := U_el_aniso_nonneg hγ_pos (FS.F η)
      have hle := hu_min (fun x => u x + t * η x) (hu.shift hη t) (by
        filter_upwards [hu_tr, hη0] with x h1 h2; rw [h1, h2]; ring)
      have hexp' := U_el_aniso_add_smul FS hγ_pos hu hη t hint_u
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hη)
        (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu hη)
      have hEq_t : t * (2 * U_el_aniso γ (FS.F η) + 1) = -B_el_aniso γ (FS.F u) (FS.F η) :=
        div_mul_cancel₀ _ (by linarith)
      have h0_le : 0 ≤ t * B_el_aniso γ (FS.F u) (FS.F η) + t ^ 2 * U_el_aniso γ (FS.F η) := by linarith
      have hmul := mul_nonneg h0_le (sq_nonneg (2 * U_el_aniso γ (FS.F η) + 1))
      have hsimp : (t * B_el_aniso γ (FS.F u) (FS.F η) + t ^ 2 * U_el_aniso γ (FS.F η)) *
          (2 * U_el_aniso γ (FS.F η) + 1) ^ 2 =
          -(B_el_aniso γ (FS.F u) (FS.F η)) ^ 2 * (U_el_aniso γ (FS.F η) + 1) := by
        have h1 := congrArg (fun z => z * B_el_aniso γ (FS.F u) (FS.F η) * (2 * U_el_aniso γ (FS.F η) + 1)) hEq_t
        have h2 := congrArg (fun z => z ^ 2 * U_el_aniso γ (FS.F η)) hEq_t
        linarith
      rw [hsimp] at hmul
      nlinarith [sq_pos_of_ne_zero hne]
    -- Prove u₀ attains U_rough_anisoENN FS γ Ω h!
    have hatt_rough : U_rough_anisoENN FS γ Ω h = ENNReal.ofReal (U_el_aniso γ (FS.F u₀)) := by
      unfold U_rough_anisoENN
      apply le_antisymm
      · exact iInf_le_of_le d₀ (iInf_le_of_le u₀ (iInf_le_of_le hu₀_ff (iInf_le_of_le hu₀_tr
          (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu₀_ff)))))
      · refine le_iInf fun d' => le_iInf fun v => le_iInf fun hv => le_iInf fun hv_tr' => le_iInf fun _ => ?_
        apply ENNReal.ofReal_le_ofReal
        -- Write v = u₀ + (d' - d₀) * v_Ω + η where η = 0 on Ω!
        let w_diff : R2 → ℝ := fun x => v x - u₀ x
        have hw_ff : FiniteField w_diff := by
          have := hv.shift hu₀_ff (-1); simpa only [neg_one_mul, ← sub_eq_add_neg] using this
        let η : R2 → ℝ := fun x => w_diff x - (d' - d₀) * v_Ω x
        have hη_ff : FiniteField η := by
          have := hw_ff.shift hv_fin (-(d' - d₀))
          simpa only [neg_mul, ← sub_eq_add_neg] using this
        have hη0 : ∀ᵐ x ∂volume.restrict Ω, η x = 0 := by
          filter_upwards [hv_tr', hu₀_tr, hv_tr] with x h1 h2 h3
          dsimp only [η, w_diff]; rw [h1, h2, h3]; ring
        have hB_η : B_el_aniso γ (FS.F u₀) (FS.F η) = 0 := by
          rw [hB_lin η hη_ff, hu_EL η hη_ff hη0, hv_EL η hη_ff hη0]; ring
        have hB_w : B_el_aniso γ (FS.F u₀) (FS.F w_diff) = 0 := by
          have hae_w : w_diff =ᵐ[volume] fun x => (d' - d₀) * v_Ω x + 1 * η x :=
            Eventually.of_forall fun x => by dsimp only [η]; ring
          have hlin := FS.linear_ae (d' - d₀) 1 v_Ω η hv_fin hη_ff
          have hzero_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
          have hff_rhs : FiniteField (fun x => (d' - d₀) * v_Ω x + 1 * η x) := by
            have h1 : FiniteField (fun x => (d' - d₀) * v_Ω x) := by
              have h2 : (fun x => (d' - d₀) * v_Ω x) = fun x => 0 + (d' - d₀) * v_Ω x := by ext x; ring
              rw [h2]; exact hzero_ff.shift hv_fin _
            exact h1.shift hη_ff 1
          have hF_w : FS.F w_diff =ᵐ[volume] fun q => ((d' - d₀ : ℝ) : ℂ) * FS.F v_Ω q + FS.F η q := by
            filter_upwards [FS.congr_ae hw_ff hff_rhs hae_w, hlin] with q h1 h2
            rw [h1, h2]; simp
          unfold B_el_aniso
          have hcongr : (∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u₀ q * star (FS.F w_diff q)).re) =
              ∫ q : R2, ((d' - d₀) * ((1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u₀ q * star (FS.F v_Ω q)).re) +
                (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * (FS.F u₀ q * star (FS.F η q)).re) := by
            refine integral_congr_ae ?_
            filter_upwards [hF_w] with q hq
            rw [hq, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, mul_add, Complex.add_re]
            have hre : (FS.F u₀ q * ((starRingEnd ℂ) (FS.F v_Ω q) * ((d' - d₀ : ℝ) : ℂ))).re =
                (d' - d₀) * (FS.F u₀ q * (starRingEnd ℂ) (FS.F v_Ω q)).re := by
              rw [← mul_assoc, mul_comm _ ((d' - d₀ : ℝ) : ℂ), Complex.re_ofReal_mul]
            rw [hre, ← Complex.star_def]; ring
          rw [hcongr, integral_add
            ((integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu₀_ff hv_fin).const_mul _)
            (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu₀_ff hη_ff),
            integral_const_mul]
          change (d' - d₀) * B_el_aniso γ (FS.F u₀) (FS.F v_Ω) + B_el_aniso γ (FS.F u₀) (FS.F η) = 0
          rw [horth, hB_η]; ring
        have hv_eq : v =ᵐ[volume] fun x => u₀ x + 1 * w_diff x :=
          Eventually.of_forall fun x => by dsimp only [w_diff]; ring
        have hexp_v := U_el_aniso_add_smul FS hγ_pos hu₀_ff hw_ff 1
          (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu₀_ff)
          (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hw_ff)
          (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu₀_ff hw_ff)
        rw [← U_el_aniso_congr_ae FS γ hv (hu₀_ff.shift hw_ff 1) hv_eq, hB_w] at hexp_v
        linarith [U_el_aniso_nonneg hγ_pos (FS.F w_diff)]
    exact ⟨by dsimp only [d₀]; ring, hu₀_tr, horth, hpyth, hatt_rough⟩
  · -- (2) Theorem 5(a)(i)-(ii): Derive F ≤ σ₀|Ω| and U ≤ w|Ω|, then Cauchy–Schwarz!
    intro hF u p φ hu hint_p hint_φ hF_inner hF_int hp_le hPi_le hφ_ge
    have hF_str : F_pull ≤ σ₀ * volume.real Ω := by
      rw [hF_int]
      calc (∫ x in Ω, p x) ≤ ∫ _x in Ω, σ₀ :=
            integral_mono_ae hint_p (integrable_const σ₀) ((ae_restrict_mem hm).mono hp_le)
        _ = σ₀ * volume.real Ω := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hU_le : U_el_aniso γ (FS.F u) ≤ w * volume.real Ω := by
      have hφ_lb : -w * volume.real Ω ≤ ∫ x in Ω, φ (u x - d) := by
        calc -w * volume.real Ω = ∫ _x in Ω, (-w : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in Ω, φ (u x - d) :=
              integral_mono_ae (integrable_const (-w)) hint_φ ((ae_restrict_mem hm).mono hφ_ge)
      linarith
    apply le_min hF_str
    have hcs := B_el_aniso_cauchy_schwarz FS hγ_pos hu hv_fin
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu) hv_int
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu hv_fin)
    rw [show B_el_aniso γ (FS.F u) (FS.F v_Ω) = -F_pull by linarith, neg_sq] at hcs
    have h2v : 4 * U_el_aniso γ (FS.F u) * U_el_aniso γ (FS.F v_Ω) = 2 * K * U_el_aniso γ (FS.F u) := by
      have : U_el_aniso γ (FS.F v_Ω) = K / 2 := by linarith
      rw [this]; ring
    have h2w : 2 * K * U_el_aniso γ (FS.F u) ≤ 2 * w * K * volume.real Ω := by
      have hmul := mul_le_mul_of_nonneg_left hU_le (by positivity : 0 ≤ 2 * K); linarith
    exact (Real.le_sqrt hF (by positivity)).mpr (by linarith)
  · -- (3) Theorem 2(b): Derive Hadamard–Kendall from K_anisoENN_scale + K_anisoENN_translate!
    intro hF hFd μB pos normal G_loc hG_nn hG_le hint_G hint_pos hHad
    have hHK : ∀ x₀ : R2, F_pull ^ 2 / (2 * K) =
        ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB := by
      intro x₀
      have hflat_lin : ∀ lam : ℝ, 0 < lam →
          flatEnergy_aniso FS γ Ω x₀ d lam = lam * ((1 / 2 : ℝ) * K * d ^ 2) := by
        intro lam hlam
        unfold flatEnergy_aniso
        have hset : (fun x : R2 => x₀ + lam • (x - x₀)) '' Ω =
            (fun y : R2 => y + x₀) '' ((fun z : R2 => lam • z) '' ((fun x : R2 => x + (-x₀)) '' Ω)) := by
          ext y; simp only [Set.mem_image]
          constructor
          · rintro ⟨x, hxΩ, rfl⟩
            exact ⟨lam • (x + (-x₀)), ⟨x + (-x₀), ⟨x, hxΩ, rfl⟩, rfl⟩, by rw [← sub_eq_add_neg]; abel⟩
          · rintro ⟨_, ⟨_, ⟨x, hxΩ, rfl⟩, rfl⟩, rfl⟩
            exact ⟨x, hxΩ, by rw [← sub_eq_add_neg]; abel⟩
        rw [hset, K_anisoENN_translate, K_anisoENN_scale FS hγ_pos hγ_hom _ hlam,
          K_anisoENN_translate, hK_eq, ← ENNReal.ofReal_mul hlam.le,
          ENNReal.toReal_ofReal (by positivity)]; ring
      have hd_flat : HasDerivAt (flatEnergy_aniso FS γ Ω x₀ d) ((1 / 2 : ℝ) * K * d ^ 2) 1 := by
        have hlin : HasDerivAt (fun lam : ℝ => lam * ((1 / 2 : ℝ) * K * d ^ 2)) ((1 / 2 : ℝ) * K * d ^ 2) 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((1 / 2 : ℝ) * K * d ^ 2)
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds zero_lt_one] with lam hlam; exact hflat_lin lam hlam
      have heq := hd_flat.unique (hHad x₀)
      have hFK : F_pull ^ 2 / (2 * K) = (1 / 2 : ℝ) * K * d ^ 2 := by rw [hFd]; field_simp [hK.ne']
      linarith
    have hle_each : ∀ x₀ : R2, F_pull ≤ Real.sqrt (4 * w * K * A_plus μB pos normal x₀) := by
      intro x₀
      have h1 := hHK x₀
      have hle_int : ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB ≤
          w * ∫ s : B, max (inner ℝ (pos s - x₀) (normal s)) 0 ∂μB := by
        rw [← integral_const_mul]
        refine integral_mono (hint_G x₀) ((hint_pos x₀).const_mul w) fun s => ?_
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hG_nn s)).trans
          (mul_le_mul_of_nonneg_right (hG_le s) (le_max_right _ _))
      have hsq : F_pull ^ 2 ≤ 4 * w * K * A_plus μB pos normal x₀ := by
        unfold A_plus
        have h2 : F_pull ^ 2 / (2 * K) ≤
            2 * w * ((1 / 2) * ∫ s : B, max (inner ℝ (pos s - x₀) (normal s)) 0 ∂μB) := by linarith
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * K)
        have hcancel : 2 * K * (F_pull ^ 2 / (2 * K)) = F_pull ^ 2 := by field_simp [hK.ne']
        linarith
      have hAp_nn : 0 ≤ A_plus μB pos normal x₀ :=
        mul_nonneg (by norm_num) (integral_nonneg fun s => le_max_right _ _)
      exact (Real.le_sqrt hF (by positivity)).mpr hsq
    refine ⟨hHK, le_ciInf hle_each, fun x₀ hstar hdiv => ?_⟩
    have hA_eq : A_plus μB pos normal x₀ = volume.real Ω := by
      unfold A_plus; simp_rw [fun s => max_eq_left (hstar s)]; exact hdiv
    simpa only [hA_eq, F_EB] using hle_each x₀

/-- **Theorem 6(a)(i) — 5(b)(i)-(ii) Anisotropic Rigid/DMT Ceiling & All-$\mu_T$ Homogeneous Cohesive Virial:**
1. **(5(b)(i)) Rigid/DMT coarea ceiling (`thm_5b_rigid`):** elasticity-independent, holds identically
   for every 21-constant anisotropic crystal: $F = 2\pi \sqrt{R_1 R_2}(-\phi(-d)) \le 2\pi w \sqrt{R_1 R_2}$
   with equality iff $\phi(-d) = -w$;
2. For a homogeneous profile satisfying Euler's identity, the
   dilation minimum and the differentiation hypotheses yield
   $$U_{\mathrm{el}}^{\mathrm{aniso}}[u] - \alpha \int_{\mathbb{R}^2} p(\mathbf{x})\,h(\mathbf{x})\,d\mathbf{x}
     = 2 U_{\mathrm{adh}}[u]!$$ -/
theorem thm_6a_rigid_and_homogeneous_virial (FS : FourierScaling2D) {γ : R2 → ℝ}
    (hγ_hom : ∀ (lam : ℝ), 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {α d ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hp : ∀ x : R2, p x = -deriv φ (u x + h x - d))
    (heuler : ∀ x : R2, x ≠ 0 → fderiv ℝ h x x = α * h x)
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
      (fun lam : ℝ => U_el_aniso γ (FS.F (dilate lam u)) + Phi_cohesive φ (dilate lam u) h d) 1) :
    -- (1) Exact paper 5(b)(ii) all-μ_T anisotropic homogeneous cohesive virial:
    U_el_aniso γ (FS.F u) - α * ∫ x : R2, p x * h x = 2 * U_adh φ u h d ∧
    -- (2) Exact paper 5(b)(i) elasticity-independent rigid/DMT coarea ceiling (thm_5b_rigid):
    (∀ {r s d₀ w : ℝ}, 0 < r → 0 < s →
      (∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ φ (t - d₀)) →
      Tendsto φ atTop (𝓝 0) →
      IntegrableOn (fun t => deriv φ (t - d₀)) (Ioi 0) volume →
      -w ≤ φ (-d₀) →
      let F := ∫ x, deriv φ (ellipsoidProfile r s x - d₀)
      Integrable (fun x => deriv φ (ellipsoidProfile r s x - d₀)) volume ∧
      F = 2 * Real.pi * √(r * s) * (-φ (-d₀)) ∧
      F ≤ 2 * Real.pi * w * √(r * s) ∧
      (F = 2 * Real.pi * w * √(r * s) ↔ φ (-d₀) = -w)) := by
  have hvir := (thm_6a_cohesive_virial_and_trans FS hγ_hom hε hp h_meas h_int_phi
    h_meas' h_bound_int h_dom h_diff h_loc_min).1
  have hph_eq : (∫ x : R2, p x * fderiv ℝ h x x) = α * ∫ x : R2, p x * h x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hnz : ∀ᵐ x : R2 ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hnz] with x hx; rw [heuler x hx]; ring
  rw [hph_eq] at hvir
  exact ⟨hvir, fun hr hs hd hlim hi hmin => thm_5b_rigid hr hs hd hlim hi hmin⟩

/-! ### Part 2: Theorem 6(a)(ii) — Isotropic Lower Bounds with $E^*_{\min} = 2 / \gamma_{\max}$ (4(a), 4(b), 4(c)) -/

/-- **Theorem 6(a)(ii) — Anisotropic Stiffness Lower Bound $K_{\mathrm{aniso}}(\Omega) \ge 2 E^*_{\min} \sqrt{|\Omega| / \pi}$
and 4(a) Roughness Floor with $E^*_{\min} = 2 / \gamma_{\max}$:** -/
theorem thm_6a_stiffness_and_roughness_lower_bounds
    (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_max : ℝ}
    (hγ_max : 0 < γ_max) (hγ_meas : Measurable γ) (hγ_pos : ∀ q, 0 < γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData (2 / γ_max) (by positivity))
    (R : RieszHalfSpace) (AL : AlmgrenLiebInput (2 / γ_max))
    {Ω : Set R2} (hm : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    let E_min := 2 / γ_max
    let a := Real.sqrt (volume.real Ω / Real.pi)
    ENNReal.ofReal (2 * E_min * a) ≤ K_anisoENN FS γ Ω ∧
    (∀ (u h : R2 → ℝ) (d : ℝ), FiniteField u →
      (∀ᵐ x ∂volume.restrict Ω, u x = d - h x) →
      Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) volume →
      U_gag E_min Ω h ≤ U_el_aniso γ (FS.F u)) := by
  intro E_min a
  have hE_min : 0 < E_min := by unfold E_min; positivity
  have hU_ge : ∀ u : R2 → ℝ, FiniteField u →
      Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) volume →
      U_el E_min u ≤ U_el_aniso γ (FS.F u) := fun u hu hint_a => by
    rw [← FS.plancherel_U_el E_min hE_min u hu]
    exact U_el_aniso_ge_isotropic hγ_pos hγ_le (FS.F u) (FS.plancherel_int u hu) hint_a
  constructor
  · have h4c := (thm_4c_complete D R AL (N := 1) (fun _ => Ω) (fun _ => hm)
      (fun _ => hbdd) (by simpa only [iUnion_const] using hp) (by simpa only [iUnion_const] using hf)).1
    simp only [iUnion_const] at h4c
    refine h4c.trans ?_
    refine le_trans ?_ (K_anisoENN_obs_le FS γ Ω)
    unfold K_varENN K_anisoENN_obs
    apply mul_le_mul_of_nonneg_left _ bot_le
    refine le_iInf fun v => le_iInf fun hv => le_iInf fun hvge => le_iInf fun hint_a => ?_
    have hle_v : U_elENN E_min v ≤ ENNReal.ofReal (U_el_aniso γ (FS.F v)) := by
      have hfin_v : U_elENN E_min v ≠ ⊤ := Galin.finite_elastic hv E_min
      rw [← ENNReal.ofReal_toReal hfin_v]
      exact ENNReal.ofReal_le_ofReal (hU_ge v hv hint_a)
    have hle_inf : (⨅ (u : R2 → ℝ) (_ : Measurable u) (_ : MemLp u 4 volume)
        (_ : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ u x), U_elENN E_min u) ≤ U_elENN E_min v :=
      iInf_le_of_le v (iInf_le_of_le hv.1 (iInf_le_of_le hv.2.1 (iInf_le _ hvge)))
    exact hle_inf.trans hle_v
  · intro u h d hu hubc hint_a
    exact theorem_6a_aniso_rough_floor hγ_pos hγ_le hu.1 hubc (Galin.finite_elastic hu E_min)
      (FS.plancherel_U_el E_min hE_min u hu) (FS.plancherel_int u hu) hint_a

/-- **Theorem 6(a)(ii) — 4(b)(i)-(iii) Anisotropic Dyadic Roughness Destruction Bounds with
$E^*_{\min} = 2 / \gamma_{\max}$:**
Includes `MemLp h 2 (volume.restrict Ω)` in 4(b)(i) AND quantifies 4(b)(ii) over EVERY $\delta > 0$
with $0 < \mathrm{volume}(\mathrm{densityCore}\,\Omega\,\delta)$! -/
theorem thm_6a_dyadic_roughness_bounds (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_max : ℝ}
    (hγ_max : 0 < γ_max) (hγ_pos : ∀ q, 0 < γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    {Ω : Set R2} (hm : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    let E_min := 2 / γ_max
    -- (0) Anisotropic roughness dominates isotropic Gagliardo floor with E_min
    (∀ h : R2 → ℝ, U_gagENN E_min Ω h ≤ U_rough_anisoENN FS γ Ω h) ∧
    -- (1) Theorem 4(b)(i): Necessary H^{1/2}(Ω) condition INCLUDING MemLp h 2 (volume.restrict Ω)!
    (∀ (w : ℝ), 0 ≤ w → ∀ h : R2 → ℝ,
      U_rough_anisoENN FS γ Ω h ≤ ENNReal.ofReal w * volume Ω →
      MemLp h 2 (volume.restrict Ω) ∧
      gagliardoEnergyENN Ω h ≤ ENNReal.ofReal (16 * Real.pi * w / E_min) * volume Ω) ∧
    -- (2) Theorem 4(b)(ii): Deterministic dyadic destruction for EVERY δ > 0 with positive core!
    (∀ (c H : ℝ), 0 < c → H ≤ 1 / 2 →
      Tendsto (fun δ => volume (densityCore Ω δ)) (𝓝[>] (0 : ℝ)) (𝓝 (volume Ω)) ∧
      (∃ δ : ℝ, 0 < δ ∧ 0 < volume (densityCore Ω δ)) ∧
      ∀ δ : ℝ, 0 < δ → 0 < volume (densityCore Ω δ) →
        (∀ l : ℝ, 0 < l → 2 * l ≤ δ → ∀ h : R2 → ℝ, shellBound Ω h c H δ l →
          shellCost E_min c H δ l Ω ≤ U_rough_anisoENN FS γ Ω h / volume Ω) ∧
        (∀ h : ℝ → R2 → ℝ, (∀ᶠ l in 𝓝[>] 0, shellBound Ω (h l) c H δ l) →
          Tendsto (fun l => U_rough_anisoENN FS γ Ω (h l) / volume Ω) (𝓝[>] 0) (𝓝 ⊤))) ∧
    -- (3) Theorem 4(b)(iii): Random rough-surface expectation lower bound
    (∀ {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
      (c H δ l : ℝ), 0 < c → 0 < H → 0 < l → 2 * l ≤ δ →
      ∀ h : W → R2 → ℝ, Measurable (Function.uncurry h) →
      (∀ x y : R2, l ≤ ‖x - y‖ → ‖x - y‖ ≤ δ →
        ENNReal.ofReal (c * ‖x - y‖ ^ (2 * H)) ≤ ∫⁻ ω, ENNReal.ofReal ((h ω x - h ω y) ^ 2) ∂P) →
      shellCost E_min (c * 2 ^ (-(2 * H))) H δ l Ω ≤
        (∫⁻ ω, U_rough_anisoENN FS γ Ω (h ω) ∂P) / volume Ω) := by
  intro E_min
  have hE_min : 0 < E_min := by unfold E_min; positivity
  have hrough_le : ∀ h : R2 → ℝ, U_roughENN E_min Ω h ≤ U_rough_anisoENN FS γ Ω h := by
    intro h; unfold U_rough_anisoENN
    refine le_iInf fun d => le_iInf fun u => le_iInf fun hu => le_iInf fun hubc => le_iInf fun hint_a => ?_
    have h2 : U_roughENN E_min Ω h ≤ U_elENN E_min u :=
      iInf_le_of_le d (iInf_le_of_le u (iInf_le_of_le hu.1 (iInf_le _ hubc)))
    have hfin_u : U_elENN E_min u ≠ ⊤ := Galin.finite_elastic hu E_min
    have hreal := U_el_aniso_ge_isotropic hγ_pos hγ_le (FS.F u) (FS.plancherel_int u hu) hint_a
    rw [FS.plancherel_U_el E_min hE_min u hu] at hreal
    exact h2.trans (by rw [← ENNReal.ofReal_toReal hfin_u]; exact ENNReal.ofReal_le_ofReal hreal)
  have hfloor_enn : ∀ h : R2 → ℝ, U_gagENN E_min Ω h ≤ U_rough_anisoENN FS γ Ω h := fun h =>
    (theorem_4a_gagliardo_floor E_min Ω h).1.trans (hrough_le h)
  refine ⟨hfloor_enn, ?_, ?_, ?_⟩
  · -- (1) Necessary H^{1/2} condition INCLUDING MemLp h 2 (volume.restrict Ω)!
    intro w hw h had
    have hfin_aniso : U_rough_anisoENN FS γ Ω h < ⊤ :=
      lt_of_le_of_lt had (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
    have hmem_L2 : MemLp h 2 (volume.restrict Ω) := by
      unfold U_rough_anisoENN at hfin_aniso
      simp only [iInf_lt_iff] at hfin_aniso
      obtain ⟨d, u, hu, hubc, _, _⟩ := hfin_aniso
      haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
      have hu2 : MemLp u 2 (volume.restrict Ω) :=
        (hu.2.1.restrict Ω).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
      have hdiff : MemLp (fun x => d - u x) 2 (volume.restrict Ω) := (memLp_const d).sub hu2
      exact hdiff.ae_eq (hubc.mono fun x hx => by linarith)
    have hg : U_gagENN E_min Ω h ≤ ENNReal.ofReal w * volume Ω := (hfloor_enn h).trans had
    unfold U_gagENN at hg
    have hmul := mul_le_mul_of_nonneg_left hg (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal (16 * Real.pi / E_min))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (16 * Real.pi / E_min) * (E_min / (16 * Real.pi)) = 1 by field_simp [hE_min.ne', Real.pi_ne_zero],
      ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hmul
    have hrew : 16 * Real.pi / E_min * w = 16 * Real.pi * w / E_min := by ring
    exact ⟨hmem_L2, hrew ▸ hmul⟩
  · -- (2) Deterministic dyadic destruction for EVERY δ > 0 with positive density core!
    intro c H hc hH
    have hshell_rough : ∀ δ : ℝ, 0 < δ → ∀ l : ℝ, 0 < l → 2 * l ≤ δ → ∀ h : R2 → ℝ, shellBound Ω h c H δ l →
        shellCost E_min c H δ l Ω ≤ U_roughENN E_min Ω h / volume Ω := by
      intro δ hδ l hl hlδ h hsb
      unfold shellCost
      refine ENNReal.div_le_div_right (theorem_4b_dyadic_lower_bound hE_min hc.le hδ (lastShell δ l) hm ?_) _
      intro x hx k hk
      have he := shell_ae Ω x δ k
      rw [measure_congr he, Measure.restrict_congr_set he]
      exact hsb x hx k ((shell_radius_iff hl hlδ k).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    refine ⟨tendsto_volume_densityCore hm, exists_pos_volume_densityCore hm hp, fun δ hδ hcore => ?_⟩
    refine ⟨fun l hl hlδ h hsb => (hshell_rough δ hδ l hl hlδ h hsb).trans (ENNReal.div_le_div_right (hrough_le h) _), ?_⟩
    intro h hsh
    apply tendsto_nhds_top_mono (cost_diverges hf hE_min hc hH hδ hcore)
    filter_upwards [hsh, Ioo_mem_nhdsGT (half_pos hδ)] with l hs hl
    exact (hshell_rough δ hδ l hl.1 (by linarith [hl.2]) (h l) hs).trans (ENNReal.div_le_div_right (hrough_le (h l)) _)
  · -- (3) Random rough-surface expectation lower bound
    intro W _ P _ c H δ l hc hH hl hlδ h hmeas hs
    have hr := (shell_radius_iff hl hlδ (lastShell δ l)).mp le_rfl
    have hmin : l ≤ dyadicRadius δ (lastShell δ l + 1) := by
      rw [dyadicRadius, pow_succ, mul_inv_rev]; unfold dyadicRadius at hr; linarith
    have hton := theorem_4b_stationary_tonelli P hE_min hc.le hH (by linarith : 0 < δ)
      (lastShell δ l) hm hmeas (fun x y hxy => hs x y (hmin.trans hxy))
    exact (ENNReal.div_le_div_right hton (volume Ω)).trans
      (ENNReal.div_le_div_right (lintegral_mono fun ω => hrough_le (h ω)) _)

/-! ### Part 3: Theorem 6(a)(iii) — Markovian-Convex Regime ($k(\hat{\mathbf{z}}) = \frac{1}{2\pi}(f'' + f) \ge 0$) -/

/-- Real-space anisotropic Gagliardo energy with nonnegative angular kernel $k : \mathbb{R}^2 \to \mathbb{R}_{\ge 0}$:
$U_{\mathrm{aniso,Gag}}[v] = \frac{1}{4}\iint |v(x) - v(y)|^2 \frac{k(x - y)}{\|x - y\|^3}\,dx\,dy$. -/
noncomputable def U_anisoGagENN (k : R2 → ℝ) (v : R2 → ℝ) : ENNReal :=
  ENNReal.ofReal (1 / 4) *
    ∫⁻ x : R2, ∫⁻ y : R2, ENNReal.ofReal ((v x - v y) ^ 2 * k (x - y) / ‖x - y‖ ^ 3)

/-- The angular inversion behind k = (f'' + f)/(2π), in the proof of Theorem 6(a)(iii). For a π-periodic symbol the transform against |sin| returns 4 f. -/
theorem angular_inversion {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hpi : ∀ t, f (t + Real.pi) = f t) (θ : ℝ) :
    (∫ ψ in θ..(θ + 2 * Real.pi), (deriv (deriv f) ψ + f ψ) * |Real.sin (ψ - θ)|) = 4 * f θ := by
  have hd1 : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by norm_num) t).hasDerivAt
  have hf1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := f)).mp (by
      have he : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
      rw [he]; exact hf)
    exact h.2.2
  have hd2 : ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t =>
    (hf1.differentiable (by norm_num) t).hasDerivAt
  have hc2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv (by norm_num)
  let W : ℝ → ℝ := fun ψ => deriv f ψ * Real.sin (ψ - θ) - f ψ * Real.cos (ψ - θ)
  have hW : ∀ t, HasDerivAt W ((deriv (deriv f) t + f t) * Real.sin (t - θ)) t := by
    intro t
    have hs : HasDerivAt (fun x : ℝ => x - θ) 1 t := (hasDerivAt_id' t).sub_const θ
    have h1 := (hd2 t).mul (hs.sin)
    have h2 := (hd1 t).mul (hs.cos)
    convert h1.sub h2 using 1
    ring
  have hc : Continuous fun ψ => (deriv (deriv f) ψ + f ψ) * Real.sin (ψ - θ) :=
    (hc2.add hf.continuous).mul (Real.continuous_sin.comp (continuous_id.sub continuous_const))
  have hca : Continuous fun ψ => (deriv (deriv f) ψ + f ψ) * |Real.sin (ψ - θ)| :=
    (hc2.add hf.continuous).mul (Real.continuous_sin.comp (continuous_id.sub continuous_const)).abs
  have hint : ∀ a b, (∫ ψ in a..b, (deriv (deriv f) ψ + f ψ) * Real.sin (ψ - θ)) = W b - W a :=
    fun a b => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hW t)
      (hc.intervalIntegrable a b)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hca.intervalIntegrable θ (θ + Real.pi)) (hca.intervalIntegrable (θ + Real.pi) (θ + 2 * Real.pi))]
  have hA : (∫ ψ in θ..(θ + Real.pi), (deriv (deriv f) ψ + f ψ) * |Real.sin (ψ - θ)|) =
      W (θ + Real.pi) - W θ := by
    rw [← hint]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))]
  have hB : (∫ ψ in (θ + Real.pi)..(θ + 2 * Real.pi),
      (deriv (deriv f) ψ + f ψ) * |Real.sin (ψ - θ)|) = -(W (θ + 2 * Real.pi) - W (θ + Real.pi)) := by
    rw [← hint, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    have hneg : Real.sin (t - θ) ≤ 0 := by
      have h := Real.sin_nonneg_of_nonneg_of_le_pi
        (show 0 ≤ t - θ - Real.pi by linarith [ht.1]) (by linarith [ht.2])
      rw [Real.sin_sub_pi] at h
      linarith
    rw [abs_of_nonpos hneg]; ring
  have h2pi : f (θ + 2 * Real.pi) = f θ := by
    rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring, hpi, hpi]
  rw [hA, hB]
  simp only [W, add_sub_cancel_left, sub_self, Real.sin_pi, Real.cos_pi, Real.sin_two_pi,
    Real.cos_two_pi, Real.sin_zero, Real.cos_zero, hpi, h2pi]
  ring

/-- Angular factor in the symbol of the half-order translation form.
The density is evaluated in the coordinate rotated by π/2. -/
noncomputable def angularFactor (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (Real.pi / 2) * ∫ ψ in θ..(θ + 2 * Real.pi), ρ ψ * |Real.sin (ψ - θ)|

/-- Plancherel for a general nonnegative even directional kernel. The
cosine transform is the angular symbol in Ros-Oton, Serra and Valdinoci,
(1.10). The radial integral of (1 - cos r) / r² contributes π/2.
This input does not involve the crystal compliance or its derivatives. -/
def AngularPlancherel (FS : FourierScaling2D) : Prop :=
  ∀ (ρ : ℝ → ℝ), Continuous ρ → Function.Periodic ρ Real.pi →
    ∀ (k : R2 → ℝ), Measurable k → (∀ z, 0 ≤ k z) →
    (∀ z : R2, z ≠ 0 → k z =
      ρ (Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) - Real.pi / 2)) →
    ∀ v : R2 → ℝ, FiniteField v →
    ENNReal.ofReal ((1 / 2 : ℝ) * ∫ q : R2, (1 / (2 * Real.pi) ^ 2) *
      (‖q‖ * angularFactor ρ (Complex.arg ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I))) *
      ‖FS.F v q‖ ^ 2) = U_anisoGagENN k v


noncomputable def planeAngle (q : R2) : ℝ := Complex.arg ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)

/-- General Fourier inversion and convolution for a positive even
homogeneous compliance. Given its Abel inverse K off the origin, solve
for a dual load. The kernel formula and its sign are not inputs. -/
def AbelConvolution (FS : FourierScaling2D) : Prop :=
  ∀ (ρ : ℝ → ℝ) (γ K : R2 → ℝ), Continuous ρ → Function.Periodic ρ Real.pi →
    (∀ θ, 0 < ρ θ) → Measurable γ → (∀ q, q ≠ 0 → γ q = ρ (planeAngle q)) →
    (∀ x : R2, x ≠ 0 →
      Tendsto (fun ε : ℝ =>
        (1 / (2 * Real.pi) ^ 2 : ℂ) *
          ∫ α in (0 : ℝ)..(2 * Real.pi), ((ρ α : ℂ) *
            ∫ q in Set.Ioi (0 : ℝ),
              Complex.exp (((-(ε * ‖x‖) : ℝ) + Complex.I *
                ((‖x‖ * Real.cos (α - planeAngle x) : ℝ) : ℂ)) * (q : ℂ))))
        (𝓝[>] (0:ℝ)) (𝓝 ((K x : ℝ) : ℂ))) →
    ∀ p : R2 → ℝ, Measurable p → MemLp p (4/3) volume → (∀ x, 0 ≤ p x) →
      ∃ v, FiniteField v ∧
        (∀ u, FiniteField u → B_el_aniso γ (FS.F u) (FS.F v) = ∫ x, p x * u x) ∧
        ∀ᵐ x ∂volume, Integrable (fun y => p y * K (x-y)) volume ∧
          v x = ∫ y, p y * K (x-y)

/-- The general convolution input applied to the computed Abel limit. -/
noncomputable def green_inverse (FS : FourierScaling2D) (P : AbelConvolution FS)
    {γ : R2 → ℝ} {m : ℝ} (hm : 0 < m) (hγ : Measurable γ)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hπ : Function.Periodic ρ Real.pi)
    (he : ∀ q, q ≠ 0 → γ q = ρ (planeAngle q)) (hl : ∀ θ, m ≤ ρ θ) :
    PositiveInverse (fun u v => B_el_aniso γ (FS.F u) (FS.F v)) where
  kernel := fun x => ρ (planeAngle x + Real.pi/2) / (2*Real.pi*‖x‖)
  b := m / (2*Real.pi)
  pos := by positivity
  lower := fun z => by
    rw [div_div]
    exact div_le_div_of_nonneg_right (hl _) (by positivity)
  solve := P ρ γ _ hc hπ (fun θ => hm.trans_le (hl θ)) hγ he
    (fun x hx => aniso_green_abel_limit hc hπ (norm_pos_iff.mpr hx) (planeAngle x))

theorem green_linear (FS : FourierScaling2D) {γ : R2 → ℝ} {m : ℝ}
    (hm : 0 < m) (hγ : Measurable γ) (hb : ∀ q, m ≤ γ q)
    {u : R2 → ℝ} (hu : FiniteField u) (f g : R2 → ℝ)
    (hf : FiniteField f) (hg : FiniteField g) (t : ℝ) :
    B_el_aniso γ (FS.F u) (FS.F (fun x => f x + t*g x)) =
      B_el_aniso γ (FS.F u) (FS.F f) + t * B_el_aniso γ (FS.F u) (FS.F g) := by
  rw [B_el_aniso_symm,aniso_B_shift FS hm hγ hb hf hg hu,
    B_el_aniso_symm γ (FS.F f),B_el_aniso_symm γ (FS.F g)]

theorem green_bound (FS : FourierScaling2D) {γ : R2 → ℝ} {m M : ℝ}
    (hm : 0 < m) (hγ : Measurable γ) (hb : ∀ q, m ≤ γ q) (ht : ∀ q, γ q ≤ M)
    {u : R2 → ℝ} (hu : FiniteField u) (f : R2 → ℝ) (hf : FiniteField f) :
    (B_el_aniso γ (FS.F u) (FS.F f))^2 ≤ 4*U_el_aniso γ (FS.F u) * U_el (2/m) f := by
  have hpos : ∀ q, 0 < γ q := fun q => hm.trans_le (hb q)
  have hcs := B_el_aniso_cauchy_schwarz FS hpos hu hf
    (integrable_aniso_of_finiteField FS hm hγ hb hu)
    (integrable_aniso_of_finiteField FS hm hγ hb hf)
    (integrable_aniso_cross_of_finiteField FS hm hγ hb hu hf)
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (U_el_aniso_two_sided_bounds FS hm hγ hb ht hf).2
    (mul_nonneg (by norm_num) (U_el_aniso_nonneg hpos _)))

/-- Twice continuously differentiable even directional stiffness, its nonnegative rotated angular
density, and the general Plancherel input. The energy identity for this
particular stiffness is proved in `AnisoKernelIdentity.energy_eq`. -/
structure AnisoKernelIdentity (FS : FourierScaling2D) (γ k : R2 → ℝ) where
  f : ℝ → ℝ
  hf_eq : ∀ θ : ℝ, f θ = 1 / γ (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
  hf_smooth : ContDiff ℝ 2 f
  hf_radial : ∀ q : R2, q ≠ 0 →
    f (Complex.arg ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)) = 1 / γ q
  hk_formula : ∀ z : R2, z ≠ 0 →
    let θ := Complex.arg ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I)
    k z = (1 / (2 * Real.pi)) * (deriv (deriv f) (θ - Real.pi / 2) + f (θ - Real.pi / 2))
  hk_nonneg : ∀ z : R2, 0 ≤ k z
  hk_meas : Measurable k

  hf_pi : Function.Periodic f Real.pi
  fourier : AngularPlancherel FS

theorem AnisoKernelIdentity.energy_eq {FS : FourierScaling2D} {γ k : R2 → ℝ}
    (I : AnisoKernelIdentity FS γ k) (v : R2 → ℝ) (hv : FiniteField v)
    (_hi : Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume) :
    ENNReal.ofReal (U_el_aniso γ (FS.F v)) = U_anisoGagENN k v := by
  let ρ := fun ψ => (1 / (2 * Real.pi)) * (deriv (deriv I.f) ψ + I.f ψ)
  have hf1 : ContDiff ℝ 1 (deriv I.f) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := I.f)).mp (by
      rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]; exact I.hf_smooth)).2.2
  have hc : Continuous ρ :=
    continuous_const.mul ((hf1.continuous_deriv (by norm_num)).add I.hf_smooth.continuous)
  have shift : ∀ g : ℝ → ℝ, Function.Periodic g Real.pi → Function.Periodic (deriv g) Real.pi := by
    intro g hp x
    have hd := deriv_comp_add_const g Real.pi x
    rw [funext hp] at hd
    exact hd.symm
  have hρ : Function.Periodic ρ Real.pi := by
    intro ψ
    unfold ρ
    rw [shift _ (shift _ I.hf_pi) ψ, I.hf_pi ψ]
  have hs : ∀ θ, angularFactor ρ θ = I.f θ := by
    intro θ
    unfold angularFactor ρ
    simp_rw [mul_assoc (1 / (2 * Real.pi))]
    rw [intervalIntegral.integral_const_mul,
      angular_inversion I.hf_smooth I.hf_pi θ]
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [← I.fourier ρ hc hρ k I.hk_meas I.hk_nonneg I.hk_formula v hv]
  unfold U_el_aniso
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ q : R2 ∂volume, q ≠ 0 from ae_iff.mpr (by simp)] with q hq
  rw [hs, I.hf_radial q hq]
  ring

/-- Nonnegative angular density of an analytic, positive crystal
symbol is strictly positive off a null set, even if it has zeros. -/
theorem aniso_kernel_pos_ae {FS : FourierScaling2D} {γ k : R2 → ℝ}
    (hγ : ∀ q, 0 < γ q) (I : AnisoKernelIdentity FS γ k)
    (han : AnalyticOnNhd ℝ I.f Set.univ) :
    ∀ᵐ z : R2 ∂volume, 0 < k z := by
  have hp : Function.Periodic I.f (2 * Real.pi) := fun θ => by
    rw [I.hf_eq, I.hf_eq θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpos : ∀ θ, 0 < I.f θ := fun θ => by
    rw [I.hf_eq]
    exact one_div_pos.mpr (hγ _)
  have hnz : ∀ᵐ z : R2 ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hnz, angular_analytic_ae han hp hpos] with z hz h
  refine lt_of_le_of_ne (I.hk_nonneg z) (Ne.symm ?_)
  rw [I.hk_formula z hz]
  exact mul_ne_zero (by positivity) h

/-- Smooth crystals use the general Abel convolution and smooth density
inputs. The analytic case has a second direct proof via isolated zeros. -/
def StrictKernelRoute {FS : FourierScaling2D} {γ k : R2 → ℝ}
    (I : AnisoKernelIdentity FS γ k) : Prop :=
  AnalyticOnNhd ℝ I.f Set.univ ∨ (AbelConvolution FS ∧ WeakTest.SmoothDensity)

noncomputable def AnisoKernelIdentity.inverse {FS : FourierScaling2D} {γ k : R2 → ℝ}
    (I : AnisoKernelIdentity FS γ k) {m : ℝ} (hm : 0 < m)
    (hγ : Measurable γ) (hb : ∀ q, m ≤ γ q) (P : AbelConvolution FS) :
    PositiveInverse (fun u v => B_el_aniso γ (FS.F u) (FS.F v)) := by
  have hpos (θ : ℝ) : 0 < I.f θ := by
    rw [I.hf_eq]
    exact one_div_pos.mpr (hm.trans_le (hb _))
  refine green_inverse FS P hm hγ (fun θ => 1 / I.f θ)
    (continuous_const.div I.hf_smooth.continuous (fun θ => (hpos θ).ne'))
    (fun θ => congrArg (fun x : ℝ => 1/x) (I.hf_pi θ)) ?_ ?_
  · intro q hq
    change γ q = 1 / I.f (planeAngle q)
    unfold planeAngle
    rw [I.hf_radial q hq,one_div,one_div,inv_inv]
  · intro θ
    rw [I.hf_eq,one_div,one_div,inv_inv]
    exact hb _

/-- **Theorem 6(a)(iii) — Beurling–Deny Markov Contraction ($k \ge 0$):** -/
theorem aniso_gagliardo_markov_contraction {k : R2 → ℝ} (hk_nn : ∀ z, 0 ≤ k z) (v : R2 → ℝ) :
    U_anisoGagENN k (fun x => min (max (v x) 0) 1) ≤ U_anisoGagENN k v := by
  unfold U_anisoGagENN
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (hk_nn (x - y))
  have hlip : |min (max (v x) 0) 1 - min (max (v y) 0) 1| ≤ |v x - v y| := by
    have h1 : |min (max (v x) 0) 1 - min (max (v y) 0) 1| ≤ |max (v x) 0 - max (v y) 0| := by
      rcases le_total (max (v x) 0) 1 with ha | ha <;> rcases le_total (max (v y) 0) 1 with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · simp [min_eq_right ha, min_eq_right hb]
    have h2 : |max (v x) 0 - max (v y) 0| ≤ |v x - v y| := by
      rcases le_total (v x) 0 with ha | ha <;> rcases le_total (v y) 0 with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_left hb]
    exact h1.trans h2
  nlinarith [sq_abs (min (max (v x) 0) 1 - min (max (v y) 0) 1), sq_abs (v x - v y),
    abs_nonneg (min (max (v x) 0) 1 - min (max (v y) 0) 1)]

/-- **Equivalence of equality (`v = 1`) and obstacle (`v ≥ 1`) anisotropic stiffness in the
Markovian-convex regime ($k \ge 0$):** proved directly by unit truncation `min (max v 0) 1`! -/
theorem K_anisoENN_eq_obs_of_markovian (FS : FourierScaling2D) {γ k : R2 → ℝ} {γ_min : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    (hK_id : AnisoKernelIdentity FS γ k) (Ω : Set R2) :
    K_anisoENN FS γ Ω = K_anisoENN_obs FS γ Ω := by
  apply le_antisymm _ (K_anisoENN_obs_le FS γ Ω)
  unfold K_anisoENN K_anisoENN_obs
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun hge => le_iInf fun hint => ?_
  let w : R2 → ℝ := fun x => min (max (v x) 0) 1
  have hw_m : Measurable w := (hv.1.max measurable_const).min measurable_const
  have hw_abs : ∀ x : R2, ‖w x‖ ≤ ‖v x‖ := fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hnn : 0 ≤ w x := le_min (le_max_right _ _) zero_le_one
    rw [abs_of_nonneg hnn]
    rcases le_total (v x) 0 with h | h
    · have : w x = 0 := by dsimp only [w]; rw [max_eq_right h, min_eq_left zero_le_one]
      rw [this]; exact abs_nonneg _
    · exact (min_le_left _ _).trans (by rw [max_eq_left h]; exact le_abs_self _)
  have hw_lp : MemLp w 4 volume := hv.2.1.mono hw_m.aestronglyMeasurable (Eventually.of_forall hw_abs)
  have hw_gag : gagliardoEnergyENN univ w < ⊤ := by
    have hle : gagliardoEnergyENN univ w ≤ gagliardoEnergyENN univ v := by
      unfold gagliardoEnergyENN
      refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : |w x - w y| ≤ |v x - v y| := by
        have ha : |min (max (v x) 0) 1 - min (max (v y) 0) 1| ≤ |max (v x) 0 - max (v y) 0| := by
          rcases le_total (max (v x) 0) 1 with ha | ha <;> rcases le_total (max (v y) 0) 1 with hb | hb
          · rw [min_eq_left ha, min_eq_left hb]
          · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · simp [min_eq_right ha, min_eq_right hb]
        have hb : |max (v x) 0 - max (v y) 0| ≤ |v x - v y| := by
          rcases le_total (v x) 0 with hx | hx <;> rcases le_total (v y) 0 with hy | hy
          · simp [max_eq_right hx, max_eq_right hy]
          · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_left hx, max_eq_left hy]
        exact ha.trans hb
      nlinarith [sq_abs (w x - w y), sq_abs (v x - v y), abs_nonneg (w x - w y)]
    exact lt_of_le_of_lt hle hv.2.2
  have hw_ff : FiniteField w := ⟨hw_m, hw_lp, hw_gag⟩
  have hw_tr : ∀ᵐ x ∂volume.restrict Ω, w x = 1 :=
    hge.mono fun x hx => by dsimp only [w]; rw [max_eq_left (zero_le_one.trans hx), min_eq_right hx]
  have hw_int := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hw_ff
  have hU_le : ENNReal.ofReal (U_el_aniso γ (FS.F w)) ≤ ENNReal.ofReal (U_el_aniso γ (FS.F v)) := by
    rw [hK_id.energy_eq w hw_ff hw_int, hK_id.energy_eq v hv hint]
    exact aniso_gagliardo_markov_contraction hK_id.hk_nonneg v
  have hle_inf : (⨅ (u : R2 → ℝ) (_ : FiniteField u) (_ : ∀ᵐ x ∂volume.restrict Ω, u x = 1)
      (_ : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F u q‖ ^ 2) volume),
      ENNReal.ofReal (U_el_aniso γ (FS.F u))) ≤ ENNReal.ofReal (U_el_aniso γ (FS.F w)) :=
    iInf_le_of_le w (iInf_le_of_le hw_ff (iInf_le_of_le hw_tr (iInf_le _ hw_int)))
  exact hle_inf.trans hU_le

/-- Beurling–Deny lattice inequality for `U_anisoGagENN` ($k \ge 0$). -/
theorem U_anisoGagENN_beurling_deny {k : R2 → ℝ} (hk_m : Measurable k) (hk_nn : ∀ z, 0 ≤ k z)
    {v₁ v₂ : R2 → ℝ} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) :
    U_anisoGagENN k (fun x => max (v₁ x) (v₂ x)) + U_anisoGagENN k (fun x => min (v₁ x) (v₂ x)) ≤
      U_anisoGagENN k v₁ + U_anisoGagENN k v₂ := by
  unfold U_anisoGagENN
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have hker_m : ∀ f : R2 → ℝ, Measurable f →
      Measurable (fun x : R2 => ∫⁻ y : R2, ENNReal.ofReal ((f x - f y) ^ 2 * k (x - y) / ‖x - y‖ ^ 3)) :=
    fun f hf => Measurable.lintegral_prod_right' (ν := (volume : Measure R2))
      (((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2 |>.mul
        (hk_m.comp (measurable_fst.sub measurable_snd))).div
        (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal)
  rw [← lintegral_add_left (hker_m _ (hv₁.max hv₂)), ← lintegral_add_left (hker_m _ hv₁)]
  refine lintegral_mono fun x => ?_
  have hinner_m : ∀ f : R2 → ℝ, Measurable f →
      Measurable (fun y : R2 => ENNReal.ofReal ((f x - f y) ^ 2 * k (x - y) / ‖x - y‖ ^ 3)) :=
    fun f hf => ((((measurable_const.sub hf).pow_const 2).mul
      (hk_m.comp (measurable_const.sub measurable_id))).div
      (((continuous_const.sub continuous_id).norm.pow 3).measurable)).ennreal_ofReal
  rw [← lintegral_add_left (hinner_m _ (hv₁.max hv₂)), ← lintegral_add_left (hinner_m _ hv₁)]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_add (by have := hk_nn (x - y); positivity) (by have := hk_nn (x - y); positivity),
    ← ENNReal.ofReal_add (by have := hk_nn (x - y); positivity) (by have := hk_nn (x - y); positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hk_nn (x - y))
  dsimp only
  rcases le_total (v₁ x) (v₂ x) with hx | hx <;> rcases le_total (v₁ y) (v₂ y) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy, min_eq_left hx, min_eq_left hy]; linarith
  · rw [max_eq_right hx, max_eq_left hy, min_eq_left hx, min_eq_right hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left hx, max_eq_right hy, min_eq_right hx, min_eq_left hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left hx, max_eq_left hy, min_eq_right hx, min_eq_right hy]

/-- A fixed-trace minimizer for the anisotropic form, from an arbitrary
finite-energy extension and the standard fractional Sobolev space. -/
theorem aniso_min_trace (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData E hE) {Ω : Set R2} {g : R2 → ℝ}
    (h : ∃ v, FiniteField v ∧ v =ᵐ[volume.restrict Ω] g) :
    ∃ v, FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = g x) ∧
      ∀ w, FiniteField w → (∀ᵐ x ∂volume.restrict Ω, w x = g x) →
        U_el_aniso γ (FS.F v) ≤ U_el_aniso γ (FS.F w) := by
  let C : Set HdotHalf := {u : HdotHalf | ∀ᵐ x ∂volume.restrict Ω, (HdotHalf.toLp4 u : R2 → ℝ) x = g x}
  have hC_ne : C.Nonempty := by
    obtain ⟨v, hv, hge⟩ := h
    obtain ⟨u, hu⟩ := HdotHalf.exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
    exact ⟨u, by filter_upwards [ae_restrict_of_ae hu, hge] with x h1 h2; rwa [h1]⟩
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b ha hb hab
    change ∀ᵐ x ∂volume.restrict Ω, (HdotHalf.toLp4 (a • u + b • v) : R2 → ℝ) x = g x
    rw [HdotHalf.toLp4_add, HdotHalf.toLp4_smul, HdotHalf.toLp4_smul]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (a • HdotHalf.toLp4 u) (b • HdotHalf.toLp4 v)),
      ae_restrict_of_ae (Lp.coeFn_smul a (HdotHalf.toLp4 u)),
      ae_restrict_of_ae (Lp.coeFn_smul b (HdotHalf.toLp4 v)), hu, hv] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [h4, h5, ← add_mul, hab, one_mul]
  have hC_closed : IsClosed C :=
    HdotHalf.isClosed_of_ae_closed D Ω (fun x t => t = g x) (fun _ => isClosed_singleton)
  obtain ⟨u_star, ⟨huC, humin⟩, _⟩ := exists_unique_aniso_minimizer_H FS hγ_min hγ_meas hγ_ge hγ_le D hC_closed hC_conv hC_ne
  let v := HdotHalf.reprFunc u_star
  have hv_ff : FiniteField v := HdotHalf.reprFunc_finiteField u_star
  have hv_ge : ∀ᵐ x ∂volume.restrict Ω, v x = g x := by
    filter_upwards [ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq u_star), huC] with x h1 h2
    change HdotHalf.reprFunc u_star x = g x; rwa [h1]
  refine ⟨v, hv_ff, hv_ge, fun w hw hw_ge => ?_⟩
  obtain ⟨W, hW⟩ := HdotHalf.exists_HdotHalf_of_func hw.1 hw.2.1 hw.2.2
  have hWC : W ∈ C := by filter_upwards [ae_restrict_of_ae hW, hw_ge] with x h1 h2; rwa [h1]
  have hmin : U_el_aniso γ (FS.F v) ≤ U_el_aniso γ (FS.F (HdotHalf.reprFunc W)) := humin W hWC
  have hae_W : HdotHalf.reprFunc W =ᵐ[volume] w := (HdotHalf.reprFunc_ae_eq W).trans hW
  rwa [U_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField W) hw hae_W] at hmin

/-- Reaction positivity on test functions nonnegative on the patch alone. -/
theorem aniso_obstacle_reaction (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    {Ω : Set R2} {v : R2 → ℝ} (hv_ff : FiniteField v)
    (hv_ge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x)
    (hK_eq : K_anisoENN_obs FS γ Ω = ENNReal.ofReal (2 * U_el_aniso γ (FS.F v))) :
    ∀ η : R2 → ℝ, FiniteField η → (∀ᵐ x ∂volume.restrict Ω, 0 ≤ η x) →
      0 ≤ B_el_aniso γ (FS.F v) (FS.F η) := by
  intro η hη hη_nn
  have hγ_pos : ∀ q, 0 < γ q := fun q => hγ_min.trans_le (hγ_ge q)
  by_contra hneg; push Not at hneg
  have hUη := U_el_aniso_nonneg hγ_pos (FS.F η)
  set t : ℝ := -B_el_aniso γ (FS.F v) (FS.F η) / (2 * U_el_aniso γ (FS.F η) + 1)
  have ht : 0 < t := div_pos (neg_pos.mpr hneg) (by linarith)
  have hw_ff := hv_ff.shift hη t
  have hw_ge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x + t * η x := by
    filter_upwards [hv_ge, hη_nn] with x h1 h2; linarith [mul_nonneg ht.le h2]
  have hle : K_anisoENN_obs FS γ Ω ≤ ENNReal.ofReal (2 * U_el_aniso γ (FS.F (fun x => v x + t * η x))) := by
    rw [show ENNReal.ofReal (2 * U_el_aniso γ (FS.F (fun x => v x + t * η x))) =
      2 * ENNReal.ofReal (U_el_aniso γ (FS.F (fun x => v x + t * η x))) by
      rw [ENNReal.ofReal_mul (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_left (iInf_le_of_le _ (iInf_le_of_le hw_ff (iInf_le_of_le hw_ge
      (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hw_ff))))) bot_le
  rw [hK_eq] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by linarith [U_el_aniso_nonneg hγ_pos (FS.F (fun x => v x + t * η x))])).mp hle
  have hexp := U_el_aniso_add_smul FS hγ_pos hv_ff hη t
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv_ff)
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hη)
    (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hv_ff hη)
  have hEq_t : t * (2 * U_el_aniso γ (FS.F η) + 1) = -B_el_aniso γ (FS.F v) (FS.F η) :=
    div_mul_cancel₀ _ (by linarith)
  nlinarith [ht]

theorem aniso_flat_potential (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData E hE) {Ω : Set R2} (X : ExtensionInput Ω)
    (hf : volume Ω < ⊤) (hp : 0 < volume Ω) :
    ∃ v, FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      K_anisoENN FS γ Ω = ENNReal.ofReal (2 * U_el_aniso γ (FS.F v)) ∧
      0 < 2 * U_el_aniso γ (FS.F v) ∧
      ∀ w, FiniteField w → (∀ᵐ x ∂volume.restrict Ω, w x = 1) →
        U_el_aniso γ (FS.F v) ≤ U_el_aniso γ (FS.F w) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  obtain ⟨v, hv, ht, hm⟩ := aniso_min_trace FS hγ_min hγ_meas hγ_ge hγ_le D
    (X (fun _ => 1) (memLp_const _) (by simp [gagliardoEnergyENN]))
  refine ⟨v, hv, ht, ?_, ?_, hm⟩
  · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    unfold K_anisoENN
    congr 1
    apply le_antisymm
    · exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le ht
        (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv))))
    · exact le_iInf fun w => le_iInf fun hw => le_iInf fun hw' => le_iInf fun _ =>
        ENNReal.ofReal_le_ofReal (hm w hw hw')
  · have hγ_max := hγ_min.trans_le ((hγ_ge 0).trans (hγ_le 0))
    have hn : volume {x : R2 | v x ≠ 0} ≠ 0 := by
      intro hzero
      have hz : ∀ᵐ x ∂volume.restrict Ω, v x = 0 := ae_restrict_of_ae (ae_iff.mpr hzero)
      have hfalse : ∀ᵐ _x ∂volume.restrict Ω, False := by
        filter_upwards [hz, ht] with x hx hy
        exact one_ne_zero (hy.symm.trans hx)
      have := ae_iff.mp hfalse
      simp [hp.ne'] at this
    have hpos := U_elENN_pos_of_memLp_ne_zero (show 0 < 2 / γ_max by positivity) hv.1 hv.2.1 hn
    exact mul_pos (by norm_num) ((ENNReal.toReal_pos hpos.ne' (Galin.finite_elastic hv _)).trans_le
      (U_el_aniso_two_sided_bounds FS hγ_min hγ_meas hγ_ge hγ_le hv).1)

/-- **PROVED attainment of `K_anisoENN_obs` (and `K_anisoENN` in the Markovian regime!)**
directly via `exists_unique_aniso_minimizer_H` on `HdotHalf` (NO assumed attainment!). -/
theorem aniso_capacity_attained (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData E hE) {Ω : Set R2} (hfin : K_anisoENN_obs FS γ Ω ≠ ⊤) :
    ∃ v : R2 → ℝ, FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x) ∧
      K_anisoENN_obs FS γ Ω = ENNReal.ofReal (2 * U_el_aniso γ (FS.F v)) ∧
      (∀ η : R2 → ℝ, FiniteField η → (∀ᵐ x ∂volume.restrict Ω, 0 ≤ η x) →
        0 ≤ B_el_aniso γ (FS.F v) (FS.F η)) := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  let C : Set HdotHalf := {u : HdotHalf | ∀ᵐ x ∂volume.restrict Ω, 1 ≤ (HdotHalf.toLp4 u : R2 → ℝ) x}
  have hC_ne : C.Nonempty := by
    have hlt : (⨅ (v : R2 → ℝ) (_ : FiniteField v) (_ : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x)
        (_ : Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume),
        ENNReal.ofReal (U_el_aniso γ (FS.F v))) < ⊤ := by
      apply lt_top_iff_ne_top.mpr; intro htop
      exact hfin (by unfold K_anisoENN_obs; rw [htop]; exact ENNReal.mul_top (by norm_num))
    simp only [iInf_lt_iff] at hlt
    obtain ⟨v, hv, hge, _, _⟩ := hlt
    obtain ⟨u, hu⟩ := HdotHalf.exists_HdotHalf_of_func hv.1 hv.2.1 hv.2.2
    exact ⟨u, by filter_upwards [ae_restrict_of_ae hu, hge] with x h1 h2; rwa [h1]⟩
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b ha hb hab
    change ∀ᵐ x ∂volume.restrict Ω, 1 ≤ (HdotHalf.toLp4 (a • u + b • v) : R2 → ℝ) x
    rw [HdotHalf.toLp4_add, HdotHalf.toLp4_smul, HdotHalf.toLp4_smul]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (a • HdotHalf.toLp4 u) (b • HdotHalf.toLp4 v)),
      ae_restrict_of_ae (Lp.coeFn_smul a (HdotHalf.toLp4 u)),
      ae_restrict_of_ae (Lp.coeFn_smul b (HdotHalf.toLp4 v)), hu, hv] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hC_closed : IsClosed C :=
    HdotHalf.isClosed_of_ae_closed D Ω (fun _ t => 1 ≤ t) (fun _ => isClosed_Ici)
  obtain ⟨u_star, ⟨huC, humin⟩, _⟩ := exists_unique_aniso_minimizer_H FS hγ_min hγ_meas hγ_ge hγ_le D hC_closed hC_conv hC_ne
  let v := HdotHalf.reprFunc u_star
  have hv_ff : FiniteField v := HdotHalf.reprFunc_finiteField u_star
  have hv_ge : ∀ᵐ x ∂volume.restrict Ω, 1 ≤ v x := by
    filter_upwards [ae_restrict_of_ae (HdotHalf.reprFunc_ae_eq u_star), huC] with x h1 h2
    change 1 ≤ HdotHalf.reprFunc u_star x; rwa [h1]
  have hK_eq : K_anisoENN_obs FS γ Ω = ENNReal.ofReal (2 * U_el_aniso γ (FS.F v)) := by
    rw [show ENNReal.ofReal (2 * U_el_aniso γ (FS.F v)) = 2 * ENNReal.ofReal (U_el_aniso γ (FS.F v)) by
      rw [ENNReal.ofReal_mul (by norm_num)]; norm_num]
    unfold K_anisoENN_obs; congr 1
    apply le_antisymm
    · exact iInf_le_of_le v (iInf_le_of_le hv_ff (iInf_le_of_le hv_ge
        (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv_ff))))
    · refine le_iInf fun w => le_iInf fun hw => le_iInf fun hw_ge => le_iInf fun _ => ?_
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨W, hW⟩ := HdotHalf.exists_HdotHalf_of_func hw.1 hw.2.1 hw.2.2
      have hWC : W ∈ C := by filter_upwards [ae_restrict_of_ae hW, hw_ge] with x h1 h2; rwa [h1]
      have hmin : U_el_aniso γ (FS.F v) ≤ U_el_aniso γ (FS.F (HdotHalf.reprFunc W)) := humin W hWC
      have hae_W : HdotHalf.reprFunc W =ᵐ[volume] w := (HdotHalf.reprFunc_ae_eq W).trans hW
      rwa [U_el_aniso_congr_ae FS γ (HdotHalf.reprFunc_finiteField W) hw hae_W] at hmin
  exact ⟨v, hv_ff, hv_ge, hK_eq,
    aniso_obstacle_reaction FS hγ_min hγ_meas hγ_ge hv_ff hv_ge hK_eq⟩

/-- **Theorem 6(a)(iii) — PROVED N-Island Strict Anisotropic Capacity Subadditivity
(ZERO assumed attainment, ZERO assumed overlap, ZERO $k_{\min} > 0$, works for ALL $N \ge 2$!):**
Given `AnisoKernelIdentity FS γ k` with nonnegative kernel and either strictness route,
derives:
1. Attainment & variational reaction positivity for each island (`aniso_capacity_attained`);
2. Nonzero overlap of any two positive-capacity minimizers (proved via
   $B_{\mathrm{el}}^{\mathrm{aniso}}(v_1, v_2) \ge 0$ and `U_anisoGagENN`);
3. Strict positivity of `U_el_aniso (min v₁ v₂)` directly from `U_el_aniso_two_sided_bounds` (NO `k_min`!);
4. Strict N-island subadditivity $K_{\mathrm{aniso}}(\bigcup_{j=1}^N A_j) < \sum_{j=1}^N K_{\mathrm{aniso}}(A_j)$! -/
theorem aniso_strict_subadditivity_N (FS : FourierScaling2D) {γ k : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData E hE)
    (hK_id : AnisoKernelIdentity FS γ k) (hroute : StrictKernelRoute hK_id)
    {N : ℕ} (A : Fin N → Set R2) (i₀ j₀ : Fin N) (hne : i₀ ≠ j₀)
    (hpos : 0 < K_anisoENN FS γ (A i₀)) (hpos' : 0 < K_anisoENN FS γ (A j₀))
    (hfin : ∀ j : Fin N, K_anisoENN FS γ (A j) ≠ ⊤) :
    K_anisoENN FS γ (⋃ j : Fin N, A j) < ∑ j : Fin N, K_anisoENN FS γ (A j) := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hγ_max : 0 < γ_max := lt_of_lt_of_le hγ_min ((hγ_ge 0).trans (hγ_le 0))
  set E_min : ℝ := 2 / γ_max
  have hE_min : 0 < E_min := by unfold E_min; positivity
  -- Binary non-strict subadditivity for K_anisoENN (= K_anisoENN_obs):
  have hsub_le : ∀ S₁ S₂ : Set R2, K_anisoENN FS γ (S₁ ∪ S₂) ≤ K_anisoENN FS γ S₁ + K_anisoENN FS γ S₂ := by
    intro S₁ S₂
    by_cases h1 : K_anisoENN FS γ S₁ = ⊤
    · rw [h1, top_add]; exact le_top
    by_cases h2 : K_anisoENN FS γ S₂ = ⊤
    · rw [h2, add_top]; exact le_top
    rw [K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id (S₁ ∪ S₂),
      K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S₁,
      K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S₂]
    rw [K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S₁] at h1
    rw [K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S₂] at h2
    obtain ⟨v₁, hv₁, hge₁, hK₁, _⟩ := aniso_capacity_attained FS hγ_min hγ_meas hγ_ge hγ_le D h1
    obtain ⟨v₂, hv₂, hge₂, hK₂, _⟩ := aniso_capacity_attained FS hγ_min hγ_meas hγ_ge hγ_le D h2
    let u_max : R2 → ℝ := fun x => max (v₁ x) (v₂ x)
    have hum : Measurable u_max := hv₁.1.max hv₂.1
    have hu_lp : MemLp u_max 4 volume := memLp_max_four hv₁.1 hv₂.1 hv₁.2.1 hv₂.2.1
    have hu_gag : gagliardoEnergyENN univ u_max < ⊤ := by
      have hU_lt : U_elENN 1 u_max < ⊤ :=
        lt_of_le_of_lt (le_trans le_self_add (U_elENN_beurling_deny 1 v₁ v₂ hv₁.1 hv₂.1))
          (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (Galin.finite_elastic hv₁ 1),
            lt_top_iff_ne_top.mpr (Galin.finite_elastic hv₂ 1)⟩)
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [U_elENN, U_gagENN, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hU_lt
      exact lt_irrefl ⊤ hU_lt
    have hu_ff : FiniteField u_max := ⟨hum, hu_lp, hu_gag⟩
    have hu_ge : ∀ᵐ x ∂volume.restrict (S₁ ∪ S₂), 1 ≤ u_max x := by
      have h1' : ∀ᵐ x ∂volume.restrict S₁, 1 ≤ u_max x := hge₁.mono fun _ hx => hx.trans (le_max_left _ _)
      have h2' : ∀ᵐ x ∂volume.restrict S₂, 1 ≤ u_max x := hge₂.mono fun _ hx => hx.trans (le_max_right _ _)
      rw [ae_iff] at h1' h2' ⊢
      have hle := Measure.restrict_union_le (μ := (volume : Measure R2)) (s := S₁) (s' := S₂)
      have h0 : (volume.restrict S₁ + volume.restrict S₂) {x | ¬ (1 ≤ u_max x)} = 0 := by
        change volume.restrict S₁ {x | ¬ (1 ≤ u_max x)} + volume.restrict S₂ {x | ¬ (1 ≤ u_max x)} = 0
        rw [h1', h2', add_zero]
      exact le_antisymm (le_trans (Measure.le_iff'.mp hle _) h0.le) bot_le
    have hbd := U_anisoGagENN_beurling_deny hK_id.hk_meas hK_id.hk_nonneg hv₁.1 hv₂.1
    rw [← hK_id.energy_eq u_max hu_ff (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu_ff),
      ← hK_id.energy_eq v₁ hv₁ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₁),
      ← hK_id.energy_eq v₂ hv₂ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₂)] at hbd
    have hle_max : ENNReal.ofReal (U_el_aniso γ (FS.F u_max)) ≤
        ENNReal.ofReal (U_el_aniso γ (FS.F v₁)) + ENNReal.ofReal (U_el_aniso γ (FS.F v₂)) :=
      le_trans le_self_add hbd
    have hK_le : K_anisoENN_obs FS γ (S₁ ∪ S₂) ≤ 2 * ENNReal.ofReal (U_el_aniso γ (FS.F u_max)) :=
      mul_le_mul_of_nonneg_left (iInf_le_of_le u_max (iInf_le_of_le hu_ff (iInf_le_of_le hu_ge
        (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu_ff))))) bot_le
    rw [hK₁, hK₂,
      show ENNReal.ofReal (2 * U_el_aniso γ (FS.F v₁)) = 2 * ENNReal.ofReal (U_el_aniso γ (FS.F v₁)) by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num,
      show ENNReal.ofReal (2 * U_el_aniso γ (FS.F v₂)) = 2 * ENNReal.ofReal (U_el_aniso γ (FS.F v₂)) by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num, ← mul_add]
    exact hK_le.trans (mul_le_mul_of_nonneg_left hle_max bot_le)
  -- Binary STRICT subadditivity for positive finite-capacity sets S₁, S₂!
  have hstrict_pair : ∀ S₁ S₂ : Set R2,
      0 < K_anisoENN FS γ S₁ → 0 < K_anisoENN FS γ S₂ →
      K_anisoENN FS γ S₁ ≠ ⊤ → K_anisoENN FS γ S₂ ≠ ⊤ →
      K_anisoENN FS γ (S₁ ∪ S₂) < K_anisoENN FS γ S₁ + K_anisoENN FS γ S₂ := by
    intro S₁ S₂ hp₁ hp₂ hf₁ hf₂
    rw [K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id (S₁ ∪ S₂),
      K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S₁,
      K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S₂]
    rw [K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S₁] at hp₁ hf₁
    rw [K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hK_id S₂] at hp₂ hf₂
    obtain ⟨v₁, hv₁, hge₁, hK₁, hpos_B₁⟩ := aniso_capacity_attained FS hγ_min hγ_meas hγ_ge hγ_le D hf₁
    obtain ⟨v₂, hv₂, hge₂, hK₂, _⟩ := aniso_capacity_attained FS hγ_min hγ_meas hγ_ge hγ_le D hf₂
    -- Strictness uses either angular analyticity or positivity of the inverse kernel.
    have hmin_nz : volume {x : R2 | min (v₁ x) (v₂ x) ≠ 0} ≠ 0 := by
      intro hzero
      have hmin0 : ∀ᵐ x : R2 ∂volume, min (v₁ x) (v₂ x) = 0 := ae_iff.mpr hzero
      have hdisj : ∀ᵐ x : R2 ∂volume, 0 ≤ v₁ x ∧ 0 ≤ v₂ x ∧ v₁ x * v₂ x = 0 := by
        filter_upwards [hmin0] with x hx
        rcases le_total (v₁ x) (v₂ x) with h | h
        · rw [min_eq_left h] at hx; rw [hx] at h ⊢; exact ⟨le_rfl, h, zero_mul _⟩
        · rw [min_eq_right h] at hx; rw [hx] at h ⊢; exact ⟨h, le_rfl, mul_zero _⟩
      rcases hroute with han | ⟨P,hd⟩
      · have hk_pos_ae := aniso_kernel_pos_ae hγ_pos hK_id han
        have hB_nn : 0 ≤ B_el_aniso γ (FS.F v₁) (FS.F v₂) :=
          hpos_B₁ v₂ hv₂ (ae_restrict_of_ae (hdisj.mono fun _ h => h.2.1))
        -- Express U_anisoGagENN k (v₁ + v₂) vs U_anisoGagENN k v₁ + U_anisoGagENN k v₂!
        let s_fn : R2 → ℝ := fun x => v₁ x + 1 * v₂ x
        have hs_ff : FiniteField s_fn := hv₁.shift hv₂ 1
        have hU_add := U_el_aniso_add_smul FS hγ_pos hv₁ hv₂ 1
          (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₁)
          (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₂)
          (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hv₁ hv₂)
        have hU_ge_sum : U_el_aniso γ (FS.F v₁) + U_el_aniso γ (FS.F v₂) ≤ U_el_aniso γ (FS.F s_fn) := by
          change U_el_aniso γ (FS.F s_fn) = U_el_aniso γ (FS.F v₁) + 1 * B_el_aniso γ (FS.F v₁) (FS.F v₂) +
            1 ^ 2 * U_el_aniso γ (FS.F v₂) at hU_add; linarith
        have hG_ge : U_anisoGagENN k v₁ + U_anisoGagENN k v₂ ≤ U_anisoGagENN k s_fn := by
          rw [← hK_id.energy_eq v₁ hv₁ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₁),
            ← hK_id.energy_eq v₂ hv₂ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₂),
            ← hK_id.energy_eq s_fn hs_ff (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hs_ff),
            ← ENNReal.ofReal_add (U_el_aniso_nonneg hγ_pos _) (U_el_aniso_nonneg hγ_pos _)]
          exact ENNReal.ofReal_le_ofReal hU_ge_sum
        -- On the other hand, since v₁ * v₂ = 0 a.e., ((v₁ x + v₂ x) - (v₁ y + v₂ y))² + 2(v₁ x v₂ y + v₁ y v₂ x) = (v₁ x - v₁ y)² + (v₂ x - v₂ y)²!
        have hcross_eq :
            U_anisoGagENN k s_fn + ENNReal.ofReal (1 / 2) *
              ∫⁻ p : R2 × R2, ENNReal.ofReal ((v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3)
              = U_anisoGagENN k v₁ + U_anisoGagENN k v₂ := by
          unfold U_anisoGagENN
          have hker_m : ∀ f : R2 → ℝ, Measurable f →
              Measurable (fun p : R2 × R2 => ENNReal.ofReal ((f p.1 - f p.2) ^ 2 * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3)) :=
            fun f hf => ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2 |>.mul
              (hK_id.hk_meas.comp (measurable_fst.sub measurable_snd))).div
              (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal
          have hcr_m : Measurable (fun p : R2 × R2 =>
              ENNReal.ofReal ((v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3)) :=
            (((((hv₁.1.comp measurable_fst).mul (hv₂.1.comp measurable_snd)).add
              ((hv₁.1.comp measurable_snd).mul (hv₂.1.comp measurable_fst))).mul
              (hK_id.hk_meas.comp (measurable_fst.sub measurable_snd))).div
              (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal
          rw [← lintegral_prod _ (hker_m s_fn hs_ff.1).aemeasurable,
            ← lintegral_prod _ (hker_m v₁ hv₁.1).aemeasurable,
            ← lintegral_prod _ (hker_m v₂ hv₂.1).aemeasurable,
            ← mul_add, ← lintegral_add_left (hker_m v₁ hv₁.1)]
          have h2fac : ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal 2 := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
          rw [h2fac, mul_assoc, ← mul_add, ← lintegral_const_mul _ hcr_m]
          have hvol_prod : (volume : Measure (R2 × R2)) = (volume : Measure R2).prod volume := rfl
          have hadd_l := lintegral_add_left (μ := (volume : Measure R2).prod volume) (hker_m s_fn hs_ff.1)
            (fun p : R2 × R2 => ENNReal.ofReal 2 * ENNReal.ofReal ((v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3))
          rw [hvol_prod, ← hadd_l]
          congr 1; refine lintegral_congr_ae ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hdisj,
            Measure.quasiMeasurePreserving_snd.ae hdisj] with p h1 h2
          rw [← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by have := hK_id.hk_nonneg (p.1 - p.2); positivity)
              (by have := hK_id.hk_nonneg (p.1 - p.2); have := h1.1; have := h1.2.1; have := h2.1; have := h2.2.1; positivity),
            ← ENNReal.ofReal_add (by have := hK_id.hk_nonneg (p.1 - p.2); positivity)
              (by have := hK_id.hk_nonneg (p.1 - p.2); positivity)]
          congr 1; dsimp only [s_fn]
          have h10 := h1.2.2; have h20 := h2.2.2
          have halg : (v₁ p.1 + 1 * v₂ p.1 - (v₁ p.2 + 1 * v₂ p.2)) ^ 2 +
              2 * (v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) = (v₁ p.1 - v₁ p.2) ^ 2 + (v₂ p.1 - v₂ p.2) ^ 2 := by
            linear_combination 2 * h10 + 2 * h20
          have hnum : ((v₁ p.1 + 1 * v₂ p.1 - (v₁ p.2 + 1 * v₂ p.2)) ^ 2 * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3 +
              2 * ((v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3)) =
              ((v₁ p.1 + 1 * v₂ p.1 - (v₁ p.2 + 1 * v₂ p.2)) ^ 2 + 2 * (v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1)) *
                k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3 := by ring
          rw [hnum, halg]; ring
        -- Hence the cross-integral MUST be 0!
        have hfin_s : U_anisoGagENN k s_fn ≠ ⊤ := by
          rw [← hK_id.energy_eq s_fn hs_ff (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hs_ff)]
          exact ENNReal.ofReal_ne_top
        have hcr_zero : ∫⁻ p : R2 × R2,
            ENNReal.ofReal ((v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3) = 0 := by
          have hle0 : U_anisoGagENN k s_fn + ENNReal.ofReal (1 / 2) *
              ∫⁻ p : R2 × R2, ENNReal.ofReal ((v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3)
              ≤ U_anisoGagENN k s_fn + 0 := by rw [add_zero, hcross_eq]; exact hG_ge
          have hmul0 := le_antisymm ((ENNReal.add_le_add_iff_left hfin_s).mp hle0) bot_le
          exact (mul_eq_zero.mp hmul0).resolve_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        have hcr_m : Measurable (fun p : R2 × R2 =>
            ENNReal.ofReal ((v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3)) :=
          (((((hv₁.1.comp measurable_fst).mul (hv₂.1.comp measurable_snd)).add
            ((hv₁.1.comp measurable_snd).mul (hv₂.1.comp measurable_fst))).mul
            (hK_id.hk_meas.comp (measurable_fst.sub measurable_snd))).div
            (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).ennreal_ofReal
        have hcr_ae : ∀ᵐ p : R2 × R2 ∂(volume.prod volume),
            ENNReal.ofReal ((v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) / ‖p.1 - p.2‖ ^ 3) = 0 :=
          (lintegral_eq_zero_iff hcr_m).mp hcr_zero
        have hsub_qmp : Measure.QuasiMeasurePreserving (fun p : R2 × R2 => p.1 - p.2) (volume.prod volume) volume := by
          have hmp := measurePreserving_sub_prod (volume : Measure R2) (volume : Measure R2)
          -- (x, y) ↦ x - y is fst ∘ ((x, y) ↦ (x - y, y)), which preserves product Haar measure!
          exact Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving
        have hnz_vol : ∀ᵐ z : R2 ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
        have hdiff_nz : ∀ᵐ p : R2 × R2 ∂(volume.prod volume), p.1 - p.2 ≠ 0 :=
          Measure.QuasiMeasurePreserving.ae hsub_qmp hnz_vol
        have hk_prod_pos : ∀ᵐ p : R2 × R2 ∂(volume.prod volume), 0 < k (p.1 - p.2) :=
          Measure.QuasiMeasurePreserving.ae hsub_qmp hk_pos_ae
        have hprod0 : ∀ᵐ p : R2 × R2 ∂(volume.prod volume), v₁ p.1 * v₂ p.2 = 0 := by
          filter_upwards [hcr_ae, hdiff_nz, hk_prod_pos,
            Measure.quasiMeasurePreserving_fst.ae hdisj, Measure.quasiMeasurePreserving_snd.ae hdisj]
            with p h0 hne_p hk_p h1 h2
          have hle_z := ENNReal.ofReal_eq_zero.mp h0
          have hden_pos : 0 < ‖p.1 - p.2‖ ^ 3 := pow_pos (norm_pos_iff.mpr hne_p) 3
          have hnum_le : (v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1) * k (p.1 - p.2) ≤ 0 := by
            rcases div_nonpos_iff.mp hle_z with ⟨_, hden_le⟩ | ⟨hnum, _⟩
            · linarith
            · exact hnum
          have hsum_le : v₁ p.1 * v₂ p.2 + v₁ p.2 * v₂ p.1 ≤ 0 :=
            nonpos_of_mul_nonpos_left hnum_le hk_p
          nlinarith [mul_nonneg h1.1 h2.2.1, mul_nonneg h2.1 h1.2.1]
        -- Fubini: ∫⁻ x, ∫⁻ y, ofReal(v₁ x * v₂ y) = 0, so either v₁ = 0 a.e. or v₂ = 0 a.e.!
        have hprod_int : (∫⁻ x : R2, ENNReal.ofReal (v₁ x)) * (∫⁻ y : R2, ENNReal.ofReal (v₂ y)) = 0 := by
          rw [← lintegral_mul_const _ hv₁.1.ennreal_ofReal]
          have hpm : Measurable (fun p : R2 × R2 => ENNReal.ofReal (v₁ p.1 * v₂ p.2)) :=
            ((hv₁.1.comp measurable_fst).mul (hv₂.1.comp measurable_snd)).ennreal_ofReal
          have hrew : (∫⁻ x : R2, ENNReal.ofReal (v₁ x) * ∫⁻ y : R2, ENNReal.ofReal (v₂ y)) =
              ∫⁻ p : R2 × R2, ENNReal.ofReal (v₁ p.1 * v₂ p.2) ∂(volume.prod volume) := by
            rw [lintegral_prod (fun p : R2 × R2 => ENNReal.ofReal (v₁ p.1 * v₂ p.2)) hpm.aemeasurable]
            refine lintegral_congr_ae ?_
            filter_upwards [hdisj] with x hx
            rw [← lintegral_const_mul _ hv₂.1.ennreal_ofReal]
            refine lintegral_congr_ae ?_
            filter_upwards [hdisj] with y hy
            exact (ENNReal.ofReal_mul hx.1).symm
          rw [hrew, lintegral_eq_zero_iff hpm]
          filter_upwards [hprod0] with p hp; simp [hp]
        rcases mul_eq_zero.mp hprod_int with hv1_0 | hv2_0
        · have hv1_ae : ∀ᵐ x : R2 ∂volume, v₁ x = 0 := by
            filter_upwards [(lintegral_eq_zero_iff hv₁.1.ennreal_ofReal).mp hv1_0, hdisj] with x hx hd
            exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) hd.1
          have hU1_0 : U_el_aniso γ (FS.F v₁) = 0 := by
            have h0_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
            have hF0 : FS.F (0 : R2 → ℝ) = 0 := by
              rw [FS.eq_fourierTransform2D 0 (integrable_zero _ _ _)]; ext q; simp [fourierTransform2D]
            rw [U_el_aniso_congr_ae FS γ hv₁ h0_ff hv1_ae, hF0]; unfold U_el_aniso; simp
          rw [hK₁, hU1_0, mul_zero, ENNReal.ofReal_zero] at hp₁; exact lt_irrefl 0 hp₁
        · have hv2_ae : ∀ᵐ x : R2 ∂volume, v₂ x = 0 := by
            filter_upwards [(lintegral_eq_zero_iff hv₂.1.ennreal_ofReal).mp hv2_0, hdisj] with x hx hd
            exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) hd.2.1
          have hU2_0 : U_el_aniso γ (FS.F v₂) = 0 := by
            have h0_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
            have hF0 : FS.F (0 : R2 → ℝ) = 0 := by
              rw [FS.eq_fourierTransform2D 0 (integrable_zero _ _ _)]; ext q; simp [fourierTransform2D]
            rw [U_el_aniso_congr_ae FS γ hv₂ h0_ff hv2_ae, hF0]; unfold U_el_aniso; simp
          rw [hK₂, hU2_0, mul_zero, ENNReal.ofReal_zero] at hp₂; exact lt_irrefl 0 hp₂
      · have hself : 0 < B_el_aniso γ (FS.F v₁) (FS.F v₁) := by
          rw [B_el_aniso_self]
          rw [hK₁] at hp₁
          exact ENNReal.ofReal_pos.mp hp₁
        have hpos := (hK_id.inverse hγ_min hγ_meas hγ_ge P).strict hd hv₁
          (hdisj.mono fun _ h => h.1) hself
          (fun f hf hn => hpos_B₁ f hf (ae_restrict_of_ae hn))
          (green_linear FS hγ_min hγ_meas hγ_ge hv₁)
          (green_bound FS hγ_min hγ_meas hγ_ge hγ_le hv₁)
        have hv2_ae : v₂ =ᵐ[volume] (0 : R2 → ℝ) := by
          filter_upwards [hpos,hdisj] with x hx hd'
          exact (mul_eq_zero.mp hd'.2.2).resolve_left hx.ne'
        have hv0 : FiniteField (0 : R2 → ℝ) :=
          ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
        have hF0 : FS.F 0 = 0 := by
          rw [FS.eq_fourierTransform2D 0 (integrable_zero _ _ _)]
          ext q
          simp [fourierTransform2D]
        rw [hK₂,U_el_aniso_congr_ae FS γ hv₂ hv0 hv2_ae,hF0] at hp₂
        simp [U_el_aniso] at hp₂
    -- Now get strict positivity of U_anisoGagENN k (min v₁ v₂) from U_el_aniso_ge_isotropic (NO k_min!)
    let u_max : R2 → ℝ := fun x => max (v₁ x) (v₂ x)
    let u_min : R2 → ℝ := fun x => min (v₁ x) (v₂ x)
    have hum : Measurable u_max := hv₁.1.max hv₂.1
    have hu_min_m : Measurable u_min := hv₁.1.min hv₂.1
    have hu_lp : MemLp u_max 4 volume := memLp_max_four hv₁.1 hv₂.1 hv₁.2.1 hv₂.2.1
    have hu_min_lp : MemLp u_min 4 volume := memLp_min_four hv₁.1 hv₂.1 hv₁.2.1 hv₂.2.1
    have hbd_iso := U_elENN_beurling_deny 1 v₁ v₂ hv₁.1 hv₂.1
    have hfin_both : U_elENN 1 u_max + U_elENN 1 u_min < ⊤ :=
      lt_of_le_of_lt hbd_iso (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (Galin.finite_elastic hv₁ 1),
        lt_top_iff_ne_top.mpr (Galin.finite_elastic hv₂ 1)⟩)
    have hgag_of_U : ∀ f : R2 → ℝ, U_elENN 1 f < ⊤ → gagliardoEnergyENN univ f < ⊤ := fun f hf => by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [U_elENN, U_gagENN, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hf
      exact lt_irrefl ⊤ hf
    have hu_ff : FiniteField u_max := ⟨hum, hu_lp, hgag_of_U u_max (lt_of_le_of_lt le_self_add hfin_both)⟩
    have hu_min_ff : FiniteField u_min := ⟨hu_min_m, hu_min_lp, hgag_of_U u_min (lt_of_le_of_lt le_add_self hfin_both)⟩
    have hmin_pos : 0 < U_anisoGagENN k u_min := by
      rw [← hK_id.energy_eq u_min hu_min_ff (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu_min_ff)]
      have hU_iso_pos : 0 < U_elENN E_min u_min :=
        U_elENN_pos_of_memLp_ne_zero hE_min hu_min_m hu_min_lp hmin_nz
      have hU_iso_real : 0 < U_el E_min u_min :=
        ENNReal.toReal_pos hU_iso_pos.ne' (Galin.finite_elastic hu_min_ff E_min)
      have hge := (U_el_aniso_two_sided_bounds FS hγ_min hγ_meas hγ_ge hγ_le hu_min_ff).1
      exact ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hU_iso_real hge)
    have hbd := U_anisoGagENN_beurling_deny hK_id.hk_meas hK_id.hk_nonneg hv₁.1 hv₂.1
    rw [← hK_id.energy_eq u_max hu_ff (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu_ff),
      ← hK_id.energy_eq v₁ hv₁ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₁),
      ← hK_id.energy_eq v₂ hv₂ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv₂)] at hbd
    have hstrict : ENNReal.ofReal (U_el_aniso γ (FS.F u_max)) <
        ENNReal.ofReal (U_el_aniso γ (FS.F v₁)) + ENNReal.ofReal (U_el_aniso γ (FS.F v₂)) :=
      lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.ofReal_ne_top hmin_pos.ne') hbd
    have hu_ge : ∀ᵐ x ∂volume.restrict (S₁ ∪ S₂), 1 ≤ u_max x := by
      have h1' : ∀ᵐ x ∂volume.restrict S₁, 1 ≤ u_max x := hge₁.mono fun _ hx => hx.trans (le_max_left _ _)
      have h2' : ∀ᵐ x ∂volume.restrict S₂, 1 ≤ u_max x := hge₂.mono fun _ hx => hx.trans (le_max_right _ _)
      rw [ae_iff] at h1' h2' ⊢
      have hle := Measure.restrict_union_le (μ := (volume : Measure R2)) (s := S₁) (s' := S₂)
      have h0 : (volume.restrict S₁ + volume.restrict S₂) {x | ¬ (1 ≤ u_max x)} = 0 := by
        change volume.restrict S₁ {x | ¬ (1 ≤ u_max x)} + volume.restrict S₂ {x | ¬ (1 ≤ u_max x)} = 0
        rw [h1', h2', add_zero]
      exact le_antisymm (le_trans (Measure.le_iff'.mp hle _) h0.le) bot_le
    have hK_le : K_anisoENN_obs FS γ (S₁ ∪ S₂) ≤ 2 * ENNReal.ofReal (U_el_aniso γ (FS.F u_max)) :=
      mul_le_mul_of_nonneg_left (iInf_le_of_le u_max (iInf_le_of_le hu_ff (iInf_le_of_le hu_ge
        (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu_ff))))) bot_le
    rw [hK₁, hK₂,
      show ENNReal.ofReal (2 * U_el_aniso γ (FS.F v₁)) = 2 * ENNReal.ofReal (U_el_aniso γ (FS.F v₁)) by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num,
      show ENNReal.ofReal (2 * U_el_aniso γ (FS.F v₂)) = 2 * ENNReal.ofReal (U_el_aniso γ (FS.F v₂)) by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num, ← mul_add]
    exact lt_of_le_of_lt hK_le (ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hstrict)
  -- N-island induction (Step 4): peel off {i₀, j₀} strictly and bound the rest by finite subadditivity!
  have hfin_sub : ∀ s : Finset (Fin N),
      K_anisoENN FS γ (⋃ k ∈ s, A k) ≤ ∑ k ∈ s, K_anisoENN FS γ (A k) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
      have h0_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
      have hF0 : FS.F (0 : R2 → ℝ) = 0 := by
        rw [FS.eq_fourierTransform2D 0 (integrable_zero _ _ _)]; ext q; simp [fourierTransform2D]
      have h0_tr : ∀ᵐ x ∂volume.restrict (∅ : Set R2), (0 : R2 → ℝ) x = 1 := by simp
      have h0_U : U_el_aniso γ (FS.F (0 : R2 → ℝ)) = 0 := by rw [hF0]; unfold U_el_aniso; simp
      have hle : K_anisoENN FS γ ∅ ≤ 2 * ENNReal.ofReal (U_el_aniso γ (FS.F 0)) :=
        mul_le_mul_of_nonneg_left (iInf_le_of_le 0 (iInf_le_of_le h0_ff (iInf_le_of_le h0_tr
          (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge h0_ff))))) bot_le
      simpa [h0_U] using hle
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (hsub_le _ _).trans (add_le_add le_rfl ih)
  let rest : Finset (Fin N) := (Finset.univ.erase i₀).erase j₀
  have hU_eq : (⋃ k : Fin N, A k) = (A i₀ ∪ A j₀) ∪ (⋃ k ∈ rest, A k) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union, rest, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk⟩
      by_cases h1 : k = i₀
      · left; left; rwa [← h1]
      · by_cases h2 : k = j₀
        · left; right; rwa [← h2]
        · right; exact ⟨k, ⟨h2, h1⟩, hk⟩
    · rintro ((h | h) | ⟨k, _, hk⟩)
      · exact ⟨i₀, h⟩
      · exact ⟨j₀, h⟩
      · exact ⟨k, hk⟩
  have hsum_eq : (∑ k : Fin N, K_anisoENN FS γ (A k)) =
      (K_anisoENN FS γ (A i₀) + K_anisoENN FS γ (A j₀)) + ∑ k ∈ rest, K_anisoENN FS γ (A k) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun k => K_anisoENN FS γ (A k)) (Finset.mem_univ i₀)
    have hj_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase i₀) (fun k => K_anisoENN FS γ (A k)) hj_mem
    dsimp only [rest]; rw [← h1, ← h2, add_assoc]
  rw [hU_eq, hsum_eq]
  have hrest_fin : ∑ k ∈ rest, K_anisoENN FS γ (A k) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => hfin k
  exact (hsub_le _ _).trans_lt
    (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hrest_fin (hfin_sub rest))
      (hstrict_pair (A i₀) (A j₀) hpos hpos' (hfin i₀) (hfin j₀)) (hfin_sub rest))

/-- **Theorem 6(a)(iii) — Anisotropic Contact-Splitting Ceiling (ZERO assumed subadditivity!):**
Derives strict N-disk subadditivity from `aniso_strict_subadditivity_N` and proves
$F_{\mathrm{EB}}(w, K_{\mathrm{aniso}}(\Omega), \pi a_0^2) < N^{1/4} F_{\mathrm{EB}}(w, K_{\mathrm{aniso}}(D_{a_0}), \pi a_0^2)$! -/
theorem thm_6a_contact_splitting_ceiling (FS : FourierScaling2D) {γ k : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    (D : FractionalSobolevData E hE)
    (hK_id : AnisoKernelIdentity FS γ k) (hroute : StrictKernelRoute hK_id)
    {w a₀ : ℝ} {N : ℕ} (c : Fin N → R2) (hw : 0 < w) (ha₀ : 0 < a₀) (hN : 2 ≤ N)
    (hKd_pos : 0 < K_anisoENN FS γ (Metric.ball (0 : R2) a₀))
    (hKd_fin : K_anisoENN FS γ (Metric.ball (0 : R2) a₀) ≠ ⊤) :
    let a₁ := a₀ / Real.sqrt N
    let Ω := ⋃ j : Fin N, Metric.ball (c j) a₁
    K_anisoENN FS γ Ω < ∑ j : Fin N, K_anisoENN FS γ (Metric.ball (c j) a₁) ∧
    F_EB w (K_anisoENN FS γ Ω).toReal (Real.pi * a₀ ^ 2) <
      (N : ℝ) ^ ((1 : ℝ) / 4) * F_EB w (K_anisoENN FS γ (Metric.ball (0 : R2) a₀)).toReal (Real.pi * a₀ ^ 2) := by
  intro a₁ Ω
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hscale_each : ∀ j : Fin N,
      K_anisoENN FS γ (Metric.ball (c j) a₁) =
        ENNReal.ofReal (1 / Real.sqrt N) * K_anisoENN FS γ (Metric.ball (0 : R2) a₀) := by
    intro j
    have htr : Metric.ball (c j) a₁ = (fun y => y + c j) '' Metric.ball (0 : R2) a₁ := by
      ext x; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
      exact ⟨fun h => ⟨x - c j, by simpa using h, by abel⟩,
             fun ⟨y, hy, hyx⟩ => by rw [← hyx, add_sub_cancel_right]; simpa using hy⟩
    have hsc : Metric.ball (0 : R2) a₁ = (fun y => (1 / Real.sqrt N) • y) '' Metric.ball (0 : R2) a₀ := by
      ext x; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
      constructor
      · intro hx
        refine ⟨Real.sqrt N • x, ?_, by rw [smul_smul, one_div_mul_cancel hsqN_pos.ne', one_smul]⟩
        rw [norm_smul, Real.norm_of_nonneg hsqN_pos.le]; dsimp only [a₁] at hx
        rwa [lt_div_iff₀ hsqN_pos, mul_comm] at hx
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; dsimp only [a₁]
        rw [one_div_mul_eq_div]; exact div_lt_div_of_pos_right hy hsqN_pos
    rw [htr, K_anisoENN_translate, hsc, K_anisoENN_scale FS hγ_pos hγ_hom _ (by positivity)]
  have hpos_j : ∀ j : Fin N, 0 < K_anisoENN FS γ (Metric.ball (c j) a₁) := fun j => by
    rw [hscale_each j]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hKd_pos.ne'
  have hfin_j : ∀ j : Fin N, K_anisoENN FS γ (Metric.ball (c j) a₁) ≠ ⊤ := fun j => by
    rw [hscale_each j]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKd_fin
  let i₀ : Fin N := ⟨0, by omega⟩
  let j₀ : Fin N := ⟨1, by omega⟩
  have hsub : K_anisoENN FS γ Ω < ∑ j : Fin N, K_anisoENN FS γ (Metric.ball (c j) a₁) :=
    aniso_strict_subadditivity_N FS hγ_min hγ_meas hγ_ge hγ_le D hK_id hroute
      (fun j => Metric.ball (c j) a₁) i₀ j₀ (by simp [i₀, j₀]) (hpos_j i₀) (hpos_j j₀) hfin_j
  refine ⟨hsub, ?_⟩
  have hsub' := hsub
  simp_rw [hscale_each] at hsub'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub'
  have hrhs_ne_top : (N : ENNReal) * (ENNReal.ofReal (1 / Real.sqrt N) * K_anisoENN FS γ (Metric.ball (0 : R2) a₀)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKd_fin)
  have hsub_real := ENNReal.toReal_strict_mono hrhs_ne_top hsub'
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hsub_real
  unfold F_EB
  have hrhs_eq : (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (4 * w * (K_anisoENN FS γ (Metric.ball (0 : R2) a₀)).toReal * (Real.pi * a₀ ^ 2)) =
      Real.sqrt (4 * w * ((N : ℝ) * ((1 / Real.sqrt N) * (K_anisoENN FS γ (Metric.ball (0 : R2) a₀)).toReal)) * (Real.pi * a₀ ^ 2)) := by
    have h1 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, Real.sqrt_eq_rpow]; norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4)), ← Real.sqrt_mul (by positivity)]
    congr 1; rw [h1]
    field_simp [hsqN_pos.ne']
    rw [Real.sq_sqrt hN_pos.le]; ring
  rw [hrhs_eq]
  exact Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsub_real (by positivity)) (by positivity))

/-- **Theorem 6(a)(iii) — Exact Anisotropic N-Island Cross-Talk Deficit Identity**
(exact anisotropic twin of `thm_2d_cross_talk` in `Paper/CrossTalk.lean`):
for $N \ge 2$ disjoint measurable islands $A_1, \dots, A_N$ with normalized anisotropic equilibrium
potentials $v_\Omega, v_i$ and probability reaction measures $\mu_\Omega, \nu_i$ (supported on
$\Omega$ and $A_i$, satisfying weak equilibrium $B_{\mathrm{el}}^{\mathrm{aniso}}(v_\Omega, \phi) = K \int \phi\,d\mu_\Omega$
and $B_{\mathrm{el}}^{\mathrm{aniso}}(v_i, \phi) = K_i \int \phi\,d\nu_i$), proves:
$$\Big(\sum_{i=1}^N K_i\Big) - K = \sum_{i=1}^N \sum_{j \ne i} K \int_{A_j} v_i\,d\mu_\Omega > 0!$$ -/
theorem thm_6a_cross_talk_deficit (FS : FourierScaling2D) {γ k : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData E hE)
    (hK_id : AnisoKernelIdentity FS γ k) (hroute : StrictKernelRoute hK_id)
    {N : ℕ} (hN : 2 ≤ N) (A : Fin N → Set R2)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    {v : R2 → ℝ} {f : Fin N → R2 → ℝ} {μ : Measure R2} {ν : Fin N → Measure R2}
    [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ_abs : μ ≪ volume.restrict (⋃ i, A i))
    (hν_abs : ∀ i, ν i ≪ volume.restrict (A i))
    (hv_ff : FiniteField v) (hf_ff : ∀ i, FiniteField (f i))
    (hv_tr : ∀ᵐ x ∂volume.restrict (⋃ i, A i), v x = 1)
    (hf_tr : ∀ i, ∀ᵐ x ∂volume.restrict (A i), f i x = 1)
    (hK_val : K_anisoENN FS γ (⋃ i, A i) = ENNReal.ofReal (2 * U_el_aniso γ (FS.F v)))
    (hKi_val : ∀ i, K_anisoENN FS γ (A i) = ENNReal.ofReal (2 * U_el_aniso γ (FS.F (f i))))
    (hKi_pos : ∀ i, 0 < K_anisoENN FS γ (A i))
    (hweak_μ : ∀ w : R2 → ℝ, FiniteField w →
      Integrable w μ ∧ B_el_aniso γ (FS.F v) (FS.F w) = (K_anisoENN FS γ (⋃ i, A i)).toReal * ∫ x, w x ∂μ)
    (hweak_ν : ∀ i (w : R2 → ℝ), FiniteField w →
      Integrable w (ν i) ∧ B_el_aniso γ (FS.F (f i)) (FS.F w) = (K_anisoENN FS γ (A i)).toReal * ∫ x, w x ∂(ν i)) :
    let Ω := ⋃ i, A i
    let K := (K_anisoENN FS γ Ω).toReal
    let K' := fun i => (K_anisoENN FS γ (A i)).toReal
    (∑ i, K' i) - K = ∑ i, ∑ j ∈ Finset.univ.erase i, K * ∫ x in A j, f i x ∂μ ∧
    0 < (∑ i, K' i) - K := by
  intro Ω K K'
  have hs : ∀ᵐ x ∂μ, x ∈ Ω := (ae_restrict_mem (MeasurableSet.iUnion hm)).filter_mono hμ_abs.ae_le
  have heq (i : Fin N) : K' i = K * μ.real (A i) +
      ∑ j ∈ Finset.univ.erase i, K * ∫ x in A j, f i x ∂μ := by
    have hone : (∫ x, v x ∂ν i) = 1 := by
      have hi : ∀ᵐ x ∂volume.restrict (A i), v x = 1 :=
        ae_restrict_of_ae_restrict_of_subset (subset_iUnion A i) hv_tr
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (hi.filter_mono (hν_abs i).ae_le)]; simp
    have htest : B_el_aniso γ (FS.F (f i)) (FS.F v) = K' i := by
      have hx := (hweak_ν i v hv_ff).2; rw [hone, mul_one] at hx; exact hx
    have hB : K' i = K * ∫ x, f i x ∂μ := by
      rw [← htest, B_el_aniso_symm]; exact (hweak_μ (f i) (hf_ff i)).2
    have hdiag : (∫ x in A i, f i x ∂μ) = μ.real (A i) := by
      have hvol : μ ≪ volume := hμ_abs.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) ((hf_tr i).filter_mono (hvol.restrict (A i)).ae_le)]; simp
    have hint : Integrable (f i) μ := (hweak_μ (f i) (hf_ff i)).1
    have hsum := integral_iUnion_fintype hm hd (fun _ => hint.integrableOn)
    rw [Measure.restrict_eq_self_of_ae_mem hs] at hsum
    rw [hB, hsum, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
  constructor
  · have hsum : (∑ i, μ.real (A i)) = 1 := by
      rw [← measureReal_iUnion_fintype hd hm, measureReal_def,
        ← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hs, measure_univ, ENNReal.toReal_one]
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one, add_sub_cancel_left]
  · let i₀ : Fin N := ⟨0, by omega⟩
    let j₀ : Fin N := ⟨1, by omega⟩
    have hf_ne : ∀ k : Fin N, K_anisoENN FS γ (A k) ≠ ⊤ := fun k => by rw [hKi_val k]; exact ENNReal.ofReal_ne_top
    have hlt := aniso_strict_subadditivity_N FS hγ_min hγ_meas hγ_ge hγ_le D hK_id hroute
      A i₀ j₀ (by simp [i₀, j₀]) (hKi_pos i₀) (hKi_pos j₀) hf_ne
    have hr := (ENNReal.toReal_lt_toReal (by rw [hK_val]; exact ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr fun k _ => hf_ne k)).mpr hlt
    rw [ENNReal.toReal_sum fun k _ => hf_ne k] at hr
    exact sub_pos.mpr hr

/-- Anisotropic patch potential $\Pi_{\mathrm{aniso}}(t \Omega) = \mathcal{E}_{\mathrm{aniso}}(t, 1) - w |t \Omega|$. -/
noncomputable def patchPotential_aniso (FS : FourierScaling2D) (γ : R2 → ℝ) (w : ℝ)
    (Ω : Set R2) (h : R2 → ℝ) (d t : ℝ) : ℝ :=
  E_twoParam_aniso FS γ Ω h d t 1 - w * volume.real ((fun x : R2 => t • x) '' Ω)

/-- The capacitary reaction paired against any extension of the profile.
Nonnegativity is meant on traces, and hence does not depend on the
behaviour of the extension outside the patch. -/
def PositivePatchReaction (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2) (v : R2 → ℝ) : Prop :=
  ∀ η, FiniteField η → (∀ᵐ x ∂volume.restrict Ω, 0 ≤ η x) → 0 ≤ B_el_aniso γ (FS.F v) (FS.F η)

/-- Every displacement has the same reference mean. The minimizer at
displacement t is the sum of the minimizer at zero and t times the unit
potential. This also identifies the unconstrained roughness infimum. -/
theorem aniso_patch_parabola (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData E hE) {Ω : Set R2} (X : ExtensionInput Ω)
    (hf : volume Ω < ⊤) (hp : 0 < volume Ω) {h : R2 → ℝ} (hn : ∀ x, 0 ≤ h x)
    (h₂ : MemLp h 2 (volume.restrict Ω)) (hg : gagliardoEnergyENN Ω h < ⊤) :
    let K := (K_anisoENN FS γ Ω).toReal
    let U := (U_rough_anisoENN FS γ Ω h).toReal
    ∃ v u₀ : R2 → ℝ, FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      0 < K ∧ 2 * U_el_aniso γ (FS.F v) = K ∧ FiniteField u₀ ∧
      B_el_aniso γ (FS.F u₀) (FS.F v) = 0 ∧ U_el_aniso γ (FS.F u₀) = U ∧
      ∃ d₀ : ℝ, (∀ᵐ x ∂volume.restrict Ω, u₀ x = d₀ - h x) ∧
        (∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, f x = h x) →
          d₀ = B_el_aniso γ (FS.F v) (FS.F f) / K) ∧
        ((∃ k, Nonempty (AnisoKernelIdentity FS γ k)) → PositivePatchReaction FS γ Ω v) ∧
        (PositivePatchReaction FS γ Ω v → 0 ≤ d₀) ∧
        (∀ t : ℝ,
          {y : ℝ | ∃ r : R2 → ℝ, FiniteField r ∧
            Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F r q‖ ^ 2) volume ∧
            (∀ᵐ x ∂volume.restrict Ω, r x = t - h x) ∧ y = U_el_aniso γ (FS.F r)}.Nonempty ∧
          E_pullback_aniso FS γ Ω h t 1 = U + K / 2 * (t - d₀) ^ 2) := by
  intro K U
  have hγ_pos : ∀ q, 0 < γ q := fun q => hγ_min.trans_le (hγ_ge q)
  obtain ⟨v, hv, ht, he, hk, hmin⟩ := aniso_flat_potential FS hγ_min hγ_meas hγ_ge hγ_le D X hf hp
  have hK : K = 2 * U_el_aniso γ (FS.F v) := by
    unfold K; rw [he, ENNReal.toReal_ofReal hk.le]
  have hKp : 0 < K := hK.symm ▸ hk
  have hneg : gagliardoEnergyENN Ω (fun x => -h x) = gagliardoEnergyENN Ω h := by
    unfold gagliardoEnergyENN
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    rw [show (-h x - -h y)^2 = (h x - h y)^2 by ring]
  obtain ⟨u, hu, hut, hu_min⟩ := aniso_min_trace FS hγ_min hγ_meas hγ_ge hγ_le D
    (X (fun x => -h x) h₂.neg (hneg.trans_lt hg))
  let W := fun r => U_el_aniso γ (FS.F r)
  let R := fun r => B_el_aniso γ (FS.F r) (FS.F v)
  let d₀ := -(R u) / K
  let cand := fun (t : ℝ) (x : R2) => u x + t * v x
  have ht_c : ∀ t, ∀ᵐ x ∂volume.restrict Ω, cand t x = t - h x := by
    intro t; filter_upwards [hut, ht] with x hx hy; unfold cand; rw [hx, hy]; ring
  have expand : ∀ {r s}, FiniteField r → FiniteField s → ∀ t : ℝ,
      W (fun x => r x + t * s x) = W r + t * B_el_aniso γ (FS.F r) (FS.F s) + t ^ 2 * W s :=
    fun hr hs t => U_el_aniso_add_smul FS hγ_pos hr hs t
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hr)
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hs)
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hr hs)
  have hRzero : ∀ r, FiniteField r → (∀ᵐ x ∂volume.restrict Ω, r x = 0) → R r = 0 := by
    intro r hr hr0
    have hloc : IsLocalMin (fun t : ℝ => W v + t * R r + t ^ 2 * W r) 0 := by
      refine Eventually.of_forall fun t => ?_
      have hle : W v ≤ W (fun x => v x + t * r x) := hmin _ (hv.shift hr t) (by
        filter_upwards [ht, hr0] with x hx hy; simp [hx, hy])
      rw [expand hv hr, B_el_aniso_symm γ (FS.F v)] at hle
      simpa [R] using hle
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const (R r)).const_add (W v)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (W r))
    simpa using hloc.hasDerivAt_eq_zero hd
  have same : ∀ r, FiniteField r → (∀ᵐ x ∂volume.restrict Ω, r x = -h x) → R r = R u := by
    intro r hr hrt
    have h0 := hRzero _ (hr.shift hu (-1)) (by
      filter_upwards [hrt, hut] with x hx hy; rw [hx, hy]; ring)
    unfold R at *
    rw [aniso_B_shift FS hγ_min hγ_meas hγ_ge hr hu hv (-1)] at h0
    linarith
  have hstation : R u + d₀ * K = 0 := by unfold d₀; field_simp [hKp.ne']; ring
  have hlin : ∀ t, R (cand t) = R u + t * K := by
    intro t
    unfold R cand
    rw [aniso_B_shift FS hγ_min hγ_meas hγ_ge hu hv hv t, B_el_aniso_self, hK]
  have horth : R (cand d₀) = 0 := by rw [hlin]; exact hstation
  have hpyth : ∀ t, W (cand t) = W (cand d₀) + K / 2 * (t - d₀) ^ 2 := by
    intro t
    have hc : ∀ a, W (cand a) = W u + a * R u + a ^ 2 * W v := fun a => expand hu hv a
    rw [hc, hc, show W v = K / 2 by change U_el_aniso γ (FS.F v) = _; linarith]
    rw [show R u = -(d₀ * K) by linarith]; ring
  have hbest : ∀ t r, FiniteField r → (∀ᵐ x ∂volume.restrict Ω, r x = t - h x) →
      W (cand t) ≤ W r := by
    intro t r hr hrt
    let z := fun x => r x + (-t) * v x
    have hz : FiniteField z := hr.shift hv _
    have hzt : ∀ᵐ x ∂volume.restrict Ω, z x = -h x := by
      filter_upwards [hrt, ht] with x hx hy; unfold z; rw [hx, hy]; ring
    have hback : (fun x => z x + t * v x) = r := by funext x; unfold z; ring
    have hzE : W r = W z + t * R z + t ^ 2 * W v := hback ▸ expand hz hv t
    have huE : W (cand t) = W u + t * R u + t ^ 2 * W v := expand hu hv t
    rw [hzE, huE, same z hz hzt]
    exact add_le_add (add_le_add (hu_min z hz hzt) le_rfl) le_rfl
  have hrough : U_rough_anisoENN FS γ Ω h = ENNReal.ofReal (W (cand d₀)) := by
    unfold U_rough_anisoENN
    apply le_antisymm
    · exact iInf_le_of_le d₀ (iInf_le_of_le (cand d₀) (iInf_le_of_le (hu.shift hv d₀)
        (iInf_le_of_le (ht_c d₀) (iInf_le _
          (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge (hu.shift hv d₀))))))
    · refine le_iInf fun t => le_iInf fun r => le_iInf fun hr => le_iInf fun hrt => le_iInf fun _ =>
        ENNReal.ofReal_le_ofReal (le_trans ?_ (hbest t r hr hrt))
      rw [hpyth t]
      exact le_add_of_nonneg_right (by positivity)
  have hU : U = W (cand d₀) := by
    unfold U; rw [hrough, ENNReal.toReal_ofReal (U_el_aniso_nonneg hγ_pos _)]
  have hmean : ∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, f x = h x) →
      d₀ = B_el_aniso γ (FS.F v) (FS.F f) / K := by
    intro f hf' hft
    have h0 := hRzero _ (hu.shift hf' 1) (by
      filter_upwards [hut, hft] with x hx hy; rw [hx, hy]; ring)
    unfold R at h0
    rw [aniso_B_shift FS hγ_min hγ_meas hγ_ge hu hf' hv 1] at h0
    rw [B_el_aniso_symm γ (FS.F v)]
    unfold d₀ R
    congr 1
    linarith
  refine ⟨v, cand d₀, hv, ht, hKp, hK.symm, hu.shift hv d₀, horth, hU.symm, d₀,
    ht_c d₀, hmean, ?_, ?_, ?_⟩
  · rintro ⟨k, ⟨hkid⟩⟩
    rw [K_anisoENN_eq_obs_of_markovian FS hγ_min hγ_meas hγ_ge hkid Ω] at he
    exact aniso_obstacle_reaction FS hγ_min hγ_meas hγ_ge hv (ht.mono fun _ hx => hx.ge) he
  · intro hpos
    obtain ⟨f, hff, hft⟩ := X h h₂ hg
    rw [hmean f hff hft]
    exact div_nonneg (hpos f hff (hft.mono fun x hx => (hn x).trans_eq hx.symm)) hKp.le
  · intro t
    have hne := hu.shift hv t
    have hint := integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hne
    refine ⟨⟨_, cand t, hne, hint, ht_c t, rfl⟩, ?_⟩
    rw [hU, ← hpyth t]
    unfold E_pullback_aniso
    simp only [inv_one, one_smul]
    apply IsLeast.csInf_eq
    refine ⟨⟨cand t, hne, hint, ht_c t, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, _, hrt, rfl⟩
    exact hbest t r hr hrt

/-- Dilation algebra after identification of the fixed-trace minima. -/
private theorem aniso_dilation_of_parabola (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    {Ω : Set R2} (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    {α w K U d₀ : ℝ} (hα : 0 < α) (hK : 0 < K) (hU : 0 < U) (hden : 0 < α * K * d₀ + S_alpha α K U)
    {h : R2 → ℝ} (hom : ∀ t : ℝ, 0 < t → ∀ x : R2, h (t • x) = t ^ α * h x)
    (hparabola : ∀ d' : ℝ,
      {y : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
        Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
        (∀ᵐ x ∂volume.restrict Ω, v x = d' - h x) ∧ y = U_el_aniso γ (FS.F v)}.Nonempty ∧
      E_pullback_aniso FS γ Ω h d' 1 = U + K / 2 * (d' - d₀) ^ 2) :
    let A := volume.real Ω
    0 < α * K * d₀ + S_alpha α K U ∧
    ∀ d : ℝ,
      let F := K * (d₀ - d)
      let πd := fun t : ℝ => patchPotential_aniso FS γ w Ω h d t
      let Δ := -deriv πd 1
      HasDerivAt πd (-Δ) 1 ∧
      (1 + 2 * α) * U + α * F * d₀ + F ^ 2 / (2 * K) + Δ = 2 * w * A ∧
      B_alpha w α K A d₀ U - F =
        ((F - S_alpha α K U) ^ 2 + 2 * K * Δ) / (2 * (α * K * d₀ + S_alpha α K U)) ∧
      (0 ≤ Δ → F ≤ B_alpha w α K A d₀ U ∧
        (F = B_alpha w α K A d₀ U ↔ F = S_alpha α K U ∧ Δ = 0)) := by
  intro A
  have hγ_pos : ∀ q, 0 < γ q := fun q => lt_of_lt_of_le hγ_min (hγ_ge q)
  refine ⟨hden, ?_⟩
  intro d F πd Δ
  -- Express πd(t) explicitly for all t > 0 via E_twoParam_aniso_scale + α-homogeneity!
  have hπ_formula : ∀ t : ℝ, 0 < t →
      πd t = t ^ (1 + 2 * α) * (U + K / 2 * (t ^ (-α) * d - d₀) ^ 2) - w * t ^ 2 * A := by
    intro t ht
    have hzero_ff : FiniteField (0 : R2 → ℝ) := ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
    have hscale_U : ∀ (c : ℝ) (v : R2 → ℝ), FiniteField v →
        U_el_aniso γ (FS.F (fun x => c * v x)) = c ^ 2 * U_el_aniso γ (FS.F v) := fun c v hv => by
      have hlin := FS.linear_ae c 0 v 0 hv hzero_ff
      have hF_c : FS.F (fun x => c * v x) =ᵐ[volume] fun q => (c : ℂ) * FS.F v q := by
        simpa only [zero_mul, add_zero, Complex.ofReal_zero] using hlin
      unfold U_el_aniso
      conv_rhs => rw [mul_left_comm (c ^ 2) (1 / 2 : ℝ), ← integral_const_mul]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hF_c] with q hq
      rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow |c|, sq_abs]; ring
    have hff_c : ∀ (c : ℝ) (v : R2 → ℝ), FiniteField v → FiniteField (fun x => c * v x) := fun c v hv => by
      have h1 : (fun x => c * v x) = fun x => 0 + c * v x := by ext x; ring
      rw [h1]; exact hzero_ff.shift hv c
    -- Show E_pullback_aniso FS γ Ω h d (1 / t) = t^(2α) * E_pullback_aniso FS γ Ω h (t^(-α) * d) 1!
    set c : ℝ := t ^ α
    have hc_pos : 0 < c := Real.rpow_pos_of_pos ht α
    have hc_inv : c⁻¹ = t ^ (-α) := (Real.rpow_neg ht.le α).symm
    have hset_pull : {y : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
          Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
          (∀ᵐ x ∂volume.restrict Ω, v x = d - h ((1 / t)⁻¹ • x)) ∧ y = U_el_aniso γ (FS.F v)} =
        (fun z => c ^ 2 * z) '' {z : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
          Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
          (∀ᵐ x ∂volume.restrict Ω, v x = t ^ (-α) * d - h x) ∧ z = U_el_aniso γ (FS.F v)} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, one_div, inv_inv]
      constructor
      · rintro ⟨v, hv, _, htr, rfl⟩
        let w' := fun x => c⁻¹ * v x
        have hw' := hff_c c⁻¹ v hv
        have hw'_tr : ∀ᵐ x ∂volume.restrict Ω, w' x = t ^ (-α) * d - h x := by
          filter_upwards [htr] with x hx
          dsimp only [w']; rw [hx, hom t ht x, mul_sub, hc_inv]
          have : t ^ (-α) * (t ^ α * h x) = h x := by
            rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
          rw [this]
        refine ⟨U_el_aniso γ (FS.F w'), ⟨w', hw', by simpa only [one_div] using integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hw', hw'_tr, rfl⟩, ?_⟩
        rw [hscale_U c⁻¹ v hv]; field_simp [hc_pos.ne']
      · rintro ⟨_, ⟨v, hv, _, htr, rfl⟩, rfl⟩
        let w' := fun x => c * v x
        have hw' := hff_c c v hv
        have hw'_tr : ∀ᵐ x ∂volume.restrict Ω, w' x = d - h (t • x) := by
          filter_upwards [htr] with x hx
          dsimp only [w']; rw [hx, hom t ht x, mul_sub]
          have : c * (t ^ (-α) * d) = d := by
            unfold c; rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
          rw [this]
        exact ⟨w', hw', by simpa only [one_div] using integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hw', hw'_tr, (hscale_U c v hv).symm⟩
    have hne_d' := (hparabola (t ^ (-α) * d)).1
    have hne_pull : {y : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
          Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
          (∀ᵐ x ∂volume.restrict Ω, v x = d - h ((1 / t)⁻¹ • x)) ∧ y = U_el_aniso γ (FS.F v)}.Nonempty := by
      rw [hset_pull]; exact hne_d'.image _
    have hE_pull : E_pullback_aniso FS γ Ω h d (1 / t) = c ^ 2 * E_pullback_aniso FS γ Ω h (t ^ (-α) * d) 1 := by
      unfold E_pullback_aniso
      have hset1 : {z : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
            Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
            (∀ᵐ x ∂volume.restrict Ω, v x = t ^ (-α) * d - h ((1 : ℝ)⁻¹ • x)) ∧ z = U_el_aniso γ (FS.F v)} =
          {z : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
            Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
            (∀ᵐ x ∂volume.restrict Ω, v x = t ^ (-α) * d - h x) ∧ z = U_el_aniso γ (FS.F v)} := by
        simp only [inv_one, one_smul]
      rw [hset_pull, hset1]
      let S := {z : ℝ | ∃ v : R2 → ℝ, FiniteField v ∧
        Integrable (fun q => (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖FS.F v q‖ ^ 2) volume ∧
        (∀ᵐ x ∂volume.restrict Ω, v x = t ^ (-α) * d - h x) ∧ z = U_el_aniso γ (FS.F v)}
      have hbdd : BddBelow S := ⟨0, fun _ ⟨v, _, _, _, hy⟩ => hy ▸ U_el_aniso_nonneg hγ_pos _⟩
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
      have hmono : Monotone (fun z : ℝ => c ^ 2 * z) := fun _ _ hab => mul_le_mul_of_nonneg_left hab hc2.le
      have hbdd_im : BddBelow ((fun z => c ^ 2 * z) '' S) := by
        obtain ⟨b, hb⟩ := hbdd; exact ⟨c ^ 2 * b, fun _ ⟨w', hw', he⟩ => he ▸ hmono (hb hw')⟩
      change sInf ((fun z => c ^ 2 * z) '' S) = c ^ 2 * sInf S
      apply le_antisymm
      · have hinv : (c ^ 2)⁻¹ * sInf ((fun z => c ^ 2 * z) '' S) ≤ sInf S := by
          refine le_csInf hne_d' fun z hz => ?_
          have h1 := csInf_le hbdd_im ⟨z, hz, rfl⟩
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc2).le
          rwa [inv_mul_cancel_left₀ hc2.ne'] at h2
        have h3 := mul_le_mul_of_nonneg_left hinv hc2.le
        rwa [mul_inv_cancel_left₀ hc2.ne'] at h3
      · refine le_csInf (hne_d'.image _) ?_; rintro _ ⟨z, hz, rfl⟩; exact hmono (csInf_le hbdd hz)
    have hvol : volume.real ((fun x : R2 => t • x) '' Ω) = t ^ 2 * A := by
      have hvol_e : volume ((fun x : R2 => t • x) '' Ω) = ENNReal.ofReal (t ^ 2) * volume Ω := by
        have hsmul := Measure.addHaar_smul (volume : Measure R2) t Ω
        simp only [finrank_euclideanSpace_fin, abs_pow, abs_of_pos ht] at hsmul
        exact hsmul
      unfold A; rw [measureReal_def, measureReal_def, hvol_e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t)]
    dsimp only [πd]; unfold patchPotential_aniso
    rw [E_twoParam_aniso_scale FS hγ_pos hγ_hom ho h d ht zero_lt_one hne_pull,
      hE_pull, (hparabola (t ^ (-α) * d)).2, hvol]
    have hpow_eq : t * c ^ 2 = t ^ (1 + 2 * α) := by
      unfold c; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.rpow_add ht, Real.rpow_one]
      congr 1; ring
    rw [← mul_assoc, hpow_eq]; ring
  -- Differentiate πd at t = 1!
  have hder : HasDerivAt πd ((1 + 2 * α) * U + α * F * d₀ + F ^ 2 / (2 * K) - 2 * w * A) 1 := by
    have hd1 : HasDerivAt (fun t : ℝ => t ^ (1 + 2 * α)) (1 + 2 * α) 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := 1) (p := 1 + 2 * α) (Or.inl one_ne_zero)
    have hd_negα : HasDerivAt (fun t : ℝ => t ^ (-α)) (-α) 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := 1) (p := -α) (Or.inl one_ne_zero)
    have hd_sq : HasDerivAt (fun t : ℝ => (t ^ (-α) * d - d₀) ^ 2) (2 * (d - d₀) * (-α * d)) 1 := by
      have h1 := ((hd_negα.mul_const d).sub_const d₀).fun_pow 2
      convert h1 using 1; simp only [Real.one_rpow, one_mul, Nat.cast_ofNat, pow_one]; ring
    have hd_quad : HasDerivAt (fun t : ℝ => U + K / 2 * (t ^ (-α) * d - d₀) ^ 2)
        (K / 2 * (2 * (d - d₀) * (-α * d))) 1 :=
      (hd_sq.const_mul (K / 2)).const_add U
    have hd_prod := hd1.mul hd_quad
    have hd_area : HasDerivAt (fun t : ℝ => w * t ^ 2 * A) (2 * w * A) 1 := by
      have h1 := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul w).mul_const A
      convert h1 using 1; ring
    have hd_full := hd_prod.sub hd_area
    have hval_deriv : (1 + 2 * α) * (U + K / 2 * ((1 : ℝ) ^ (-α) * d - d₀) ^ 2) +
        (1 : ℝ) ^ (1 + 2 * α) * (K / 2 * (2 * (d - d₀) * (-α * d))) - 2 * w * A =
        (1 + 2 * α) * U + α * F * d₀ + F ^ 2 / (2 * K) - 2 * w * A := by
      simp only [Real.one_rpow, one_mul]; dsimp only [F]
      field_simp [hK.ne']; ring
    rw [hval_deriv] at hd_full
    refine hd_full.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht; exact hπ_formula t ht
  have hq : (1 + 2 * α) * U + α * F * d₀ + F ^ 2 / (2 * K) + Δ = 2 * w * A := by
    dsimp only [Δ]; rw [hder.deriv]; ring
  refine ⟨by dsimp only [Δ]; rw [neg_neg]; exact hder.differentiableAt.hasDerivAt,
    hq, thm3a_nonneg_square_deficit hα hK hU hden hq,
    fun hs => thm3a_bound_and_equality hα hK hU hden hs hq⟩

/-- Theorem 6(a)(iii), anisotropic Theorem 3(a). The stiffness, roughness
and reference mean are identified variationally. The Markovian kernel gives
a positive reaction, hence a nonnegative mean. The bound also applies under
the separate sign hypotheses of the paper. For the boundary interpretation
the Hadamard derivative and divergence identity are explicit inputs. -/
theorem thm_6a_subcritical_patch_bound {B : Type*} [MeasurableSpace B]
    (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min γ_max α w : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    (D : FractionalSobolevData E hE) {Ω : Set R2}
    (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hp : 0 < volume Ω)
    (X : ExtensionInput Ω) (hα : 0 < α)
    {h : R2 → ℝ} (hcont : Continuous h)
    (hdiff : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hfderiv_cont : ContinuousOn (fderiv ℝ h) {(0 : R2)}ᶜ)
    (hn : ∀ x, 0 ≤ h x) (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α * h x)
    (hU : 0 < (U_rough_anisoENN FS γ Ω h).toReal) :
    let K := (K_anisoENN FS γ Ω).toReal
    let U := (U_rough_anisoENN FS γ Ω h).toReal
    let A := volume.real Ω
    ∃ v u₀ : R2 → ℝ, FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      0 < K ∧ 2 * U_el_aniso γ (FS.F v) = K ∧ FiniteField u₀ ∧
      B_el_aniso γ (FS.F u₀) (FS.F v) = 0 ∧ U_el_aniso γ (FS.F u₀) = U ∧
      ∃ d₀ : ℝ, (∀ᵐ x ∂volume.restrict Ω, u₀ x = d₀ - h x) ∧
        (∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, f x = h x) →
          d₀ = B_el_aniso γ (FS.F v) (FS.F f) / K) ∧
        (∀ d, E_pullback_aniso FS γ Ω h d 1 = U + K / 2 * (d - d₀) ^ 2) ∧
        ((∃ k, Nonempty (AnisoKernelIdentity FS γ k)) → PositivePatchReaction FS γ Ω v) ∧
        (PositivePatchReaction FS γ Ω v → 0 ≤ d₀) ∧
        (((∃ k, Nonempty (AnisoKernelIdentity FS γ k)) ∨ PositivePatchReaction FS γ Ω v ∨
            0 < α * K * d₀ + S_alpha α K U) →
        0 < α * K * d₀ + S_alpha α K U ∧
        ∀ d : ℝ,
        let F := K * (d₀ - d)
        let πd := fun t : ℝ => patchPotential_aniso FS γ w Ω h d t
        let Δ := -deriv πd 1
        HasDerivAt πd (-Δ) 1 ∧
        (1 + 2 * α) * U + α * F * d₀ + F ^ 2 / (2 * K) + Δ = 2 * w * A ∧
        B_alpha w α K A d₀ U - F =
          ((F - S_alpha α K U) ^ 2 + 2 * K * Δ) / (2 * (α * K * d₀ + S_alpha α K U)) ∧
        (0 ≤ Δ → F ≤ B_alpha w α K A d₀ U ∧
          (F = B_alpha w α K A d₀ U ↔ F = S_alpha α K U ∧ Δ = 0)) ∧
        (∀ (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ),
          (1 / 2) * ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = A →
          Integrable (fun s : B => inner ℝ (pos s) (normal s)) μB →
          Integrable (fun s : B => G_loc s * inner ℝ (pos s) (normal s)) μB →
          HasDerivAt (fun t : ℝ => E_twoParam_aniso FS γ Ω h d t 1)
            (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) 1 →
          Δ = 2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB ∧
          ((∀ s : B, G_loc s = w) → Δ = 0 ∧ F ≤ B_alpha w α K A d₀ U) ∧
          ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB = 2 * w * A) →
            Δ = 0 ∧ F ≤ B_alpha w α K A d₀ U) ∧
          ((∀ s : B, 0 ≤ inner ℝ (pos s) (normal s)) → (∀ s : B, G_loc s ≤ w) →
            0 ≤ Δ ∧ F ≤ B_alpha w α K A d₀ U))) := by
  intro K U A
  have hf : volume Ω < ⊤ := hbdd.measure_lt_top
  obtain ⟨h₂, hg⟩ := memLp_and_gagliardo_lt_top_of_homogeneous hα ho.measurableSet hbdd
    hcont hdiff hfderiv_cont hom
  obtain ⟨v, u₀, hv, ht, hK, hvE, hu, horth, huE, d₀, hu0, hmean, hmarkov, hpos, hpar⟩ :=
    aniso_patch_parabola FS hγ_min hγ_meas hγ_ge hγ_le D X hf hp hn h₂ hg
  refine ⟨v, u₀, hv, ht, hK, hvE, hu, horth, huE, d₀, hu0, hmean, fun t => (hpar t).2,
    hmarkov, hpos, fun hsign => ?_⟩
  have hden : 0 < α * K * d₀ + S_alpha α K U := by
    have hkp : 0 < K := hK
    have hup : 0 < U := hU
    have haux : PositivePatchReaction FS γ Ω v → 0 < α * K * d₀ + S_alpha α K U := by
      intro hr
      have hm := hpos hr
      unfold S_alpha; positivity
    exact hsign.elim (fun hker => haux (hmarkov hker)) (fun hh => hh.elim haux id)
  refine ⟨hden, fun d => ?_⟩
  obtain ⟨hder, hquad, hdef, hceil⟩ :=
    (aniso_dilation_of_parabola FS hγ_min hγ_meas hγ_ge hγ_hom ho hf
      (w := w) hα hK hU hden hom hpar).2 d
  refine ⟨hder, hquad, hdef, hceil, fun μB pos normal G_loc hdiv hint_geom hint_G hHadamard => ?_⟩
  have hvol_deriv : HasDerivAt (fun t : ℝ => w * volume.real ((fun x : R2 => t • x) '' Ω)) (2 * w * A) 1 := by
    have hd : HasDerivAt (fun t : ℝ => w * (t ^ 2 * A)) (2 * w * A) 1 := by
      have hsq := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const A).const_mul w
      convert hsq using 1; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have heq : volume ((fun x : R2 => t • x) '' Ω) = ENNReal.ofReal (t ^ 2) * volume Ω := by
      have hsmul := Measure.addHaar_smul (volume : Measure R2) t Ω
      simp only [finrank_euclideanSpace_fin, abs_pow, abs_of_pos (show 0 < t from ht)] at hsmul
      exact hsmul
    unfold A
    rw [measureReal_def, measureReal_def, heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t)]
  have hpi_deriv : HasDerivAt (fun t : ℝ => patchPotential_aniso FS γ w Ω h d t)
      ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) - 2 * w * A) 1 :=
    hHadamard.sub hvol_deriv
  have hΔ_eq : -deriv (fun t : ℝ => patchPotential_aniso FS γ w Ω h d t) 1 =
      2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB := by
    rw [hpi_deriv.deriv]; ring
  obtain ⟨hreg1, hreg2, hreg3⟩ :=
    thm_3a_dilation_subcritical_regimes (w := w) μB pos normal G_loc hdiv hint_geom hint_G
  refine ⟨hΔ_eq, ?_, ?_, ?_⟩
  · intro hGw
    have h0 : -deriv (fun t : ℝ => patchPotential_aniso FS γ w Ω h d t) 1 = 0 := by
      rw [hΔ_eq]; exact hreg1 hGw
    exact ⟨h0, (hceil h0.ge).1⟩
  · intro hstat
    have h0 : -deriv (fun t : ℝ => patchPotential_aniso FS γ w Ω h d t) 1 = 0 := by
      rw [hΔ_eq]; exact hreg2 hstat
    exact ⟨h0, (hceil h0.ge).1⟩
  · intro hstar hGw
    have hnn : 0 ≤ -deriv (fun t : ℝ => patchPotential_aniso FS γ w Ω h d t) 1 := by
      rw [hΔ_eq]; exact hreg3 hstar hGw
    exact ⟨hnn, (hceil hnn).1⟩

/-- Theorem 2(a) for a profile of any sign. The load relation identifies
d + F/K is the capacitary mean of h. -/
theorem thm_6a_capacitary_mean (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min K d F : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    {Ω : Set R2} (hK : 0 < K) (hK_eq : K_anisoENN FS γ Ω = ENNReal.ofReal K)
    {v u h f : R2 → ℝ} (hv : FiniteField v) (hu : FiniteField u) (hf : FiniteField f)
    (hvt : ∀ᵐ x ∂volume.restrict Ω, v x = 1)
    (hut : ∀ᵐ x ∂volume.restrict Ω, u x = d - h x)
    (hft : ∀ᵐ x ∂volume.restrict Ω, f x = h x)
    (hvE : 2 * U_el_aniso γ (FS.F v) = K)
    (hF : F = -B_el_aniso γ (FS.F u) (FS.F v)) :
    d + F / K = B_el_aniso γ (FS.F v) (FS.F f) / K := by
  have hγ_pos : ∀ q, 0 < γ q := fun q => hγ_min.trans_le (hγ_ge q)
  have hmin : ∀ r, FiniteField r → (∀ᵐ x ∂volume.restrict Ω, r x = 1) →
      U_el_aniso γ (FS.F v) ≤ U_el_aniso γ (FS.F r) := by
    intro r hr hrt
    have hle : K_anisoENN FS γ Ω ≤ 2 * ENNReal.ofReal (U_el_aniso γ (FS.F r)) :=
      mul_le_mul_of_nonneg_left (iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le hrt
        (iInf_le _ (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hr))))) bot_le
    rw [hK_eq, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at hle
    have := (ENNReal.ofReal_le_ofReal_iff (by
      linarith [U_el_aniso_nonneg hγ_pos (FS.F r)])).mp hle
    linarith
  have hEL : ∀ r, FiniteField r → (∀ᵐ x ∂volume.restrict Ω, r x = 0) →
      B_el_aniso γ (FS.F v) (FS.F r) = 0 := by
    intro r hr hr0
    have hloc : IsLocalMin (fun t : ℝ => U_el_aniso γ (FS.F v) +
        t * B_el_aniso γ (FS.F v) (FS.F r) + t ^ 2 * U_el_aniso γ (FS.F r)) 0 := by
      refine Eventually.of_forall fun t => ?_
      have hle := hmin (fun x => v x + t * r x) (hv.shift hr t) (by
        filter_upwards [hvt, hr0] with x hx hy; simp [hx, hy])
      rw [U_el_aniso_add_smul FS hγ_pos hv hr t
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv)
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hr)
        (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hv hr)] at hle
      simpa using hle
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const (B_el_aniso γ (FS.F v) (FS.F r))).const_add
      (U_el_aniso γ (FS.F v))).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (U_el_aniso γ (FS.F r)))
    simpa using hloc.hasDerivAt_eq_zero hd
  have h1 : FiniteField (fun x => u x + 1 * f x) := hu.shift hf 1
  have h2 : FiniteField (fun x => (u x + 1 * f x) + (-d) * v x) := h1.shift hv (-d)
  have h0 := hEL _ h2 (by
    filter_upwards [hvt, hut, hft] with x a b c; rw [a, b, c]; ring)
  rw [B_el_aniso_symm, aniso_B_shift FS hγ_min hγ_meas hγ_ge h1 hv hv (-d),
    aniso_B_shift FS hγ_min hγ_meas hγ_ge hu hf hv 1, B_el_aniso_self, hvE] at h0
  rw [B_el_aniso_symm γ (FS.F v), hF]
  field_simp
  linarith

/-- The two-sided energy comparison transfers the smooth-test extension. -/
theorem aniso_bounded_test (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min γ_max : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    {Ω : Set R2} {p u : R2 → ℝ}
    (hd : WeakTest.SmoothDensity) (hp : IntegrableOn p Ω volume) (hu : FiniteField u)
    (hw : WeakTest.SmoothBalance Ω p (fun v => B_el_aniso γ (FS.F u) (FS.F v)))
    (v : R2 → ℝ) (hv : FiniteField v)
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Ω, |v x| ≤ M) :
    B_el_aniso γ (FS.F u) (FS.F v) = ∫ x in Ω, p x * v x := by
  refine WeakTest.extend (E := 2/γ_min) (C := 4 * U_el_aniso γ (FS.F u)) hd hp ?_ hw v hv hb
  intro f g hf hg
  let z := fun x => f x - g x
  have hz : FiniteField z := hf.difference hg
  have he : B_el_aniso γ (FS.F u) (FS.F z) =
      B_el_aniso γ (FS.F u) (FS.F f) - B_el_aniso γ (FS.F u) (FS.F g) := by
    have hs := aniso_B_shift FS hγ_min hγ_meas hγ_ge hf hg hu (-1)
    rw [B_el_aniso_symm, B_el_aniso_symm γ (FS.F u) (FS.F f),
      B_el_aniso_symm γ (FS.F u) (FS.F g)]
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hs
  have hpos : ∀ q, 0 < γ q := fun q => hγ_min.trans_le (hγ_ge q)
  have hbound := B_el_aniso_cauchy_schwarz FS hpos hu hz
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu)
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hz)
    (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu hz)
  rw [he] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (U_el_aniso_two_sided_bounds FS hγ_min hγ_meas hγ_ge hγ_le hz).2
    (mul_nonneg (by norm_num) (U_el_aniso_nonneg hpos _)))

/-- The strength bound holds for every weak equilibrium. The energy
condition is used only for the additional fracture bound. -/
theorem thm_6a_cohesive_strength (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min γ_max w σ : ℝ}
    {hE : 0 < E} (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max) (hw : 0 < w)
    (D : FractionalSobolevData E hE) {Ω : Set R2} (X : ExtensionInput Ω)
    (hm : MeasurableSet Ω) (hf : volume Ω < ⊤) (hp : 0 < volume Ω)
    {p u : R2 → ℝ} (hu : FiniteField u) (hip : IntegrableOn p Ω volume)
    (hσp : ∀ x ∈ Ω, -p x ≤ σ)
    (hd : WeakTest.SmoothDensity)
    (hsmooth : WeakTest.SmoothBalance Ω p (fun v => B_el_aniso γ (FS.F u) (FS.F v))) :
    let K := (K_anisoENN FS γ Ω).toReal
    let F := -(∫ x in Ω, p x)
    F ≤ σ * volume.real Ω ∧
    (∀ Φ : R2 → ℝ, IntegrableOn Φ Ω volume → (∀ᵐ x ∂volume.restrict Ω, -w ≤ Φ x) →
      U_el_aniso γ (FS.F u) + (∫ x in Ω, Φ x) ≤ 0 →
      F ≤ min (σ * volume.real Ω) (Real.sqrt (2 * w * K * volume.real Ω))) := by
  intro K F
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have hs : F ≤ σ * volume.real Ω := by
    unfold F
    rw [← integral_neg, ← smul_eq_mul, smul_eq_mul, mul_comm σ, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono_ae hip.neg (integrable_const _) ((ae_restrict_mem hm).mono hσp)
  refine ⟨hs, fun Φ hi hl htot => le_min hs ?_⟩
  obtain ⟨v, hv, ht, he, hk, _⟩ := aniso_flat_potential FS hγ_min hγ_meas hγ_ge hγ_le D X hf hp
  have hK : K = 2 * U_el_aniso γ (FS.F v) := by
    unfold K; rw [he, ENNReal.toReal_ofReal hk.le]
  have hF : F = -B_el_aniso γ (FS.F u) (FS.F v) := by
    rw [aniso_bounded_test FS hγ_min hγ_meas hγ_ge hγ_le hd hip hu hsmooth v hv
      ⟨1, ht.mono fun x hx => by simp [hx]⟩]
    unfold F
    congr 1
    exact integral_congr_ae (ht.mono fun x hx => by simp [hx])
  have hU : U_el_aniso γ (FS.F u) ≤ w * volume.real Ω := by
    have hv' := integral_mono_ae (integrable_const (-w)) hi hl
    rw [setIntegral_const, smul_eq_mul] at hv'; linarith
  have hpos : ∀ q, 0 < γ q := fun q => hγ_min.trans_le (hγ_ge q)
  have hcs := B_el_aniso_cauchy_schwarz FS hpos hu hv
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu)
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv)
    (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu hv)
  rcases le_total F 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  · rw [hK]
    apply (Real.le_sqrt h (by positivity)).mpr
    rw [hF, neg_sq]
    linarith [mul_le_mul_of_nonneg_right hU (U_el_aniso_nonneg hpos (FS.F v))]

/-- Galin–Willis input for an elliptical unit punch. The density uses
the constant pressure mode on the disk in rescaled coordinates. -/
def EllipseReactionInput (FS : FourierScaling2D) (γ : R2 → ℝ) (a b : ℝ) : Prop :=
  ∀ v, FiniteField v → (∀ᵐ x ∂volume.restrict (openEllipse a b), v x = 1) →
    K_anisoENN FS γ (openEllipse a b) = ENNReal.ofReal (2 * U_el_aniso γ (FS.F v)) →
    ∃ l > 0, ∀ η, FiniteField η →
      B_el_aniso γ (FS.F v) (FS.F η) = ∫ x in openEllipse a b, Galin.load a b l 0 0 x * η x

/-- Ellipses have nonnegative reaction independently of the kernel sign. -/
theorem thm_6a_ellipse_reaction (FS : FourierScaling2D) {γ : R2 → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (W : EllipseReactionInput FS γ a b) {v : R2 → ℝ}
    (hv : FiniteField v) (ht : ∀ᵐ x ∂volume.restrict (openEllipse a b), v x = 1)
    (he : K_anisoENN FS γ (openEllipse a b) = ENNReal.ofReal (2 * U_el_aniso γ (FS.F v))) :
    PositivePatchReaction FS γ (openEllipse a b) v := by
  obtain ⟨l, hl, hrep⟩ := W v hv ht he
  have hs : ∀ x, 0 ≤ Galin.load a b l 0 0 x := by
    intro x
    unfold Galin.load Galin.disk
    split <;> simp <;> positivity
  intro η hη hn
  rw [hrep η hη]
  exact integral_nonneg_of_ae (hn.mono fun x hx => mul_nonneg (hs x) hx)

/-! ### Part 4: Theorem 6(b) — Concrete 21-Constant Bonded 3D Slab & Non-$L^1$ Plancherel Layers -/

/-- Elastic regularity and attainment for a fixed trace. This statement
does not require a cohesive potential or any stationarity assumption. -/
theorem slab_attainment_via_trace_realization
    (T : ElasticTensor3D)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (V₀ : Submodule ℝ V) (hV₀_closed : IsClosed (V₀ : Set V)) (w₀ : V)
    (B_hh B_hv B_vv : V →L[ℝ] V →L[ℝ] ℝ)
    (hB_hh_s : ∀ u v, B_hh u v = B_hh v u)
    (hB_hv_s : ∀ u v, B_hv u v = B_hv v u)
    (hB_vv_s : ∀ u v, B_vv u v = B_vv v u)
    {H : ℝ} (hH : 0 < H)
    (Korn : UnitSlabKornInput V₀ H)
    {u : R2 → ℝ}
    (R : UnitSlabTrace Korn w₀ u)
    (Q : UnitSlabForms T Korn B_hh B_hv B_vv) :
    ∃ (w_star : ℝ → V) (dE_dH : ℝ → ℝ),
      (w_star H - w₀ ∈ V₀) ∧
      (∀ᶠ H' in 𝓝 H, HasDerivAt (fun s => U_slab_3D T s u) (dE_dH H') H') ∧
      ContinuousAt dE_dH H ∧
      dE_dH H ≤ 0 ∧
      (∃ F : BondedSlabField T H u, U_slab_3D T H u = slab3DEnergy T H F.G) := by
  obtain ⟨_, hanti_all⟩ := U_slab_3D_scale_and_antitone T
  have hu_adm : ∀ᶠ H' in 𝓝 H, Nonempty (BondedSlabField T H' u) := by
    filter_upwards [Ioi_mem_nhds hH] with H' hH'
    exact R.admissible T hH'
  obtain ⟨α, hα, hcoerc_3⟩ := slab_coercivity_of_pos_def T hH Korn Q
  -- Package the 3-term (H, 1, H⁻¹) pullback into Fin 3 for envelope_hasDerivAt_quadratic_family!
  let B : Fin 3 → V →L[ℝ] V →L[ℝ] ℝ := ![B_hh, B_hv, B_vv]
  let c : Fin 3 → ℝ → ℝ := ![fun s => s, fun _ => 1, fun s => s⁻¹]
  let c' : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun s => -(s ^ 2)⁻¹]
  have hB_symm : ∀ k u' v', B k u' v' = B k v' u' := fun k u' v' => by
    fin_cases k <;> simp [B, hB_hh_s, hB_hv_s, hB_vv_s]
  have hc_deriv : ∀ᶠ H' in 𝓝 H, ∀ k : Fin 3, HasDerivAt (c k) (c' k H') H' := by
    filter_upwards [Ioi_mem_nhds hH] with H' hH' k
    fin_cases k
    · exact hasDerivAt_id' H'
    · exact hasDerivAt_const H' (1 : ℝ)
    · exact hasDerivAt_inv (ne_of_gt hH')
  have hc'_cont : ∀ k : Fin 3, ContinuousAt (c' k) H := fun k => by
    fin_cases k
    · exact continuousAt_const
    · exact continuousAt_const
    · exact (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hH.ne') |>.neg
  have hcoerc : ∀ᶠ H' in 𝓝 H, ∀ v ∈ V₀, α * ‖v‖ ^ 2 ≤ ∑ k : Fin 3, c k H' * B k v v := by
    filter_upwards [hcoerc_3] with H' hH' v hv
    simpa [Fin.sum_univ_three, B, c] using hH' v hv
  obtain ⟨w_star, _, _, hfam, hE'_cont⟩ :=
    envelope_hasDerivAt_quadratic_family V₀ hV₀_closed w₀ B hB_symm c c' hα hc_deriv hc'_cont hcoerc
  let dE_dH : ℝ → ℝ := fun H' => ∑ k : Fin 3, c' k H' * B k (w_star H') (w_star H')
  have hpull_sum : ∀ᶠ H' in 𝓝 H,
      U_slab_3D T H' u = sInf {y : ℝ | ∃ v ∈ V₀, y = ∑ k : Fin 3, c k H' * B k (w₀ + v) (w₀ + v)} := by
    filter_upwards [Ioi_mem_nhds hH] with H' hH'
    simpa [Fin.sum_univ_three, B, c] using U_slab_3D_eq_unit_inf R Q (show 0 < H' from hH')
  have hderiv_near : ∀ᶠ H' in 𝓝 H, HasDerivAt (fun s => U_slab_3D T s u) (dE_dH H') H' := by
    filter_upwards [hfam, eventually_eventually_nhds.mpr hpull_sum] with H' hH' heq_near
    exact hH'.2.2.2.2.2.congr_of_eventuallyEq heq_near
  have hE_deriv : HasDerivAt (fun s => U_slab_3D T s u) (dE_dH H) H := hderiv_near.self_of_nhds
  -- Step 3: Derive dE_dH H ≤ 0 directly from concrete zero-extension monotonicity!
  have hdE_nonpos : dE_dH H ≤ 0 := by
    have hslope := hE_deriv.hasDerivWithinAt (s := Set.Ici H)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hslope
    have hlim := hslope.mono_left (nhdsWithin_mono H (show Set.Ioi H ⊆ Set.Ici H \ {H} from fun x hx => ⟨(show H < x from hx).le, (show H < x from hx).ne'⟩))
    have hnp : ∀ᶠ (t : ℝ) in 𝓝[>] H, slope (fun s => U_slab_3D T s u) H t ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field]
      have hle := hanti_all hH ht.le hu_adm.self_of_nhds
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith [show H < t from ht])
    exact le_of_tendsto hlim hnp
  have hw := hfam.self_of_nhds
  refine ⟨w_star, dE_dH, hw.1, hderiv_near, hE'_cont, hdE_nonpos, ?_⟩
  obtain ⟨F, he⟩ := R.lift T _ hw.1
  rw [add_sub_cancel] at he
  refine ⟨F.fromUnit hH, ?_⟩
  have hrep : SameUnitGradient ((F.fromUnit hH).toUnit hH).G (Korn.grad (w_star H)) := by
    rwa [BondedSlabField.toUnit_fromUnit]
  rw [slab3DEnergy_unit_pullback_double Q hH _ hrep, hpull_sum.self_of_nhds]
  simpa [Fin.sum_univ_three, B, c] using hw.2.2.2.1

/-- Thickness regularity for every admissible trace of a bonded slab. -/
theorem thm_6b_slab_regular (T : ElasticTensor3D) {u : R2 → ℝ} {H : ℝ}
    (hH : 0 < H) (hu : Nonempty (BondedSlabField T H u)) :
    ∃ dE : ℝ → ℝ, ∀ H : ℝ, 0 < H →
      HasDerivAt (fun s => U_slab_3D T s u) (dE H) H ∧ ContinuousAt dE H ∧ dE H ≤ 0 :=
  BondedSlab.slab_C1 T ⟨hu.some.toUnit hH⟩

/-- Theorem 6(b) with a local minimum in the slab energy. The proof
constructs the space of gradients, proves Korn's inequality and
passes to the dilation path by strong continuity. -/
theorem thm_6b_bonded_21const_slab_virial (T : ElasticTensor3D) {H d ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (he : ε < 1 / 2)
    {φ : ℝ → ℝ} {u h B : R2 → ℝ} {A : Set ℝ}
    (hadm : Nonempty (BondedSlabField T H u)) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume) (hb : Integrable B volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1 : ℝ) ε, u y + h (t⁻¹ • y) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1 : ℝ) ε,
      ‖deriv φ (u y + h (t⁻¹ • y) - d) * fderiv ℝ h (t⁻¹ • y) y‖ ≤ B y)
    (hs : BondedSlab.SlabMinimum T H d A φ u h) :
    let p := fun x => -deriv φ (u x + h x - d)
    ∃ dE : ℝ → ℝ,
      (∀ K : ℝ, 0 < K → HasDerivAt (fun s => U_slab_3D T s u) (dE K) K ∧
        ContinuousAt dE K ∧ dE K ≤ 0) ∧
      Integrable (fun x => p x * fderiv ℝ h x x) volume ∧
      U_slab_3D T H u - ∫ x, p x * fderiv ℝ h x x = 2 * U_adh φ u h d + H * dE H ∧
      U_slab_3D T H u - ∫ x, p x * fderiv ℝ h x x ≤ 2 * U_adh φ u h d :=
  BondedSlab.slab_virial T hH hε he hadm hh hm hp hi hb hwall hdom hs

/-- The finite-energy layer space consists of real homogeneous half-order
fields whose transformed displacements have finite multiplier energy. -/
def FiniteLayerField (FS : FourierScaling2D) (Φ : ℝ → ℝ) (H : ℝ) (u : R2 → ℝ) : Prop :=
  FiniteField u ∧
  AEStronglyMeasurable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume ∧
  Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H) * ‖FS.F u q‖ ^ 2) volume

/-- **PROVED characterization of $\mathcal{V}_H$ for frictionless layers (`Phi_fric`):**
$u \in \mathcal{V}_H \iff u \in \dot{H}^{1/2}(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$ (i.e., both
$\|q\||\hat{u}(q)|^2$ and $|\hat{u}(q)|^2$ are integrable)! -/
theorem finiteLayerField_fric_iff (FS : FourierScaling2D) {H : ℝ} (hH : 0 < H) (u : R2 → ℝ) :
    FiniteLayerField FS Phi_fric H u ↔
      FiniteField u ∧
      AEStronglyMeasurable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume ∧
      Integrable (fun q : R2 => ‖q‖ * ‖FS.F u q‖ ^ 2) volume ∧
      Integrable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume := by
  have hsinh_le : ∀ ξ : ℝ, 0 < ξ → Real.sinh ξ ≤ ξ * Real.cosh ξ := fun ξ hξ => by
    let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hg0 : g 0 = 0 := by simp [g]
    have hg' : ∀ t ∈ Set.Icc (0 : ℝ) ξ, HasDerivAt g (t * Real.sinh t) t := fun t _ => by
      have h1 := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)
      have h2 := h1.fun_sub (Real.hasDerivAt_sinh t)
      convert h2 using 1; ring
    have hmono : MonotoneOn g (Set.Icc 0 ξ) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ξ)
        (fun t ht => (hg' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg' t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => mul_nonneg (interior_subset ht).1 (Real.sinh_nonneg_iff.mpr (interior_subset ht).1))
    have hge := hmono (Set.left_mem_Icc.mpr hξ.le) (Set.right_mem_Icc.mpr hξ.le) hξ.le
    dsimp only [g] at hge hg0; linarith
  have hinv_le : ∀ ξ : ℝ, 0 < ξ → ξ⁻¹ ≤ Phi_fric ξ := fun ξ hξ => by
    unfold Phi_fric
    have hs : 0 < Real.sinh ξ := sinh_pos_of_pos hξ
    rw [inv_eq_one_div, div_le_div_iff₀ hξ (by positivity)]
    rw [Real.sinh_two_mul]
    have h1 := hsinh_le ξ hξ
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.le]
  have hupper : ∀ ξ : ℝ, 0 < ξ → Phi_fric ξ ≤ max (Phi_fric 1) (Real.cosh 2 + 1) * (1 + ξ⁻¹) := fun ξ hξ => by
    by_cases h1 : 1 ≤ ξ
    · have hle : Phi_fric ξ ≤ Phi_fric 1 := antitoneOn_Phi_fric zero_lt_one hξ h1
      have hpos : 0 ≤ max (Phi_fric 1) (Real.cosh 2 + 1) :=
        le_trans (le_of_lt (lt_trans zero_lt_one (Phi_fric_gt_one zero_lt_one))) (le_max_left _ _)
      have h1x : 1 ≤ 1 + ξ⁻¹ := by linarith [inv_pos.mpr hξ]
      exact hle.trans ((le_max_left _ _).trans (by nlinarith))
    · push Not at h1
      have hsinh_ge : ξ ≤ Real.sinh ξ := by
        let g : ℝ → ℝ := fun t => Real.sinh t - t
        have hmono : MonotoneOn g (Set.Icc 0 ξ) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ξ)
            (fun t _ => ((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id t)).continuousAt.continuousWithinAt)
            (fun t _ => ((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id t)).hasDerivWithinAt)
            (fun t _ => by linarith [Real.one_le_cosh t])
        have hge := hmono (Set.left_mem_Icc.mpr hξ.le) (Set.right_mem_Icc.mpr hξ.le) hξ.le
        simp only [g, Real.sinh_zero, sub_zero] at hge; linarith
      have hsinh2_le : Real.sinh (2 * ξ) ≤ 2 * Real.cosh 2 * ξ := by
        let g : ℝ → ℝ := fun t => 2 * Real.cosh 2 * t - Real.sinh (2 * t)
        have hg' : ∀ t ∈ Set.Icc (0 : ℝ) ξ, HasDerivAt g (2 * Real.cosh 2 - 2 * Real.cosh (2 * t)) t := fun t _ => by
          have ha : HasDerivAt (fun s => 2 * Real.cosh 2 * s) (2 * Real.cosh 2) t := by
            simpa using (hasDerivAt_id' t).const_mul (2 * Real.cosh 2)
          have hb : HasDerivAt (fun s => Real.sinh (2 * s)) (2 * Real.cosh (2 * t)) t := by
            have h := (by simpa using (hasDerivAt_id' t).const_mul 2 : HasDerivAt (fun s => 2 * s) 2 t).sinh
            convert h using 1; ring
          exact ha.fun_sub hb
        have hmono : MonotoneOn g (Set.Icc 0 ξ) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ξ)
            (fun t ht => (hg' t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hg' t (interior_subset ht)).hasDerivWithinAt)
            (fun t ht => by
              have hle2 : Real.cosh (2 * t) ≤ Real.cosh 2 := by
                rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [(interior_subset ht).1]), abs_of_pos two_pos]
                linarith [(interior_subset ht).2]
              linarith)
        have hge := hmono (Set.left_mem_Icc.mpr hξ.le) (Set.right_mem_Icc.mpr hξ.le) hξ.le
        simp only [g, mul_zero, Real.sinh_zero, sub_zero] at hge; linarith
      have hs_pos : 0 < Real.sinh ξ := sinh_pos_of_pos hξ
      have hle_phi : Phi_fric ξ ≤ (Real.cosh 2 + 1) * ξ⁻¹ := by
        unfold Phi_fric
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hξ]
        have hsq : ξ ^ 2 ≤ Real.sinh ξ ^ 2 := pow_le_pow_left₀ hξ.le hsinh_ge 2
        have hnum : Real.sinh (2 * ξ) + 2 * ξ ≤ 2 * (Real.cosh 2 + 1) * ξ := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (by have := Real.cosh_pos 2; positivity : 0 ≤ 2 * (Real.cosh 2 + 1))]
      have hM : Real.cosh 2 + 1 ≤ max (Phi_fric 1) (Real.cosh 2 + 1) := le_max_right _ _
      have hpos_M : 0 ≤ max (Phi_fric 1) (Real.cosh 2 + 1) :=
        le_trans (le_of_lt (lt_trans zero_lt_one (Phi_fric_gt_one zero_lt_one))) (le_max_left _ _)
      exact hle_phi.trans ((mul_le_mul_of_nonneg_right hM (inv_pos.mpr hξ).le).trans (by nlinarith))
  have hPhi_meas : Measurable Phi_fric := by
    unfold Phi_fric
    exact ((Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_id)).add
      (measurable_const.mul measurable_id)).div
      (measurable_const.mul (Real.continuous_sinh.measurable.pow_const 2))
  have hq_nz : ∀ᵐ q : R2 ∂volume, q ≠ 0 := ae_iff.mpr (by simp)
  constructor
  · rintro ⟨hf, hm, hint⟩
    have hint_plain : Integrable (fun q : R2 => ‖q‖ * Phi_fric (‖q‖ * H) * ‖FS.F u q‖ ^ 2) volume := by
      have hmul := hint.const_mul ((2 * Real.pi) ^ 2)
      convert hmul using 1; ext q; field_simp [Real.pi_ne_zero]
    refine ⟨hf, hm, ?_, ?_⟩
    · refine hint_plain.mono' (continuous_norm.aestronglyMeasurable.mul hm) ?_
      filter_upwards [hq_nz] with q hq
      have hξ : 0 < ‖q‖ * H := mul_pos (norm_pos_iff.mpr hq) hH
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := (Phi_fric_gt_one hξ).le
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖q‖ * ‖FS.F u q‖ ^ 2)]
    · refine (hint_plain.const_mul H).mono' hm ?_
      filter_upwards [hq_nz] with q hq
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hξ : 0 < ‖q‖ * H := mul_pos hq_pos hH
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := hinv_le (‖q‖ * H) hξ
      have h2 : 1 ≤ H * (‖q‖ * Phi_fric (‖q‖ * H)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hξ.le
        rw [mul_inv_cancel₀ hξ.ne'] at hmul; linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖FS.F u q‖)]
  · rintro ⟨hf, hm, hint1, hint0⟩
    refine ⟨hf, hm, ?_⟩
    set M := max (Phi_fric 1) (Real.cosh 2 + 1)
    have hdom : Integrable (fun q : R2 =>
        (1 / (2 * Real.pi) ^ 2) * M * (‖q‖ * ‖FS.F u q‖ ^ 2 + H⁻¹ * ‖FS.F u q‖ ^ 2)) volume :=
      (hint1.add (hint0.const_mul H⁻¹)).const_mul ((1 / (2 * Real.pi) ^ 2) * M)
    refine hdom.mono' ((((measurable_const.mul continuous_norm.measurable).mul
        (hPhi_meas.comp (continuous_norm.measurable.mul measurable_const))).aestronglyMeasurable).mul hm) ?_
    filter_upwards [hq_nz] with q hq
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hξ : 0 < ‖q‖ * H := mul_pos hq_pos hH
    have hphi_pos : 0 < Phi_fric (‖q‖ * H) := lt_trans zero_lt_one (Phi_fric_gt_one hξ)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := hupper (‖q‖ * H) hξ
    have h2 : ‖q‖ * Phi_fric (‖q‖ * H) ≤ M * (‖q‖ + H⁻¹) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have hsimp : ‖q‖ * (M * (1 + (‖q‖ * H)⁻¹)) = M * (‖q‖ + H⁻¹) := by field_simp [hq_pos.ne', hH.ne']
      linarith
    have hfac : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖FS.F u q‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hfac]

/-- **PROVED characterization of $\mathcal{V}_H$ for compressible bonded layers ($\kappa > 1$):**
$u \in \mathcal{V}_H \iff u \in \dot{H}^{1/2}(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$! -/
theorem finiteLayerField_bond_compressible_iff (FS : FourierScaling2D) {κ H : ℝ}
    (hκ : 1 < κ) (hH : 0 < H) (u : R2 → ℝ) :
    FiniteLayerField FS (Phi_bond κ) H u ↔
      FiniteField u ∧
      AEStronglyMeasurable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume ∧
      Integrable (fun q : R2 => ‖q‖ * ‖FS.F u q‖ ^ 2) volume ∧
      Integrable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume := by
  have hκ1 : 1 ≤ κ := hκ.le
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ
  have hsinh_ge : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
    let g : ℝ → ℝ := fun s => Real.sinh s - s
    have hmono : MonotoneOn g (Set.Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (fun s _ => ((Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id s)).continuousAt.continuousWithinAt)
        (fun s _ => ((Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id s)).hasDerivWithinAt)
        (fun s _ => by linarith [Real.one_le_cosh s])
    have hge := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp only [g, Real.sinh_zero, sub_zero] at hge; linarith
  have hsinh2_le : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → Real.sinh (2 * ξ) ≤ 2 * Real.cosh 2 * ξ := fun ξ hξ h1 => by
    let g : ℝ → ℝ := fun t => 2 * Real.cosh 2 * t - Real.sinh (2 * t)
    have hg' : ∀ t ∈ Set.Icc (0 : ℝ) ξ, HasDerivAt g (2 * Real.cosh 2 - 2 * Real.cosh (2 * t)) t := fun t _ => by
      have ha : HasDerivAt (fun s => 2 * Real.cosh 2 * s) (2 * Real.cosh 2) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * Real.cosh 2)
      have hb : HasDerivAt (fun s => Real.sinh (2 * s)) (2 * Real.cosh (2 * t)) t := by
        have h := (by simpa using (hasDerivAt_id' t).const_mul 2 : HasDerivAt (fun s => 2 * s) 2 t).sinh
        convert h using 1; ring
      exact ha.fun_sub hb
    have hmono : MonotoneOn g (Set.Icc 0 ξ) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ξ)
        (fun t ht => (hg' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg' t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => by
          have hle2 : Real.cosh (2 * t) ≤ Real.cosh 2 := by
            rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [(interior_subset ht).1]), abs_of_pos two_pos]
            linarith [(interior_subset ht).2]
          linarith)
    have hge := hmono (Set.left_mem_Icc.mpr hξ.le) (Set.right_mem_Icc.mpr hξ.le) hξ.le
    simp only [g, mul_zero, Real.sinh_zero, sub_zero] at hge; linarith
  set c₁ : ℝ := min 1 (((κ + 1) ^ 2 / 2) / (2 * κ * Real.cosh 2))
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (by have := Real.cosh_pos 2; positivity)
  have hlow : ∀ ξ : ℝ, 0 < ξ → c₁ * ξ⁻¹ ≤ Phi_bond κ ξ := fun ξ hξ => by
    by_cases h1 : 1 ≤ ξ
    · have hinv : ξ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have hc1 : c₁ ≤ 1 := min_le_left _ _
      exact (mul_le_mul hc1 hinv (inv_pos.mpr hξ).le zero_le_one).trans (by linarith [Phi_bond_gt_one hκ1 hξ])
    · push Not at h1
      unfold Phi_bond
      have hden_pos : 0 < κ * Real.sinh (2 * ξ) - 2 * ξ := bond_denom_pos hκ1 hξ
      have hden_le : κ * Real.sinh (2 * ξ) - 2 * ξ ≤ 2 * κ * Real.cosh 2 * ξ := by
        have := hsinh2_le ξ hξ h1.le; nlinarith
      have hnum_ge : (κ + 1) ^ 2 / 2 ≤ κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2 := by
        nlinarith [Real.one_le_cosh (2 * ξ), sq_nonneg ξ]
      have hdiv_ge : (((κ + 1) ^ 2 / 2) / (2 * κ * Real.cosh 2)) * ξ⁻¹ ≤
          (κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) / (κ * Real.sinh (2 * ξ) - 2 * ξ) := by
        rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by have := Real.cosh_pos 2; positivity) hden_pos]
        have h1' : (κ + 1) ^ 2 / 2 * (κ * Real.sinh (2 * ξ) - 2 * ξ) ≤ (κ + 1) ^ 2 / 2 * (2 * κ * Real.cosh 2 * ξ) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        have h2' : (κ + 1) ^ 2 / 2 * (2 * κ * Real.cosh 2 * ξ) ≤
            (κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) * (2 * κ * Real.cosh 2 * ξ) :=
          mul_le_mul_of_nonneg_right hnum_ge (by have := Real.cosh_pos 2; positivity)
        exact h1'.trans h2'
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_pos.mpr hξ).le).trans hdiv_ge
  set M : ℝ := max (Phi_bond κ 1) ((κ * Real.cosh 2 + 2 + (κ ^ 2 + 1) / 2) / (2 * (κ - 1)))
  have hM_nn : 0 ≤ M := le_trans (le_of_lt (lt_trans zero_lt_one (Phi_bond_gt_one hκ1 zero_lt_one))) (le_max_left _ _)
  have hupper : ∀ ξ : ℝ, 0 < ξ → Phi_bond κ ξ ≤ M * (1 + ξ⁻¹) := fun ξ hξ => by
    by_cases h1 : 1 ≤ ξ
    · have hle : Phi_bond κ ξ ≤ Phi_bond κ 1 := antitoneOn_Phi_bond hκ1 zero_lt_one hξ h1
      exact hle.trans ((le_max_left _ _).trans (by nlinarith [inv_pos.mpr hξ]))
    · push Not at h1
      unfold Phi_bond
      have hden_pos : 0 < κ * Real.sinh (2 * ξ) - 2 * ξ := bond_denom_pos hκ1 hξ
      have hden_ge : 2 * (κ - 1) * ξ ≤ κ * Real.sinh (2 * ξ) - 2 * ξ := by
        have := hsinh_ge (2 * ξ) (by positivity); nlinarith
      have hcosh_le : Real.cosh (2 * ξ) ≤ Real.cosh 2 := by
        rw [Real.cosh_le_cosh, abs_of_pos (by positivity), abs_of_pos two_pos]; linarith
      have hnum_le : κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2 ≤
          κ * Real.cosh 2 + 2 + (κ ^ 2 + 1) / 2 := by nlinarith
      have hdiv_le : (κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) / (κ * Real.sinh (2 * ξ) - 2 * ξ) ≤
          ((κ * Real.cosh 2 + 2 + (κ ^ 2 + 1) / 2) / (2 * (κ - 1))) * ξ⁻¹ := by
        rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ hden_pos (by nlinarith : 0 < 2 * (κ - 1) * ξ)]
        have h1' : (κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) * (2 * (κ - 1) * ξ) ≤
            (κ * Real.cosh 2 + 2 + (κ ^ 2 + 1) / 2) * (2 * (κ - 1) * ξ) :=
          mul_le_mul_of_nonneg_right hnum_le (by nlinarith)
        have h2' : (κ * Real.cosh 2 + 2 + (κ ^ 2 + 1) / 2) * (2 * (κ - 1) * ξ) ≤
            (κ * Real.cosh 2 + 2 + (κ ^ 2 + 1) / 2) * (κ * Real.sinh (2 * ξ) - 2 * ξ) :=
          mul_le_mul_of_nonneg_left hden_ge (by have := Real.cosh_pos 2; positivity)
        exact h1'.trans h2'
      exact hdiv_le.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_pos.mpr hξ).le).trans (by nlinarith))
  have hPhi_meas : Measurable (Phi_bond κ) := by
    unfold Phi_bond
    exact (((measurable_const.mul (Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_id))).add
      (measurable_const.mul (measurable_id.pow_const 2))).add measurable_const).div
      ((measurable_const.mul (Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_id))).sub
        (measurable_const.mul measurable_id))
  have hq_nz : ∀ᵐ q : R2 ∂volume, q ≠ 0 := ae_iff.mpr (by simp)
  constructor
  · rintro ⟨hf, hm, hint⟩
    have hint_plain : Integrable (fun q : R2 => ‖q‖ * Phi_bond κ (‖q‖ * H) * ‖FS.F u q‖ ^ 2) volume := by
      have hmul := hint.const_mul ((2 * Real.pi) ^ 2); convert hmul using 1; ext q; field_simp [Real.pi_ne_zero]
    refine ⟨hf, hm, ?_, ?_⟩
    · refine hint_plain.mono' (continuous_norm.aestronglyMeasurable.mul hm) ?_
      filter_upwards [hq_nz] with q hq
      have hξ : 0 < ‖q‖ * H := mul_pos (norm_pos_iff.mpr hq) hH
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (Phi_bond_gt_one hκ1 hξ).le (by positivity : 0 ≤ ‖q‖ * ‖FS.F u q‖ ^ 2)]
    · refine (hint_plain.const_mul (H / c₁)).mono' hm ?_
      filter_upwards [hq_nz] with q hq
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hξ : 0 < ‖q‖ * H := mul_pos hq_pos hH
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := hlow (‖q‖ * H) hξ
      have h2 : 1 ≤ (H / c₁) * (‖q‖ * Phi_bond κ (‖q‖ * H)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (H / c₁) * ‖q‖)
        have hl : (H / c₁) * ‖q‖ * (c₁ * (‖q‖ * H)⁻¹) = 1 := by field_simp [hc₁_pos.ne', hq_pos.ne', hH.ne']
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖FS.F u q‖)]
  · rintro ⟨hf, hm, hint1, hint0⟩
    refine ⟨hf, hm, ?_⟩
    have hdom : Integrable (fun q : R2 =>
        (1 / (2 * Real.pi) ^ 2) * M * (‖q‖ * ‖FS.F u q‖ ^ 2 + H⁻¹ * ‖FS.F u q‖ ^ 2)) volume :=
      (hint1.add (hint0.const_mul H⁻¹)).const_mul ((1 / (2 * Real.pi) ^ 2) * M)
    refine hdom.mono' ((((measurable_const.mul continuous_norm.measurable).mul
        (hPhi_meas.comp (continuous_norm.measurable.mul measurable_const))).aestronglyMeasurable).mul hm) ?_
    filter_upwards [hq_nz] with q hq
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hξ : 0 < ‖q‖ * H := mul_pos hq_pos hH
    have hphi_pos : 0 < Phi_bond κ (‖q‖ * H) := lt_trans zero_lt_one (Phi_bond_gt_one hκ1 hξ)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := hupper (‖q‖ * H) hξ
    have h2 : ‖q‖ * Phi_bond κ (‖q‖ * H) ≤ M * (‖q‖ + H⁻¹) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have hsimp : ‖q‖ * (M * (1 + (‖q‖ * H)⁻¹)) = M * (‖q‖ + H⁻¹) := by field_simp [hq_pos.ne', hH.ne']
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖FS.F u q‖ ^ 2)]

/-- **PROVED characterization of $\mathcal{V}_H$ for incompressible bonded layers ($\kappa = 1, \nu = 1/2$):**
$u \in \mathcal{V}_H \iff$ both $\|q\||\hat{u}(q)|^2$ and $\|q\|^{-2}|\hat{u}(q)|^2$ are integrable
(enforcing the zero-volume-change $\hat{u}(0) = 0$ decay since $\Phi_{\mathrm{bond}}(1, \xi) \sim \frac{3}{2}\xi^{-3}$)! -/
theorem finiteLayerField_bond_incompressible_iff (FS : FourierScaling2D) {H : ℝ}
    (hH : 0 < H) (u : R2 → ℝ) :
    FiniteLayerField FS (Phi_bond 1) H u ↔
      FiniteField u ∧
      AEStronglyMeasurable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume ∧
      Integrable (fun q : R2 => ‖q‖ * ‖FS.F u q‖ ^ 2) volume ∧
      Integrable (fun q : R2 => ‖q‖⁻¹ ^ 2 * ‖FS.F u q‖ ^ 2) volume := by
  have hden_bounds : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
      (4 / 3 : ℝ) * ξ ^ 3 ≤ Real.sinh (2 * ξ) - 2 * ξ ∧
      Real.sinh (2 * ξ) - 2 * ξ ≤ (4 / 3 : ℝ) * Real.cosh 2 * ξ ^ 3 := by
    intro ξ hξ h1
    have hmono3 : ∀ (f f' f'' f''' : ℝ → ℝ),
        f 0 = 0 → f' 0 = 0 → f'' 0 = 0 →
        (∀ t ∈ Set.Icc (0 : ℝ) ξ, HasDerivAt f (f' t) t) →
        (∀ t ∈ Set.Icc (0 : ℝ) ξ, HasDerivAt f' (f'' t) t) →
        (∀ t ∈ Set.Icc (0 : ℝ) ξ, HasDerivAt f'' (f''' t) t) →
        (∀ t ∈ Set.Icc (0 : ℝ) ξ, 0 ≤ f''' t) →
        0 ≤ f ξ := by
      intro f f' f'' f''' h0 h'0 h''0 hd1 hd2 hd3 hnn3
      have hm2 : MonotoneOn f'' (Set.Icc 0 ξ) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ξ)
          (fun t ht => (hd3 t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hd3 t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => hnn3 t (interior_subset ht))
      have hf''_nn : ∀ t ∈ Set.Icc (0 : ℝ) ξ, 0 ≤ f'' t := fun t ht =>
        h''0 ▸ hm2 (Set.left_mem_Icc.mpr hξ.le) ht ht.1
      have hm1 : MonotoneOn f' (Set.Icc 0 ξ) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ξ)
          (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hd2 t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => hf''_nn t (interior_subset ht))
      have hf'_nn : ∀ t ∈ Set.Icc (0 : ℝ) ξ, 0 ≤ f' t := fun t ht =>
        h'0 ▸ hm1 (Set.left_mem_Icc.mpr hξ.le) ht ht.1
      have hm0 : MonotoneOn f (Set.Icc 0 ξ) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ξ)
          (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hd1 t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => hf'_nn t (interior_subset ht))
      exact h0 ▸ hm0 (Set.left_mem_Icc.mpr hξ.le) (Set.right_mem_Icc.mpr hξ.le) hξ.le
    constructor
    · have h := hmono3
        (fun t => Real.sinh (2 * t) - 2 * t - (4 / 3) * t ^ 3)
        (fun t => 2 * Real.cosh (2 * t) - 2 - 4 * t ^ 2)
        (fun t => 4 * Real.sinh (2 * t) - 8 * t)
        (fun t => 8 * Real.cosh (2 * t) - 8)
        (by simp) (by simp) (by simp)
        (fun t _ => by
          have ha : HasDerivAt (fun s => Real.sinh (2 * s)) (2 * Real.cosh (2 * t)) t := by
            have h := (by simpa using (hasDerivAt_id' t).const_mul 2 : HasDerivAt (fun s => 2 * s) 2 t).sinh
            convert h using 1; ring
          have hb : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
          have hc : HasDerivAt (fun s => (4 / 3 : ℝ) * s ^ 3) (4 * t ^ 2) t := by
            have h := (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ); convert h using 1; norm_num; ring
          exact (ha.fun_sub hb).fun_sub hc)
        (fun t _ => by
          have ha : HasDerivAt (fun s => 2 * Real.cosh (2 * s)) (4 * Real.sinh (2 * t)) t := by
            have h := ((by simpa using (hasDerivAt_id' t).const_mul 2 : HasDerivAt (fun s => 2 * s) 2 t).cosh).const_mul 2
            convert h using 1; ring
          have hb : HasDerivAt (fun s => (2 : ℝ)) 0 t := hasDerivAt_const t 2
          have hc : HasDerivAt (fun s => 4 * s ^ 2) (8 * t) t := by
            have h := (hasDerivAt_pow 2 t).const_mul (4 : ℝ); convert h using 1; norm_num; ring
          simpa only [sub_zero] using (ha.fun_sub hb).fun_sub hc)
        (fun t _ => by
          have ha : HasDerivAt (fun s => 4 * Real.sinh (2 * s)) (8 * Real.cosh (2 * t)) t := by
            have h := ((by simpa using (hasDerivAt_id' t).const_mul 2 : HasDerivAt (fun s => 2 * s) 2 t).sinh).const_mul 4
            convert h using 1; ring
          have hb : HasDerivAt (fun s => 8 * s) 8 t := by simpa using (hasDerivAt_id' t).const_mul 8
          exact ha.fun_sub hb)
        (fun t _ => by linarith [Real.one_le_cosh (2 * t)])
      linarith
    · have h := hmono3
        (fun t => (4 / 3) * Real.cosh 2 * t ^ 3 - (Real.sinh (2 * t) - 2 * t))
        (fun t => 4 * Real.cosh 2 * t ^ 2 - (2 * Real.cosh (2 * t) - 2))
        (fun t => 8 * Real.cosh 2 * t - 4 * Real.sinh (2 * t))
        (fun t => 8 * Real.cosh 2 - 8 * Real.cosh (2 * t))
        (by simp) (by simp) (by simp)
        (fun t _ => by
          have ha : HasDerivAt (fun s => (4 / 3 : ℝ) * Real.cosh 2 * s ^ 3) (4 * Real.cosh 2 * t ^ 2) t := by
            have h := (hasDerivAt_pow 3 t).const_mul ((4 / 3 : ℝ) * Real.cosh 2); convert h using 1; norm_num; ring
          have hb : HasDerivAt (fun s => Real.sinh (2 * s)) (2 * Real.cosh (2 * t)) t := by
            have h := (by simpa using (hasDerivAt_id' t).const_mul 2 : HasDerivAt (fun s => 2 * s) 2 t).sinh
            convert h using 1; ring
          have hc : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
          exact ha.fun_sub (hb.fun_sub hc))
        (fun t _ => by
          have ha : HasDerivAt (fun s => 4 * Real.cosh 2 * s ^ 2) (8 * Real.cosh 2 * t) t := by
            have h := (hasDerivAt_pow 2 t).const_mul (4 * Real.cosh 2); convert h using 1; norm_num; ring
          have hb : HasDerivAt (fun s => 2 * Real.cosh (2 * s)) (4 * Real.sinh (2 * t)) t := by
            have h := ((by simpa using (hasDerivAt_id' t).const_mul 2 : HasDerivAt (fun s => 2 * s) 2 t).cosh).const_mul 2
            convert h using 1; ring
          have hc : HasDerivAt (fun s => (2 : ℝ)) 0 t := hasDerivAt_const t 2
          simpa only [sub_zero] using ha.fun_sub (hb.fun_sub hc))
        (fun t _ => by
          have ha : HasDerivAt (fun s => 8 * Real.cosh 2 * s) (8 * Real.cosh 2) t := by
            simpa using (hasDerivAt_id' t).const_mul (8 * Real.cosh 2)
          have hb : HasDerivAt (fun s => 4 * Real.sinh (2 * s)) (8 * Real.cosh (2 * t)) t := by
            have h := ((by simpa using (hasDerivAt_id' t).const_mul 2 : HasDerivAt (fun s => 2 * s) 2 t).sinh).const_mul 4
            convert h using 1; ring
          exact ha.fun_sub hb)
        (fun t ht => by
          have hle2 : Real.cosh (2 * t) ≤ Real.cosh 2 := by
            rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith [ht.1]), abs_of_pos two_pos]; linarith [ht.2]
          linarith)
      linarith
  set c₁ : ℝ := min 1 (3 / (2 * Real.cosh 2))
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (by have := Real.cosh_pos 2; positivity)
  have hlow : ∀ ξ : ℝ, 0 < ξ → c₁ * ξ⁻¹ ^ 3 ≤ Phi_bond 1 ξ := fun ξ hξ => by
    by_cases h1 : 1 ≤ ξ
    · have hinv : ξ⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_pos.mpr hξ).le (inv_le_one_of_one_le₀ h1)
      exact (mul_le_mul (min_le_left _ _) hinv (by positivity) zero_le_one).trans (by linarith [Phi_bond_gt_one le_rfl hξ])
    · push Not at h1
      unfold Phi_bond
      have hden_pos : 0 < 1 * Real.sinh (2 * ξ) - 2 * ξ := bond_denom_pos le_rfl hξ
      have hden_le := (hden_bounds ξ hξ h1.le).2
      have hnum_ge : (2 : ℝ) ≤ 1 * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (1 ^ 2 + 1) / 2 := by
        nlinarith [Real.one_le_cosh (2 * ξ), sq_nonneg ξ]
      have hdiv_ge : (3 / (2 * Real.cosh 2)) * ξ⁻¹ ^ 3 ≤
          (1 * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (1 ^ 2 + 1) / 2) / (1 * Real.sinh (2 * ξ) - 2 * ξ) := by
        rw [inv_pow, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by have := Real.cosh_pos 2; positivity) hden_pos]
        nlinarith [mul_le_mul_of_nonneg_left hden_le (by norm_num : (0 : ℝ) ≤ 3),
          mul_le_mul_of_nonneg_right hnum_ge (by have := Real.cosh_pos 2; positivity : 0 ≤ 2 * Real.cosh 2 * ξ ^ 3)]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hdiv_ge
  set M : ℝ := max (Phi_bond 1 1) (3 * (Real.cosh 2 + 3) / 4)
  have hM_nn : 0 ≤ M := le_trans (le_of_lt (lt_trans zero_lt_one (Phi_bond_gt_one le_rfl zero_lt_one))) (le_max_left _ _)
  have hupper : ∀ ξ : ℝ, 0 < ξ → Phi_bond 1 ξ ≤ M * (1 + ξ⁻¹ ^ 3) := fun ξ hξ => by
    by_cases h1 : 1 ≤ ξ
    · have hle : Phi_bond 1 ξ ≤ Phi_bond 1 1 := antitoneOn_Phi_bond le_rfl zero_lt_one hξ h1
      exact hle.trans ((le_max_left _ _).trans (by nlinarith [pow_pos (inv_pos.mpr hξ) 3]))
    · push Not at h1
      unfold Phi_bond
      have hden_pos : 0 < 1 * Real.sinh (2 * ξ) - 2 * ξ := bond_denom_pos le_rfl hξ
      have hden_ge := (hden_bounds ξ hξ h1.le).1
      have hcosh_le : Real.cosh (2 * ξ) ≤ Real.cosh 2 := by
        rw [Real.cosh_le_cosh, abs_of_pos (by positivity), abs_of_pos two_pos]; linarith
      have hnum_le : 1 * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (1 ^ 2 + 1) / 2 ≤ Real.cosh 2 + 3 := by nlinarith
      have hdiv_le : (1 * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (1 ^ 2 + 1) / 2) / (1 * Real.sinh (2 * ξ) - 2 * ξ) ≤
          (3 * (Real.cosh 2 + 3) / 4) * ξ⁻¹ ^ 3 := by
        rw [inv_pow, ← div_eq_mul_inv, div_div, div_le_div_iff₀ hden_pos (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hnum_le (by positivity : 0 ≤ 4 * ξ ^ 3),
          mul_le_mul_of_nonneg_left hden_ge (by have := Real.cosh_pos 2; positivity : 0 ≤ 3 * (Real.cosh 2 + 3))]
      exact hdiv_le.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans (by nlinarith))
  have hPhi_meas : Measurable (Phi_bond 1) := by
    unfold Phi_bond
    exact (((measurable_const.mul (Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_id))).add
      (measurable_const.mul (measurable_id.pow_const 2))).add measurable_const).div
      ((measurable_const.mul (Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_id))).sub
        (measurable_const.mul measurable_id))
  have hq_nz : ∀ᵐ q : R2 ∂volume, q ≠ 0 := ae_iff.mpr (by simp)
  constructor
  · rintro ⟨hf, hm, hint⟩
    have hint_plain : Integrable (fun q : R2 => ‖q‖ * Phi_bond 1 (‖q‖ * H) * ‖FS.F u q‖ ^ 2) volume := by
      have hmul := hint.const_mul ((2 * Real.pi) ^ 2); convert hmul using 1; ext q; field_simp [Real.pi_ne_zero]
    refine ⟨hf, hm, ?_, ?_⟩
    · refine hint_plain.mono' (continuous_norm.aestronglyMeasurable.mul hm) ?_
      filter_upwards [hq_nz] with q hq
      have hξ : 0 < ‖q‖ * H := mul_pos (norm_pos_iff.mpr hq) hH
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (Phi_bond_gt_one le_rfl hξ).le (by positivity : 0 ≤ ‖q‖ * ‖FS.F u q‖ ^ 2)]
    · refine (hint_plain.const_mul (H ^ 3 / c₁)).mono'
        (((continuous_norm.measurable.inv.pow_const 2).aestronglyMeasurable).mul hm) ?_
      filter_upwards [hq_nz] with q hq
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hξ : 0 < ‖q‖ * H := mul_pos hq_pos hH
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := hlow (‖q‖ * H) hξ
      have h2 : ‖q‖⁻¹ ^ 2 ≤ (H ^ 3 / c₁) * (‖q‖ * Phi_bond 1 (‖q‖ * H)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (H ^ 3 / c₁) * ‖q‖)
        have hl : (H ^ 3 / c₁) * ‖q‖ * (c₁ * (‖q‖ * H)⁻¹ ^ 3) = ‖q‖⁻¹ ^ 2 := by
          field_simp [hc₁_pos.ne', hq_pos.ne', hH.ne']
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖FS.F u q‖)]
  · rintro ⟨hf, hm, hint1, hint2⟩
    refine ⟨hf, hm, ?_⟩
    have hdom : Integrable (fun q : R2 =>
        (1 / (2 * Real.pi) ^ 2) * M * (‖q‖ * ‖FS.F u q‖ ^ 2 + H⁻¹ ^ 3 * (‖q‖⁻¹ ^ 2 * ‖FS.F u q‖ ^ 2))) volume :=
      (hint1.add (hint2.const_mul (H⁻¹ ^ 3))).const_mul ((1 / (2 * Real.pi) ^ 2) * M)
    refine hdom.mono' ((((measurable_const.mul continuous_norm.measurable).mul
        (hPhi_meas.comp (continuous_norm.measurable.mul measurable_const))).aestronglyMeasurable).mul hm) ?_
    filter_upwards [hq_nz] with q hq
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hξ : 0 < ‖q‖ * H := mul_pos hq_pos hH
    have hphi_pos : 0 < Phi_bond 1 (‖q‖ * H) := lt_trans zero_lt_one (Phi_bond_gt_one le_rfl hξ)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := hupper (‖q‖ * H) hξ
    have h2 : ‖q‖ * Phi_bond 1 (‖q‖ * H) ≤ M * (‖q‖ + H⁻¹ ^ 3 * ‖q‖⁻¹ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have hsimp : ‖q‖ * (M * (1 + (‖q‖ * H)⁻¹ ^ 3)) = M * (‖q‖ + H⁻¹ ^ 3 * ‖q‖⁻¹ ^ 2) := by
        field_simp [hq_pos.ne', hH.ne']
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 / (2 * Real.pi) ^ 2) * ‖FS.F u q‖ ^ 2)]

/-- Plancherel on the intersection of L² with the homogeneous trace
space, including the converse for the chosen Fourier representative. -/
def LayerPlancherel (FS : FourierScaling2D) : Prop :=
  ∀ u, FiniteField u → (MemLp u 2 volume ↔ Integrable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume)

/-- The classical trace lifting on the unit strip with one face fixed.
Only existence of the lift of an inhomogeneous half-order trace is used. -/
def UnitSlabLifting : Prop :=
  ∀ (T : ElasticTensor3D) (u : R2 → ℝ), FiniteField u → MemLp u 2 volume →
    Nonempty (BondedSlabField T 1 u)

/-- On the homogeneous trace space, the compressible slab domain at
every positive thickness is the inhomogeneous half-order space. -/
theorem slab_domain_iff (lift : UnitSlabLifting) (T : ElasticTensor3D)
    {H : ℝ} (hH : 0 < H) {u : R2 → ℝ} (hu : FiniteField u) :
    U_slab_3DENN T H u < ⊤ ↔ MemLp u 2 volume := by
  rw [U_slab_3DENN_lt_top_iff]
  constructor
  · rintro ⟨F⟩
    exact (memLp_two_iff_integrable_sq hu.1.aestronglyMeasurable).mpr
      (BondedSlabField.trace_sq_integrable hH F)
  · intro h
    obtain ⟨F⟩ := lift T u hu h
    exact ⟨F.fromUnit hH⟩

/-- Physical L² characterization for the frictionless and compressible
bonded multipliers. The derivative-weighted Fourier energy already
comes with the homogeneous half-order field. -/
theorem layer_domains_L2 (FS : FourierScaling2D) (P : LayerPlancherel FS)
    {H : ℝ} (hH : 0 < H) (u : R2 → ℝ) :
    (FiniteLayerField FS Phi_fric H u ↔ FiniteField u ∧ MemLp u 2 volume) ∧
    (∀ κ > 1, FiniteLayerField FS (Phi_bond κ) H u ↔ FiniteField u ∧ MemLp u 2 volume) := by
  have he : (FiniteField u ∧ AEStronglyMeasurable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume ∧
        Integrable (fun q : R2 => ‖q‖ * ‖FS.F u q‖ ^ 2) volume ∧
        Integrable (fun q : R2 => ‖FS.F u q‖ ^ 2) volume) ↔ FiniteField u ∧ MemLp u 2 volume := by
    constructor
    · rintro ⟨hu, _, _, hi⟩
      exact ⟨hu, (P u hu).mpr hi⟩
    · rintro ⟨hu, hv⟩
      have hl := (P u hu).mp hv
      refine ⟨hu, hl.aestronglyMeasurable, ?_, hl⟩
      have hmul := (FS.plancherel_int u hu).const_mul ((2 * Real.pi) ^ 2)
      convert hmul using 1; ext q; field_simp [Real.pi_ne_zero]
  exact ⟨(finiteLayerField_fric_iff FS hH u).trans he,
    fun _ hk => (finiteLayerField_bond_compressible_iff FS hk hH u).trans he⟩

/-- A nonzero value at the origin would force a uniform positive
integral on every small disk, contradicting absolute continuity of the
integral. In dimension two the area cancels the inverse-square weight. -/
theorem zero_frequency_of_inverse_square {F : R2 → ℂ} (hc : ContinuousAt F 0)
    (hi : Integrable (fun q : R2 => ‖q‖⁻¹ ^ 2 * ‖F q‖ ^ 2) volume) : F 0 = 0 := by
  by_contra h
  let a := ‖F 0‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr h)
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp
    (hc.norm.eventually (lt_mem_nhds (show a < ‖F 0‖ from half_lt_self (norm_pos_iff.mpr h))))
  have hv : Tendsto ((volume : Measure R2) ∘ fun r : ℝ => Metric.ball (0 : R2) r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ => Real.pi * r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show ContinuousAt (fun r : ℝ => Real.pi * r ^ 2) 0 by fun_prop).tendsto
        (s := Set.Ioi 0))
    refine (show Tendsto (fun r : ℝ => ENNReal.ofReal (Real.pi * r ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0)
      by simpa using ENNReal.tendsto_ofReal hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (volume_ball_R2 (0 : R2) (show 0 < r from hr).le).symm
  have hsmall := hi.tendsto_setIntegral_nhds_zero (s := fun r : ℝ => Metric.ball (0 : R2) r) hv
  have hcst : 0 < Real.pi * a ^ 2 := by positivity
  have hgood : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < δ :=
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r, ⟨hr', hrδ⟩, hlt⟩ := (hgood.and (hsmall.eventually (eventually_lt_nhds hcst))).exists
  have hle : (∫ _x in Metric.ball (0 : R2) r, r⁻¹ ^ 2 * a ^ 2) ≤
      ∫ q in Metric.ball (0 : R2) r, ‖q‖⁻¹ ^ 2 * ‖F q‖ ^ 2 := by
    refine integral_mono_ae (integrableOn_const (hs := measure_ball_lt_top.ne))
      hi.integrableOn ?_
    have hnz : ∀ᵐ q : R2 ∂volume, q ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hnz] with q hq hqn
    have hq0 := norm_pos_iff.mpr hqn
    have hqr : ‖q‖ < r := by simpa [Metric.mem_ball] using hq
    have hqa : a < ‖F q‖ := hnear (Metric.ball_subset_ball hrδ.le hq)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hq0 hqr.le) 2)
      (pow_le_pow_left₀ ha.le hqa.le 2) (sq_nonneg _) (sq_nonneg _)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_R2 _ hr'.le,
    ENNReal.toReal_ofReal (by positivity)] at hle
  have he : Real.pi * r ^ 2 * (r⁻¹ ^ 2 * a ^ 2) = Real.pi * a ^ 2 := by field_simp
  rw [he] at hle
  exact hlt.not_ge hle

/-- For an integrable trace of the incompressible bonded layer, the
Fourier value at zero and the net volume displacement both vanish. -/
theorem thm_6b_bonded_volume_conservation (FS : FourierScaling2D) {H : ℝ} (hH : 0 < H)
    {u : R2 → ℝ} (hv : FiniteLayerField FS (Phi_bond 1) H u) (hi : Integrable u volume) :
    FS.F u 0 = 0 ∧ (∫ x : R2, u x) = 0 := by
  have hc : ContinuousAt (FS.F u) 0 := by
    rw [FS.eq_fourierTransform2D u hi]
    let f : R2 → R2 → ℂ := fun q x => Complex.exp (-Complex.I * ((inner ℝ q x : ℝ) : ℂ)) * (u x : ℂ)
    have hm : ∀ᶠ q in 𝓝 (0 : R2), AEStronglyMeasurable (f q) volume := by
      refine Eventually.of_forall fun q => ?_
      exact (show Continuous (fun x : R2 => Complex.exp (-Complex.I * ((inner ℝ q x : ℝ) : ℂ)))
        by fun_prop).aestronglyMeasurable.mul hi.ofReal.aestronglyMeasurable
    refine MeasureTheory.continuousAt_of_dominated hm ?_ hi.norm ?_
    · refine Eventually.of_forall fun q => Eventually.of_forall fun x => ?_
      simp [norm_mul, Complex.norm_exp]
    · exact Eventually.of_forall fun x => (show Continuous (fun q => f q x) by unfold f; fun_prop).continuousAt
  have hz := zero_frequency_of_inverse_square hc
    (((finiteLayerField_bond_incompressible_iff FS hH u).mp hv).2.2.2)
  refine ⟨hz, ?_⟩
  rw [FS.eq_fourierTransform2D u hi] at hz
  simpa [fourierTransform2D, integral_complex_ofReal] using hz

theorem finiteLayerField_excludes_one (FS : FourierScaling2D) (Φ : ℝ → ℝ) (H : ℝ) :
    ¬ FiniteLayerField FS Φ H (fun _ => 1) := by
  intro h
  have h4 := h.1.2.1
  simp [memLp_const_iff] at h4

/-- The multiplier gives a strictly negative derivative for any nonzero
finite-energy trace. Positivity of the half-space energy keeps the Fourier
transform from vanishing almost everywhere. -/
theorem layer_derivative_neg (FS : FourierScaling2D) {Φ : ℝ → ℝ} {u : R2 → ℝ}
    {E H C : ℝ} (hE : 0 < E) (hH : 0 < H) (hu : FiniteLayerField FS Φ H u)
    (hn : volume {x : R2 | u x ≠ 0} ≠ 0)
    (hneg : ∀ ξ > 0, deriv Φ ξ < 0)
    (hb : ∀ ξ > 0, |ξ * deriv Φ ξ| ≤ C * Φ ξ) :
    (E / 4) * (∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H) * ‖FS.F u q‖ ^ 2) < 0 := by
  let c := 1 / (2 * Real.pi) ^ 2
  have hc : 0 < c := by unfold c; positivity
  let D := fun q : R2 => c * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H) * ‖FS.F u q‖ ^ 2
  have h0 : ∀ q : R2, D q ≤ 0 := by
    intro q
    by_cases hq : q = 0
    · simp [D,hq]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg _ (mul_pos (norm_pos_iff.mpr hq) hH)).le)
        (sq_nonneg _)
  have hint : Integrable D volume := by
    have hm : Measurable (deriv Φ) := measurable_deriv Φ
    have hd : AEStronglyMeasurable D volume :=
      (((measurable_const.mul (continuous_norm.measurable.pow_const 2)).mul
      (hm.comp (continuous_norm.measurable.mul measurable_const))).aestronglyMeasurable).mul hu.2.1
    refine (hu.2.2.const_mul (C / H)).mono' hd (Eventually.of_forall fun q => ?_)
    by_cases hq : q = 0
    · simp [D,hq]
    have hq' := norm_pos_iff.mpr hq
    have hh := hb _ (mul_pos hq' hH)
    have hle := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hh)
      (show 0 ≤ c * ‖q‖ * ‖FS.F u q‖ ^ 2 by positivity)
    rw [Real.norm_eq_abs, abs_of_nonpos (h0 q)]
    apply le_of_mul_le_mul_left _ hH
    change H * -D q ≤ H * (C / H * (c * ‖q‖ * Φ (‖q‖ * H) * ‖FS.F u q‖ ^ 2))
    rw [← mul_assoc H (C / H), mul_div_cancel₀ _ hH.ne']
    unfold D
    linarith
  apply mul_neg_of_pos_of_neg (by positivity)
  change (∫ q : R2, D q) < 0
  refine lt_of_le_of_ne (integral_nonpos h0) fun hzero => ?_
  have ha : (fun q => -D q) =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun q => neg_nonneg.mpr (h0 q)) hint.neg).mp ?_
    rw [integral_neg, hzero, neg_zero]
  have hf : U_el_fourier E (FS.F u) = 0 := by
    unfold U_el_fourier
    have hz : ∀ᵐ q : R2 ∂volume, q ≠ 0 := ae_iff.mpr (by simp)
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero, mul_zero]
    filter_upwards [ha, hz] with q hq hq0
    have hq' := norm_pos_iff.mpr hq0
    have hnz : c * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H) ≠ 0 :=
      mul_ne_zero (by positivity) (hneg _ (mul_pos hq' hH)).ne
    have hq'' : -(c * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H) * ‖FS.F u q‖ ^ 2) = 0 := hq
    have hx := (mul_eq_zero.mp (neg_eq_zero.mp hq'')).resolve_left hnz
    rw [hx, mul_zero]
  rw [FS.plancherel_U_el E hE u hu.1] at hf
  have hp := U_elENN_pos_of_memLp_ne_zero hE hu.1.1 hu.1.2.1 hn
  exact (ENNReal.toReal_pos hp.ne' (Galin.finite_elastic hu.1 E)).ne' hf

/-- Thickness derivative and strict sign for every nonzero admissible
bonded isotropic trace, independently of cohesive equilibrium. -/
theorem thm_6b_plancherel_bonded_regular (FS : FourierScaling2D) {E_star κ H : ℝ}
    (hE : 0 ≤ E_star) (hκ : 1 ≤ κ) (hH : 0 < H)
    {u : R2 → ℝ} (hu_VH : FiniteLayerField FS (Phi_bond κ) H u) :
    let dU_dH : ℝ → ℝ := fun H' => (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (Phi_bond κ) (‖q‖ * H') * ‖FS.F u q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star (Phi_bond κ) H' (FS.F u)) (dU_dH H) H ∧
    ContinuousAt dU_dH H ∧
    dU_dH H ≤ 0 ∧
    (0 < E_star → volume {x : R2 | u x ≠ 0} ≠ 0 → dU_dH H < 0) := by
  have hint_plain : Integrable (fun q : R2 => ‖q‖ * Phi_bond κ (‖q‖ * H) * ‖FS.F u q‖ ^ 2) volume := by
    have hmul := hu_VH.2.2.const_mul ((2 * Real.pi) ^ 2)
    convert hmul using 1; ext q; field_simp [Real.pi_ne_zero]
  have hint_half_plain := integrable_bond_half_of_H hκ hH hu_VH.2.1 hint_plain
  have hint_half : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_bond κ (‖q‖ * (H / 2)) * ‖FS.F u q‖ ^ 2) volume := by
    have hmul := hint_half_plain.const_mul (1 / (2 * Real.pi) ^ 2)
    convert hmul using 1; ext q; ring
  have hdct := hasDerivAt_U_el_layer_of_bound hE hH (by linarith : 0 ≤ κ + 3)
    (fun ξ hξ => le_of_lt (lt_trans zero_lt_one (Phi_bond_gt_one hκ hξ)))
    (antitoneOn_Phi_bond hκ)
    (fun ξ hξ => (hasDerivAt_Phi_bond hκ hξ).differentiableAt)
    (fun ξ hξ => le_of_lt (Phi_bond_deriv_neg hκ hξ))
    (fun ξ hξ => Phi_bond_mul_deriv_bound hκ hξ)
    hu_VH.2.1 hint_half
  have hΦ'_cont : ContinuousOn (deriv (Phi_bond κ)) (Set.Ioi 0) := by
    have hcongr : Set.EqOn (deriv (Phi_bond κ))
        (fun ξ => -((κ * Real.cosh (2 * ξ) + 1) * (κ ^ 2 - 1 + 4 * ξ ^ 2)) /
          (κ * Real.sinh (2 * ξ) - 2 * ξ) ^ 2) (Set.Ioi 0) :=
      fun ξ hξ => (hasDerivAt_Phi_bond hκ hξ).deriv
    refine ContinuousOn.congr ?_ hcongr
    have hnum : ContinuousOn (fun ξ => -((κ * Real.cosh (2 * ξ) + 1) * (κ ^ 2 - 1 + 4 * ξ ^ 2))) (Set.Ioi 0) := by
      fun_prop
    have hden : ContinuousOn (fun ξ => (κ * Real.sinh (2 * ξ) - 2 * ξ) ^ 2) (Set.Ioi 0) := by
      fun_prop
    exact hnum.div hden (fun ξ hξ => pow_ne_zero 2 (bond_denom_pos hκ hξ).ne')
  have hcont_dU := continuousAt_dU_dH_of_bound (E_star := E_star) hH (by linarith : 0 ≤ κ + 3)
    (fun ξ hξ => le_of_lt (lt_trans zero_lt_one (Phi_bond_gt_one hκ hξ)))
    (antitoneOn_Phi_bond hκ) hΦ'_cont (fun ξ hξ => Phi_bond_mul_deriv_bound hκ hξ) hu_VH.2.1 hint_half
  exact ⟨hdct.1, hcont_dU, hdct.2, fun hpos hn =>
    layer_derivative_neg FS hpos hH hu_VH hn (fun ξ hξ => Phi_bond_deriv_neg hκ hξ) (fun ξ hξ => Phi_bond_mul_deriv_bound hκ hξ)⟩

/-- **Theorem 6(b) — Non-$L^1$ Plancherel Isotropic Bonded Layer Virial Law (on $\mathcal{V}_H$,
WITH proved `ContinuousAt dU_dH H`!):** -/
theorem thm_6b_plancherel_bonded_layer_virial (FS : FourierScaling2D) {E_star κ H d ε : ℝ}
    (hE : 0 ≤ E_star) (hκ : 1 ≤ κ) (hH : 0 < H) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hu_VH : FiniteLayerField FS (Phi_bond κ) H u)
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
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (FS.F (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    let dU_dH : ℝ → ℝ := fun H' => (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (Phi_bond κ) (‖q‖ * H') * ‖FS.F u q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star (Phi_bond κ) H' (FS.F u)) (dU_dH H) H ∧
    ContinuousAt dU_dH H ∧
    dU_dH H ≤ 0 ∧
    U_el_layer E_star (Phi_bond κ) H (FS.F u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH H ∧
    U_el_layer E_star (Phi_bond κ) H (FS.F u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
      2 * U_adh φ u h d := by
  obtain ⟨hd, hcont_dU, hnonpos, _⟩ :=
    thm_6b_plancherel_bonded_regular FS hE hκ hH hu_VH
  have hloc' : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (FS.F u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (FS.F (dilate lam u)) +
          Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (FS.F u)) +
          Phi_cohesive φ (dilate lam u) h d) := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with lam hlam; rw [FS.dilate_eq u lam hlam]
    exact h_loc_min.congr hev
  have h_phi_deriv := hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff
  set dU0 := (E_star / 4) * ∫ q : R2,
    (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (Phi_bond κ) (‖q‖ * H) * ‖FS.F u q‖ ^ 2
  have hU_deriv : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (FS.F u)))
      (-U_el_layer E_star (Phi_bond κ) H (FS.F u) + H * dU0) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (FS.F u))) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el_layer E_star (Phi_bond κ) (lam * H) (FS.F u)) := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with lam hlam
      exact U_el_layer_dilate E_star (Phi_bond κ) H (FS.F u) hlam
    have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hlin : HasDerivAt (fun lam : ℝ => lam * H) H 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const H
    have hcomp : HasDerivAt (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) (lam * H) (FS.F u))
        (dU0 * H) 1 :=
      HasDerivAt.comp (h₂ := fun H' : ℝ => U_el_layer E_star (Phi_bond κ) H' (FS.F u)) 1
        (by simpa only [one_mul] using hd) hlin
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el_layer E_star (Phi_bond κ) (lam * H) (FS.F u))
        (-U_el_layer E_star (Phi_bond κ) H (FS.F u) + H * dU0) 1 := by
      convert hinv.mul hcomp using 1; simp only [one_mul, inv_one]; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with lam hlam; exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      convert (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow 2 using 1; norm_num
    have hprod := hfac.mul h_phi_deriv
    rw [show ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d by unfold Phi_cohesive; simp] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d + ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hstat : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star (Phi_bond κ) H (fourierDilate lam (FS.F u)) +
        Phi_cohesive φ (dilate lam u) h d) 0 1 := by
    have hd := hU_deriv.add hPhi_deriv; have h0 := hloc'.hasDerivAt_eq_zero hd; rwa [h0] at hd
  have hvir := theorem_6b_isotropic_layer_virial hH hd hnonpos hp h_phi_deriv hstat
  exact ⟨hd, hcont_dU, hnonpos, hvir.1, hvir.2⟩

/-- Thickness derivative and strict sign for every nonzero admissible
frictionless isotropic trace, independently of cohesive equilibrium. -/
theorem thm_6b_plancherel_frictionless_regular (FS : FourierScaling2D) {E_star H : ℝ}
    (hE : 0 ≤ E_star) (hH : 0 < H)
    {u : R2 → ℝ} (hu_VH : FiniteLayerField FS Phi_fric H u) :
    let dU_dH : ℝ → ℝ := fun H' => (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Phi_fric (‖q‖ * H') * ‖FS.F u q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star Phi_fric H' (FS.F u)) (dU_dH H) H ∧
    ContinuousAt dU_dH H ∧
    dU_dH H ≤ 0 ∧
    (0 < E_star → volume {x : R2 | u x ≠ 0} ≠ 0 → dU_dH H < 0) := by
  have hint_plain : Integrable (fun q : R2 => ‖q‖ * Phi_fric (‖q‖ * H) * ‖FS.F u q‖ ^ 2) volume := by
    have hmul := hu_VH.2.2.const_mul ((2 * Real.pi) ^ 2)
    convert hmul using 1; ext q; field_simp [Real.pi_ne_zero]
  have hint_half_plain := integrable_fric_half_of_H hH hu_VH.2.1 hint_plain
  have hint_half : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Phi_fric (‖q‖ * (H / 2)) * ‖FS.F u q‖ ^ 2) volume := by
    have hmul := hint_half_plain.const_mul (1 / (2 * Real.pi) ^ 2)
    convert hmul using 1; ext q; ring
  have hdct := hasDerivAt_U_el_layer_of_bound hE hH (by norm_num : (0 : ℝ) ≤ 2)
    (fun ξ hξ => le_of_lt (lt_trans zero_lt_one (Phi_fric_gt_one hξ)))
    antitoneOn_Phi_fric
    (fun ξ hξ => (hasDerivAt_Phi_fric hξ).differentiableAt)
    (fun ξ hξ => le_of_lt (Phi_fric_deriv_neg hξ))
    (fun ξ hξ => Phi_fric_mul_deriv_bound hξ)
    hu_VH.2.1 hint_half
  have hΦ'_cont : ContinuousOn (deriv Phi_fric) (Set.Ioi 0) := by
    have hcongr : Set.EqOn (deriv Phi_fric) (fun ξ => -(2 * ξ * Real.cosh ξ) / Real.sinh ξ ^ 3) (Set.Ioi 0) :=
      fun ξ hξ => (hasDerivAt_Phi_fric hξ).deriv
    refine ContinuousOn.congr ?_ hcongr
    have hnum : ContinuousOn (fun ξ => -(2 * ξ * Real.cosh ξ)) (Set.Ioi 0) := by fun_prop
    have hden : ContinuousOn (fun ξ => Real.sinh ξ ^ 3) (Set.Ioi 0) := by fun_prop
    exact hnum.div hden (fun ξ hξ => pow_ne_zero 3 (sinh_pos_of_pos hξ).ne')
  have hcont_dU := continuousAt_dU_dH_of_bound (E_star := E_star) hH (by norm_num : (0 : ℝ) ≤ 2)
    (fun ξ hξ => le_of_lt (lt_trans zero_lt_one (Phi_fric_gt_one hξ)))
    antitoneOn_Phi_fric hΦ'_cont (fun ξ hξ => Phi_fric_mul_deriv_bound hξ) hu_VH.2.1 hint_half
  exact ⟨hdct.1, hcont_dU, hdct.2, fun hpos hn =>
    layer_derivative_neg FS hpos hH hu_VH hn (fun ξ hξ => Phi_fric_deriv_neg hξ) (fun ξ hξ => Phi_fric_mul_deriv_bound hξ)⟩

/-- **Theorem 6(b) — Non-$L^1$ Plancherel Isotropic Frictionless Layer Virial Law (on $\mathcal{V}_H$,
WITH proved `ContinuousAt dU_dH H`!):** -/
theorem thm_6b_plancherel_frictionless_layer_virial (FS : FourierScaling2D) {E_star H d ε : ℝ}
    (hE : 0 ≤ E_star) (hH : 0 < H) (hε : 0 < ε)
    {φ : ℝ → ℝ} {u h p bound : R2 → ℝ}
    (hu_VH : FiniteLayerField FS Phi_fric H u)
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
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (FS.F (dilate lam u)) +
        Phi_cohesive φ (dilate lam u) h d) 1) :
    let dU_dH : ℝ → ℝ := fun H' => (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Phi_fric (‖q‖ * H') * ‖FS.F u q‖ ^ 2
    HasDerivAt (fun H' : ℝ => U_el_layer E_star Phi_fric H' (FS.F u)) (dU_dH H) H ∧
    ContinuousAt dU_dH H ∧
    dU_dH H ≤ 0 ∧
    U_el_layer E_star Phi_fric H (FS.F u) - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU_dH H ∧
    U_el_layer E_star Phi_fric H (FS.F u) - ∫ x : R2, p x * fderiv ℝ h x x ≤
      2 * U_adh φ u h d := by
  obtain ⟨hd, hcont_dU, hnonpos, _⟩ :=
    thm_6b_plancherel_frictionless_regular FS hE hH hu_VH
  have hloc' : IsLocalMin
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (FS.F u)) +
        Phi_cohesive φ (dilate lam u) h d) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star Phi_fric H (FS.F (dilate lam u)) +
          Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (FS.F u)) +
          Phi_cohesive φ (dilate lam u) h d) := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with lam hlam; rw [FS.dilate_eq u lam hlam]
    exact h_loc_min.congr hev
  have h_phi_deriv := hasDerivAt_Phi_dilate_integral hε h_meas h_int_phi h_meas' h_bound_int h_dom h_diff
  set dU0 := (E_star / 4) * ∫ q : R2,
    (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Phi_fric (‖q‖ * H) * ‖FS.F u q‖ ^ 2
  have hU_deriv : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (FS.F u)))
      (-U_el_layer E_star Phi_fric H (FS.F u) + H * dU0) 1 := by
    have hev : (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (FS.F u))) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ * U_el_layer E_star Phi_fric (lam * H) (FS.F u)) := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with lam hlam
      exact U_el_layer_dilate E_star Phi_fric H (FS.F u) hlam
    have hinv : HasDerivAt (fun lam : ℝ => lam⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hlin : HasDerivAt (fun lam : ℝ => lam * H) H 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const H
    have hcomp : HasDerivAt (fun lam : ℝ => U_el_layer E_star Phi_fric (lam * H) (FS.F u))
        (dU0 * H) 1 :=
      HasDerivAt.comp (h₂ := fun H' : ℝ => U_el_layer E_star Phi_fric H' (FS.F u)) 1
        (by simpa only [one_mul] using hd) hlin
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ * U_el_layer E_star Phi_fric (lam * H) (FS.F u))
        (-U_el_layer E_star Phi_fric H (FS.F u) + H * dU0) 1 := by
      convert hinv.mul hcomp using 1; simp only [one_mul, inv_one]; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hPhi_deriv : HasDerivAt (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d)
      ((-2) * Phi_cohesive φ u h d +
        ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
    have hev : (fun lam : ℝ => Phi_cohesive φ (dilate lam u) h d) =ᶠ[𝓝 (1 : ℝ)]
        (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d)) := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with lam hlam; exact Phi_cohesive_dilate φ u h d hlam
    have hfac : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2) (-2 : ℝ) 1 := by
      convert (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow 2 using 1; norm_num
    have hprod := hfac.mul h_phi_deriv
    rw [show ∫ y : R2, φ (u y + h ((1 : ℝ)⁻¹ • y) - d) = Phi_cohesive φ u h d by unfold Phi_cohesive; simp] at hprod
    have hprod' : HasDerivAt (fun lam : ℝ => lam⁻¹ ^ 2 * ∫ y : R2, φ (u y + h (lam⁻¹ • y) - d))
        ((-2) * Phi_cohesive φ u h d + ∫ y : R2, deriv φ (u y + h y - d) * (-(fderiv ℝ h y y))) 1 := by
      convert hprod using 1; ring
    exact hprod'.congr_of_eventuallyEq hev
  have hstat : HasDerivAt
      (fun lam : ℝ => U_el_layer E_star Phi_fric H (fourierDilate lam (FS.F u)) +
        Phi_cohesive φ (dilate lam u) h d) 0 1 := by
    have hd := hU_deriv.add hPhi_deriv; have h0 := hloc'.hasDerivAt_eq_zero hd; rwa [h0] at hd
  have hvir := theorem_6b_isotropic_layer_virial hH hd hnonpos hp h_phi_deriv hstat
  exact ⟨hd, hcont_dU, hnonpos, hvir.1, hvir.2⟩

end Paper
end AdhesionContactLaw
