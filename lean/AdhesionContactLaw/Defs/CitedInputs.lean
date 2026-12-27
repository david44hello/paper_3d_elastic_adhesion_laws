-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Hypotheses of the auxiliary library results

These records include conditional steps from the paper itself. Their names
describe the subject of the inputs. Neither compared theorem assumes a record from this file.
See WHAT_TO_READ.md for the distinction between models and physical claims.
-/

/-- The boundary shape derivative and divergence identities are combined
with the profile derivative, pairing and continuity assumed here from the
argument of Theorem 1(c), Step 2. The latter are separate mathematical inputs. -/
structure HadamardIrwinGriffithData (E_star d : ℝ) (Ω : Set R2) (h : R2 → ℝ)
    (B : Type*) [MeasurableSpace B] where
  /-- Arc-length measure $ds$ on $\partial\Omega$. -/
  μB : Measure B
  /-- Boundary point position $\mathbf{x}(s) \in \partial\Omega$. -/
  pos : B → R2
  /-- Outward unit normal $\hat{\mathbf{n}}(s)$ on $\partial\Omega$. -/
  normal : B → R2
  /-- Local Mode-I Irwin–Griffith energy release rate $G_{\mathrm{loc}}(s) = K_I(s)^2 / (2 E^*) \ge 0$. -/
  G_loc : B → ℝ
  G_loc_nonneg : ∀ s : B, 0 ≤ G_loc s
  /-- Area $A(\Omega) = |\Omega| > 0$ of the bounded $C^2$ patch. -/
  A : ℝ
  A_eq : A = (volume Ω).toReal
  A_pos : 0 < A
  /-- Classical 2D Divergence Theorem on $\Omega$:
  $\int_{\partial\Omega} (\mathbf{x} - \mathbf{x}_0)\cdot\hat{\mathbf{n}}(s)\,ds = 2 A(\Omega)$. -/
  div_thm : ∀ x0 : R2, ∫ s : B, inner ℝ (pos s - x0) (normal s) ∂μB = 2 * A
  /-- Boundary integrability of the energy-release-rate flux and positive-projection flux. -/
  integrable_G_flux : ∀ x0 : R2,
    Integrable (fun s : B => G_loc s * inner ℝ (pos s - x0) (normal s)) μB
  integrable_pos_flux : ∀ x0 : R2,
    Integrable (fun s : B => max (inner ℝ (pos s - x0) (normal s)) 0) μB
  /-- Two-parameter Dirichlet energy $\mathcal{E}(\lambda_1, \lambda_2) =
  \min\{U_{\mathrm{el}}[v] : v = d - h(\cdot/\lambda_2) \text{ on } \lambda_1\Omega\}$
  agreeing along the diagonal $\lambda_1 = \lambda_2 = \lambda$ with `E_jkr`. -/
  E_dir : ℝ → ℝ → ℝ
  E_dir_diag : ∀ lam : ℝ, 0 < lam → E_dir lam lam = E_jkr E_star d Ω h lam
  /-- Hadamard–Irwin–Griffith radial boundary shape derivative at fixed profile $\lambda_2 = 1$
  (`Knowles–Sternberg 1972` [20], `Budiansky–Rice 1973` [21], `Ros-Oton–Serra 2014` [3], p. 7). -/
  hadamard_boundary_deriv :
    HasDerivAt (fun lam1 : ℝ => E_dir lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) 1
  /-- Profile-dilation partial derivative $\partial_{\lambda_2}\mathcal{E}(\lambda_1, \lambda_2)$
  arising from differentiating the quadratic form $\mathcal{E}(\lambda_1, \lambda_2)$ in $\lambda_2$
  with continuous value at $(1, 1)$ equal to the $H^{-1/2}$–$H^{1/2}$ pairing
  $\langle p, \mathbf{x}\cdot\nabla h\rangle$. -/
  dE_dlam2 : ℝ → ℝ → ℝ
  p_dot_xgradh : ℝ
  dE_dlam2_at_one : dE_dlam2 1 1 = p_dot_xgradh
  hasDerivAt_lam2 : ∀ᶠ (p : ℝ × ℝ) in 𝓝 ((1 : ℝ), (1 : ℝ)),
    HasDerivAt (fun lam2 : ℝ => E_dir p.1 lam2) (dE_dlam2 p.1 p.2) p.2
  continuousAt_dE_dlam2 : ContinuousAt (Function.uncurry dE_dlam2) (1, 1)

/-- The disk alternative is stronger than the cited moving-plane symmetry.
It assumes the reduction of all remaining cases to a stationary annulus. -/
structure FractionalSerrinSymmetryData (Ω : Set R2)
    (B : Type*) [MeasurableSpace B] (G_loc : B → ℝ) (w : ℝ) where
  /-- The reduction to these two cases is an extra hypothesis. -/
  radial_symmetry_of_uniform_G :
    (∀ s : B, G_loc s = w) →
    (∃ (x0 : R2) (a : ℝ), 0 < a ∧ Ω = Metric.ball x0 a) ∨ (∃ (E_star ρ : ℝ), 0 < E_star ∧ 0 < ρ ∧ ρ < 1 ∧
      HasDerivAt (K_tilde_ring E_star) 0 ρ)

/-- The partial derivative data follow the Hadamard convention.
The thin-ring limits follow by a separate variational proof. -/
structure AnnulusHadamardData (E_star : ℝ) (hE : 0 < E_star) where
  /-- Outer- and inner-rim unit-displacement energy release rates $G_{\mathrm{out}}^{(1)}(b, a)$
  and $G_{\mathrm{in}}^{(1)}(b, a)$ on $\Omega_{b,a}$. -/
  G_out1 : ℝ → ℝ → ℝ
  G_in1 : ℝ → ℝ → ℝ
  /-- Hadamard shape derivatives of $K(\Omega_{b,a})$ at unit displacement (PDF p. 10):
  $\partial_a K(b, a) = 4\pi a G_{\mathrm{out}}^{(1)}(b, a)$ and
  $\partial_b K(b, a) = -4\pi b G_{\mathrm{in}}^{(1)}(b, a)$. -/
  hadamard_da : ∀ b a : ℝ, 0 < b → b < a →
    HasDerivAt (fun a' : ℝ => K_ring E_star b a') (4 * Real.pi * a * G_out1 b a) a
  hadamard_db : ∀ b a : ℝ, 0 < b → b < a →
    HasDerivAt (fun b' : ℝ => K_ring E_star b' a) (-(4 * Real.pi * b * G_in1 b a)) b

/-- Elliptical stiffness, mean and cone parameters in the normalization
of Theorem 3 and Corollary 1. Galin energy is computed separately. -/
structure EllipticalGalinJohnsonData (E_star : ℝ) (hE : 0 < E_star) where
  /-- Elliptical flat-punch stiffness $K(\Omega_{a,b})$ (`Johnson 1985` [15], p. 13). -/
  K_ellip : ℝ → ℝ → ℝ
  K_ellip_eq : ∀ a g : ℝ, 0 < a → 0 < g → g ≤ 1 →
    K_ellip a g = Real.pi * E_star * a / ellipticK (1 - g ^ 2)
  /-- Normalized elliptical capacitary moments $\langle X^2 \rangle_\sigma = \langle Y^2 \rangle_\sigma = 1/3$
  giving $d_0(\Omega_{a,b}) = \frac{a^2}{2 R_1}\langle X^2\rangle_\sigma + \frac{b^2}{2 R_2}\langle Y^2\rangle_\sigma$. -/
  d0_ellip : ℝ → ℝ → ℝ → ℝ → ℝ
  d0_ellip_eq : ∀ r1 r2 a g : ℝ, 0 < r1 → 0 < r2 → 0 < a → 0 < g → g ≤ 1 →
    d0_ellip r1 r2 a g = (a ^ 2 / (2 * r1)) * (1 / 3) + ((g * a) ^ 2 / (2 * r2)) * (1 / 3)
  /-- Classical circular conical punch constants (`Johnson 1985` [15], p. 13). -/
  K_cone : ℝ → ℝ
  d0_cone : ℝ → ℝ → ℝ
  U_rough_cone : ℝ → ℝ → ℝ
  K_cone_eq : ∀ a : ℝ, 0 < a → K_cone a = 2 * E_star * a
  d0_cone_eq : ∀ a t : ℝ, 0 < a → 0 < t → d0_cone a t = (Real.pi / 4) * a * t
  U_rough_cone_eq : ∀ a t : ℝ, 0 < a → 0 < t → U_rough_cone a t = (Real.pi ^ 2 / 48) * E_star * a ^ 3 * t ^ 2

/-- The only analytic input for the Hilbert projection argument.
The parameters make the modulus and its sign available to the energy proofs. -/
structure FractionalSobolevData (E_star : ℝ) (hE : 0 < E_star) where
  /-- Critical inequality on the concrete space, Brasco, Gómez-Castro and Vázquez,
  arXiv:2007.08000, (3.1) and Theorem 3.1, p. 11. For compact support see also
  Di Nezza, Palatucci and Valdinoci, Theorem 6.5. The critical $L^4(\mathbb{R}^2)$
  fractional Sobolev inequality: $\exists C_{\mathrm{DL}} > 0$ such that
  $\|u\|_{L^4(\mathbb{R}^2)}^2 \le C_{\mathrm{DL}}\,[u]_{\dot{H}^{1/2}(\mathbb{R}^2)}^2$. -/
  C_DL : ℝ
  C_DL_pos : 0 < C_DL
  deny_lions_L4 : ∀ u : R2 → ℝ, Measurable u → MemLp u 4 volume →
    (eLpNorm u 4 volume) ^ 2 ≤ ENNReal.ofReal C_DL * gagliardoEnergyENN Set.univ u

/-- Additional capacity and rearrangement hypotheses for Theorem 4(c).
The projection theorems require only the preceding Sobolev estimate. -/
structure FractionalRearrangementRieszData (E_star : ℝ) (hE : 0 < E_star)
    extends FractionalSobolevData E_star hE where
  /-- Exact circular-disk variational stiffness $K_{\mathrm{var}}(D_a) = 2 E^* a$ (`Barber 2003` [17], p. 9). -/
  disk_stiffness : ∀ (x0 : R2) (a : ℝ), 0 < a →
    K_varENN E_star (Metric.ball x0 a) = ENNReal.ofReal (2 * E_star * a)
  /-- Symmetric decreasing rearrangement operator $v \mapsto v^*$ on nonnegative $L^4(\mathbb{R}^2)$ fields
  (`Almgren & Lieb 1989` [32, Thm. 9.2], p. 16): preserves measurability, $L^4$, and level-set
  measures, maps superlevel sets of volume $\ge \pi a^2$ onto the open disk $D_a$, and lowers $U_{\mathrm{el}}$. -/
  rearrange : (R2 → ℝ) → (R2 → ℝ)
  rearrange_measurable : ∀ v : R2 → ℝ, Measurable v → Measurable (rearrange v)
  rearrange_memLp : ∀ v : R2 → ℝ, MemLp v 4 volume → MemLp (rearrange v) 4 volume
  rearrange_ge_one_on_disk : ∀ (v : R2 → ℝ) (Ω : Set R2) (a : ℝ),
    Measurable v → (∀ x, 0 ≤ v x) → (∀ᵐ x ∂(volume.restrict Ω), 1 ≤ v x) →
    0 < a → volume (Metric.ball (0 : R2) a) ≤ volume Ω →
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : R2) a)), 1 ≤ rearrange v x
  almgren_lieb_le : ∀ v : R2 → ℝ, Measurable v → (∀ x, 0 ≤ v x) →
    U_elENN E_star (rearrange v) ≤ U_elENN E_star v
  /-- Frank–Seiringer equality rigidity (`[35, Thm. A.1]`, p. 16): if a nonnegative non-a.e.-zero
  field $v \in L^4(\mathbb{R}^2)$ with $U_{\mathrm{el}}[v] < \infty$ satisfies
  $U_{\mathrm{el}}[v^*] = U_{\mathrm{el}}[v]$, then $v$ agrees a.e. with a translate of $v^*$. -/
  frank_seiringer_rigidity : ∀ v : R2 → ℝ, Measurable v → MemLp v 4 volume →
    (∀ x, 0 ≤ v x) → (¬ (v =ᵐ[volume] 0)) → U_elENN E_star v < ⊤ →
    U_elENN E_star (rearrange v) = U_elENN E_star v →
    ∃ x0 : R2, v =ᵐ[volume] (fun x => rearrange v (x - x0))

/-- Scalar compliance symbol with the stated bounds and symmetries.
No tensor reconstruction or kernel inversion is included. -/
structure BarnettLotheAnisoData where
  /-- Anisotropic normal-to-normal surface compliance symbol $\gamma(\mathbf{q}) = [\mathbf{L}(\hat{\mathbf{q}})^{-1}]_{33}$. -/
  γ : R2 → ℝ
  /-- Positive upper bound $\gamma_{\max} = \max_{\hat{\mathbf{q}} \in S^1} \gamma(\hat{\mathbf{q}}) > 0$. -/
  γ_max : ℝ
  γ_max_pos : 0 < γ_max
  γ_pos : ∀ q : R2, 0 < γ q
  γ_le : ∀ q : R2, γ q ≤ γ_max
  γ_even : ∀ q : R2, γ (-q) = γ q
  γ_hom0 : ∀ (lam : ℝ), 0 < lam → ∀ q : R2, γ (lam • q) = γ q

end AdhesionContactLaw
