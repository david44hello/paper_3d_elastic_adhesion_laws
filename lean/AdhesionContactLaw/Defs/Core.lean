module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open MeasureTheory Set

namespace AdhesionContactLaw

/-- Two-dimensional Euclidean interface plane $\mathbb{R}^2$. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Spatial dilation $u_\lambda(\mathbf{x}) = u(\lambda \mathbf{x})$ on $\mathbb{R}^2$. -/
def dilate (lam : ℝ) (u : R2 → ℝ) : R2 → ℝ :=
  fun x => u (lam • x)

/-- Spatial translation $u_{\mathbf{a}}(\mathbf{x}) = u(\mathbf{x} + \mathbf{a})$ on $\mathbb{R}^2$. -/
def translate (a : R2) (u : R2 → ℝ) : R2 → ℝ :=
  fun x => u (x + a)

/-- Exact 2D Fourier transform
$\hat{u}(\mathbf{q}) = \int_{\mathbb{R}^2} e^{-i \mathbf{q}\cdot\mathbf{x}} u(\mathbf{x})\,d\mathbf{x}$. -/
noncomputable def fourierTransform2D (u : R2 → ℝ) (q : R2) : ℂ :=
  ∫ x : R2, Complex.exp (-Complex.I * ((inner ℝ q x : ℝ) : ℂ)) * (u x : ℂ)

/-- Fourier-space dilation $\widehat{u_\lambda}(\mathbf{q}) = \lambda^{-2} \hat{u}(\mathbf{q}/\lambda)$. -/
noncomputable def fourierDilate (lam : ℝ) (u_hat : R2 → ℂ) : R2 → ℂ :=
  fun q => (((lam ^ 2 : ℝ) : ℂ)⁻¹) * u_hat (lam⁻¹ • q)

/-- Fourier-space translation $\widehat{u_{\mathbf{a}}}(\mathbf{q}) = e^{i \mathbf{q}\cdot\mathbf{a}} \hat{u}(\mathbf{q})$. -/
noncomputable def fourierTranslate (a : R2) (u_hat : R2 → ℂ) : R2 → ℂ :=
  fun q => Complex.exp (Complex.I * ((inner ℝ q a : ℝ) : ℂ)) * u_hat q

/-- The Gagliardo–Slobodeckij squared seminorm
$[u]_{H^{1/2}(\Omega)}^2 = \iint_{\Omega \times \Omega} \frac{|u(\mathbf{x}) - u(\mathbf{y})|^2}{\|\mathbf{x} - \mathbf{y}\|^3}\,d\mathbf{x}\,d\mathbf{y}$
in `ENNReal` (extended nonnegative reals, avoiding any silent zero default when divergent). -/
noncomputable def gagliardoEnergyENN (Ω : Set R2) (u : R2 → ℝ) : ENNReal :=
  ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ 3)

/-- Intrinsic Gagliardo–Slobodeckij roughness energy $U_{\mathrm{Gag}}(\Omega; h)$ in `ENNReal`:
$\frac{E^*}{16\pi} \iint_{\Omega \times \Omega} \frac{|h(\mathbf{x}) - h(\mathbf{y})|^2}{\|\mathbf{x} - \mathbf{y}\|^3}\,d\mathbf{x}\,d\mathbf{y}$. -/
noncomputable def U_gagENN (E_star : ℝ) (Ω : Set R2) (h : R2 → ℝ) : ENNReal :=
  ENNReal.ofReal (E_star / (16 * Real.pi)) * gagliardoEnergyENN Ω h

/-- Real-valued Gagliardo–Slobodeckij energy $U_{\mathrm{Gag}}(\Omega; h)$ (meaningful when finite). -/
noncomputable def U_gag (E_star : ℝ) (Ω : Set R2) (h : R2 → ℝ) : ℝ :=
  (U_gagENN E_star Ω h).toReal

/-- Exact 3D half-space elastic strain energy $U_{\mathrm{el}}[u]$ in real space via the
Gagliardo–Slobodeckij representation $\frac{E^*}{16\pi}\iint_{\mathbb{R}^2\times\mathbb{R}^2}
\frac{|u(\mathbf{x})-u(\mathbf{y})|^2}{\|\mathbf{x}-\mathbf{y}\|^3}\,d\mathbf{x}\,d\mathbf{y}$. -/
noncomputable def U_el (E_star : ℝ) (u : R2 → ℝ) : ℝ :=
  U_gag E_star Set.univ u

/-- Exact 3D half-space elastic strain energy in `ENNReal`. -/
noncomputable def U_elENN (E_star : ℝ) (u : R2 → ℝ) : ENNReal :=
  U_gagENN E_star Set.univ u

/-- Real-space $\dot{H}^{1/2}(\mathbb{R}^2)$ elastic bilinear form
$B_{\mathrm{el}}(u, v) = \frac{E^*}{2}\langle u, v \rangle_{\dot{H}^{1/2}}
= \frac{E^*}{8\pi} \iint_{\mathbb{R}^2\times\mathbb{R}^2} \frac{(u(\mathbf{x})-u(\mathbf{y}))(v(\mathbf{x})-v(\mathbf{y}))}{\|\mathbf{x}-\mathbf{y}\|^3}\,d\mathbf{x}\,d\mathbf{y}$. -/
noncomputable def B_el (E_star : ℝ) (u v : R2 → ℝ) : ℝ :=
  (E_star / (8 * Real.pi)) *
    ∫ x : R2, ∫ y : R2, ((u x - u y) * (v x - v y)) / ‖x - y‖ ^ 3

/-- Interfacial cohesive potential energy $\Phi[u; h, d] = \int_{\mathbb{R}^2} \phi(u(\mathbf{x}) + h(\mathbf{x}) - d)\,d\mathbf{x}$. -/
noncomputable def Phi_cohesive (φ : ℝ → ℝ) (u h : R2 → ℝ) (d : ℝ) : ℝ :=
  ∫ x : R2, φ (u x + h x - d)

/-- Total interfacial binding energy $U_{\mathrm{adh}}[u; h, d] = -\int_{\mathbb{R}^2} \phi(u(\mathbf{x}) + h(\mathbf{x}) - d)\,d\mathbf{x}$. -/
noncomputable def U_adh (φ : ℝ → ℝ) (u h : R2 → ℝ) (d : ℝ) : ℝ :=
  -(Phi_cohesive φ u h d)

/-- Total potential energy $\Pi[u; d] = U_{\mathrm{el}}[u] + \int_{\mathbb{R}^2} \phi(u(\mathbf{x}) + h(\mathbf{x}) - d)\,d\mathbf{x}$. -/
noncomputable def Pi_total (E_star : ℝ) (φ : ℝ → ℝ) (u h : R2 → ℝ) (d : ℝ) : ℝ :=
  U_el E_star u + Phi_cohesive φ u h d

/-- Variational zero-load roughness conformation energy in `ENNReal`:
$U_{\mathrm{rough}}(\Omega; h) = \inf_{d \in \mathbb{R}} \inf \{U_{\mathrm{el}}[v] : v \text{ measurable},\, v = d - h \text{ a.e. on } \Omega\}$. -/
noncomputable def U_roughENN (E_star : ℝ) (Ω : Set R2) (h : R2 → ℝ) : ENNReal :=
  ⨅ (d : ℝ) (v : R2 → ℝ) (_ : Measurable v) (_ : ∀ᵐ x ∂(volume.restrict Ω), v x = d - h x),
    U_elENN E_star v

/-- Variational flat-punch contact stiffness in `ENNReal` over measurable $L^4(\mathbb{R}^2)$ fields
(matching $\dot{H}^{1/2}(\mathbb{R}^2) \hookrightarrow L^4(\mathbb{R}^2)$ and excluding nonzero constants):
$K(\Omega) = 2 \inf \{U_{\mathrm{el}}[v] : v \in L^4(\mathbb{R}^2) \text{ measurable},\, v \ge 1 \text{ a.e. on } \Omega\}$. -/
noncomputable def K_varENN (E_star : ℝ) (Ω : Set R2) : ENNReal :=
  2 * ⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
    (_ : ∀ᵐ x ∂(volume.restrict Ω), 1 ≤ v x), U_elENN E_star v

/-- Variational Signorini obstacle minimum energy in `ENNReal` under rescaled indenter
$h_\lambda(\mathbf{x}) = h(\mathbf{x}/\lambda)$ over measurable $L^4(\mathbb{R}^2)$ fields
(excluding nonzero constants). -/
noncomputable def E_signoriniENN (E_star d : ℝ) (h : R2 → ℝ) (lam : ℝ) : ENNReal :=
  ⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
    (_ : ∀ x : R2, d - h (lam⁻¹ • x) ≤ v x), U_elENN E_star v

/-- Variational Signorini obstacle minimum energy under rescaled indenter $h_\lambda(\mathbf{x}) = h(\mathbf{x}/\lambda)$
over measurable $L^4(\mathbb{R}^2)$ fields (excluding nonzero constants):
$E_{\mathrm{Sig}}(\lambda) = \inf \{ U_{\mathrm{el}}[v] : v \in L^4(\mathbb{R}^2) \text{ measurable},\, v(\mathbf{x}) \ge d - h(\mathbf{x}/\lambda)\ \forall \mathbf{x} \}$. -/
noncomputable def E_signorini (E_star d : ℝ) (h : R2 → ℝ) (lam : ℝ) : ℝ :=
  (E_signoriniENN E_star d h lam).toReal

/-- Variational JKR Dirichlet minimum energy in `ENNReal` under simultaneous domain and profile scaling
$(\lambda\Omega, h_\lambda)$ over measurable $L^4(\mathbb{R}^2)$ fields (excluding nonzero constants). -/
noncomputable def E_jkrENN (E_star d : ℝ) (Ω : Set R2) (h : R2 → ℝ) (lam : ℝ) : ENNReal :=
  ⨅ (v : R2 → ℝ) (_ : Measurable v) (_ : MemLp v 4 volume)
    (_ : ∀ x : R2, lam⁻¹ • x ∈ Ω → v x = d - h (lam⁻¹ • x)), U_elENN E_star v

/-- Variational JKR Dirichlet minimum energy under simultaneous domain and profile scaling
$(\lambda\Omega, h_\lambda)$ over measurable $L^4(\mathbb{R}^2)$ fields (excluding nonzero constants):
$E_{\mathrm{JKR}}(\lambda) = \inf \{ U_{\mathrm{el}}[v] : v \in L^4(\mathbb{R}^2) \text{ measurable},\, v(\mathbf{x}) = d - h(\mathbf{x}/\lambda)\ \forall \mathbf{x} \in \lambda\Omega \}$. -/
noncomputable def E_jkr (E_star d : ℝ) (Ω : Set R2) (h : R2 → ℝ) (lam : ℝ) : ℝ :=
  (E_jkrENN E_star d Ω h lam).toReal

/-- Global radial-dilation energy-balance scale $F_{\mathrm{EB}}(\Omega) = \sqrt{4 w K A}$. -/
noncomputable def F_EB (w K A : ℝ) : ℝ :=
  Real.sqrt (4 * w * K * A)

/-- Kendall's circular flat-punch pull-off force $F_{\mathrm{Kendall}}(a) = \sqrt{8\pi E^* w a^3}$. -/
noncomputable def F_Kendall (E_star w a : ℝ) : ℝ :=
  Real.sqrt (8 * Real.pi * E_star * w * a ^ 3)

/-- Patch-wise JKR roughness scale $S_\alpha(\Omega) = \sqrt{2(1 + 2\alpha) K U_{\mathrm{rough}}}$. -/
noncomputable def S_alpha (α K U_rough : ℝ) : ℝ :=
  Real.sqrt (2 * (1 + 2 * α) * K * U_rough)

/-- Patch-wise JKR pull-off ceiling
$\mathcal{B}_\alpha(\Omega; h) = \frac{2 w K A}{\alpha K d_0 + \sqrt{2(1+2\alpha) K U_{\mathrm{rough}}}}$. -/
noncomputable def B_alpha (w α K A d0 U_rough : ℝ) : ℝ :=
  (2 * w * K * A) / (α * K * d0 + S_alpha α K U_rough)

/-- Complete elliptic integral of the first kind
$K(m) = \int_0^{\pi/2} (1 - m \sin^2 \theta)^{-1/2}\,d\theta$. -/
noncomputable def ellipticK (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹

/-- Complete elliptic integral of the second kind
$E(m) = \int_0^{\pi/2} (1 - m \sin^2 \theta)^{1/2}\,d\theta$. -/
noncomputable def ellipticE (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - m * Real.sin θ ^ 2)

/-- Elliptical quadratic-form angular integral
$M_j(m) = \int_0^{2\pi} \frac{\cos^j(2\theta)}{\sqrt{1 - m\cos^2\theta}}\,d\theta$. -/
noncomputable def M_int (j : ℕ) (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * θ)) ^ j / Real.sqrt (1 - m * Real.cos θ ^ 2)

/-- Closed-form complete-elliptic-integral entry $M_0(m) = 4 K(m)$. -/
noncomputable def M0_closed (m : ℝ) : ℝ :=
  4 * ellipticK m

/-- Closed-form complete-elliptic-integral entry $M_1(m) = \frac{4}{m}((2-m)K(m) - 2E(m))$ (with limit $0$ at $m=0$). -/
noncomputable def M1_closed (m : ℝ) : ℝ :=
  if m = 0 then 0 else (4 / m) * ((2 - m) * ellipticK m - 2 * ellipticE m)

/-- Closed-form complete-elliptic-integral entry
$M_2(m) = \frac{4}{3m^2}((8-8m+3m^2)K(m) - 4(2-m)E(m))$ (with limit $\pi$ at $m=0$). -/
noncomputable def M2_closed (m : ℝ) : ℝ :=
  if m = 0 then Real.pi
  else (4 / (3 * m ^ 2)) * ((8 - 8 * m + 3 * m ^ 2) * ellipticK m - 4 * (2 - m) * ellipticE m)

/-- Exact closed-form $2\times 2$ quadratic form $\boldsymbol{\kappa}^\top \mathbf{M}(m)^{-1} \boldsymbol{\kappa}$
for elliptical JKR contact. -/
noncomputable def ellipQuadForm (m k1 k2 : ℝ) : ℝ :=
  let m0 := M0_closed m
  let m1 := M1_closed m
  let m2 := M2_closed m
  (m2 * k1 ^ 2 - 2 * m1 * k1 * k2 + m0 * k2 ^ 2) / (m0 * m2 - m1 ^ 2)

/-- Exact closed-form elliptical JKR pull-off ceiling $\mathcal{B}_2(g; R_1, R_2)$ from Theorem 3(b). -/
noncomputable def B2_ellipsoid (w r1 r2 g : ℝ) : ℝ :=
  let m := 1 - g ^ 2
  let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
  let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
  let K_unit := Real.pi / ellipticK m
  let A_unit := Real.pi * g
  let d0_unit := (1 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹)
  let U_unit := (8 * Real.pi / 45) * ellipQuadForm m k1 k2
  B_alpha w 2 K_unit A_unit d0_unit U_unit

/-- Axisymmetric Boussinesq ring kernel between radii $0 < r_{\min} < r_{\max}$:
$G_{\mathrm{axi}}(r_{\min}, r_{\max}) = \frac{2}{\pi^2 r_{\max}} K(r_{\min}^2 / r_{\max}^2)$. -/
noncomputable def G_axi (r_min r_max : ℝ) : ℝ :=
  (2 / (Real.pi ^ 2 * r_max)) * ellipticK (r_min ^ 2 / r_max ^ 2)

/-- Symmetric axisymmetric Boussinesq ring kernel in `ENNReal` (set to `⊤` on the diagonal
$r_1 = r_2$, matching the logarithmic self-energy singularity, and `0` outside $(0,\infty)^2$). -/
noncomputable def G_axiENN (r1 r2 : ℝ) : ENNReal :=
  if r1 = r2 then ⊤
  else if 0 < min r1 r2 then ENNReal.ofReal (G_axi (min r1 r2) (max r1 r2))
  else 0

/-- Axisymmetric electrostatic ring energy $\iint G_{\mathrm{axi}}(r_1, r_2)\,d\mu(r_1)\,d\mu(r_2)$
of a radial charge measure $\mu$ on $\mathbb{R}$. -/
noncomputable def ringEnergyENN (μ : Measure ℝ) : ENNReal :=
  ∫⁻ r1, ∫⁻ r2, G_axiENN r1 r2 ∂μ ∂μ

/-- Variational inverse annular stiffness
$E^* / K(\Omega_{b,a}) = \inf_{\mu} \iint G_{\mathrm{axi}}(r_1, r_2)\,d\mu(r_1)\,d\mu(r_2)$
over all unit-mass (probability) radial charge measures supported on $[b, a]$. -/
noncomputable def K_ringInvENN (b a : ℝ) : ENNReal :=
  ⨅ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Icc b a)ᶜ = 0),
    ringEnergyENN μ

/-- Exact variational annular flat-punch stiffness $K(\Omega_{b,a}) = E^* / K_{\mathrm{ringInv}}(b, a)$
from axisymmetric Newtonian ring capacity on $[b, a]$. -/
noncomputable def K_ring (E_star b a : ℝ) : ℝ :=
  E_star / (K_ringInvENN b a).toReal

/-- Area-normalized annular stiffness $\tilde{K}(\rho) = K(\Omega_{\rho(1-\rho^2)^{-1/2},\,(1-\rho^2)^{-1/2}})$
at fixed annulus area $\pi(a^2 - b^2) = \pi$ and hole ratio $\rho = b/a \in (0, 1)$. -/
noncomputable def K_tilde_ring (E_star ρ : ℝ) : ℝ :=
  K_ring E_star (ρ * (1 - ρ ^ 2) ^ (-(1 / 2 : ℝ))) ((1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)))

/-- Lebesgue-density core $E_\delta = \{\mathbf{x} \in \Omega : |B_r(\mathbf{x})\cap\Omega| \ge \frac{1}{2}\pi r^2\ \forall 0 < r \le \delta\}$. -/
def densityCore (Ω : Set R2) (δ : ℝ) : Set R2 :=
  {x ∈ Ω | ∀ r : ℝ, 0 < r → r ≤ δ → ENNReal.ofReal ((1 / 2) * Real.pi * r ^ 2) ≤ volume (Metric.ball x r ∩ Ω)}

/-- Dyadic scale $r_k = 2^{-k} \delta$. -/
noncomputable def dyadicRadius (δ : ℝ) (k : ℕ) : ℝ :=
  δ * ((2 : ℝ) ^ k)⁻¹

/-- Dyadic annulus $A_k(\mathbf{x}) = B_{r_k}(\mathbf{x}) \setminus B_{r_{k+1}}(\mathbf{x})$. -/
noncomputable def dyadicAnnulus (x : R2) (δ : ℝ) (k : ℕ) : Set R2 :=
  Metric.ball x (dyadicRadius δ k) \ Metric.ball x (dyadicRadius δ (k + 1))

/-- Anisotropic 21-constant half-space Fourier strain energy
$U_{\mathrm{el}}^{\mathrm{aniso}}[u] = \frac{1}{2}\int_{\mathbb{R}^2} \frac{d^2\mathbf{q}}{(2\pi)^2} \frac{\|\mathbf{q}\|}{\gamma(\mathbf{q})} |\hat{u}(\mathbf{q})|^2$. -/
noncomputable def U_el_aniso (γ : R2 → ℝ) (u_hat : R2 → ℂ) : ℝ :=
  (1 / 2) * ∫ q : R2, (1 / (2 * Real.pi) ^ 2) * (‖q‖ / γ q) * ‖u_hat q‖ ^ 2

/-- Isotropic half-space Fourier strain energy
$U_{\mathrm{el}}^{\mathrm{four}}[u] = \frac{E^*}{4}\int_{\mathbb{R}^2} \frac{d^2\mathbf{q}}{(2\pi)^2} \|\mathbf{q}\| |\hat{u}(\mathbf{q})|^2$. -/
noncomputable def U_el_fourier (E_star : ℝ) (u_hat : R2 → ℂ) : ℝ :=
  (E_star / 4) * ∫ q : R2, (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖u_hat q‖ ^ 2

/-- Isotropic finite-thickness elastic layer Fourier strain energy
$U_{\mathrm{el}}^{(H)}[u] = \frac{E^*}{4}\int_{\mathbb{R}^2} \frac{d^2\mathbf{q}}{(2\pi)^2} \|\mathbf{q}\|\,\Phi(\|\mathbf{q}\| H)\,|\hat{u}(\mathbf{q})|^2$. -/
noncomputable def U_el_layer (E_star : ℝ) (Φ : ℝ → ℝ) (H : ℝ) (u_hat : R2 → ℂ) : ℝ :=
  (E_star / 4) * ∫ q : R2, (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * H) * ‖u_hat q‖ ^ 2

/-- Frictionless rigidly backed isotropic elastic layer Fourier stiffness multiplier
$\Phi_{\mathrm{fric}}(\xi) = \frac{\sinh(2\xi) + 2\xi}{2\sinh^2\xi}$. -/
noncomputable def Phi_fric (ξ : ℝ) : ℝ :=
  (Real.sinh (2 * ξ) + 2 * ξ) / (2 * Real.sinh ξ ^ 2)

/-- Bonded (clamped) rigidly backed isotropic elastic layer Fourier stiffness multiplier
$\Phi_{\mathrm{bond}}(\kappa, \xi) = \frac{\kappa\cosh(2\xi) + 2\xi^2 + \frac{1}{2}(\kappa^2 + 1)}{\kappa\sinh(2\xi) - 2\xi}$. -/
noncomputable def Phi_bond (κ ξ : ℝ) : ℝ :=
  (κ * Real.cosh (2 * ξ) + 2 * ξ ^ 2 + (κ ^ 2 + 1) / 2) / (κ * Real.sinh (2 * ξ) - 2 * ξ)

/-- Ellipsoidal indenter profile $h(x, y) = \frac{x^2}{2 R_1} + \frac{y^2}{2 R_2}$. -/
noncomputable def ellipsoidProfile (r1 r2 : ℝ) (x : R2) : ℝ :=
  (x 0) ^ 2 / (2 * r1) + (x 1) ^ 2 / (2 * r2)

/-- Positive-projection area $A_+(\Omega; \mathbf{x}_0) = \frac{1}{2} \int_{\partial\Omega} ((\mathbf{x} - \mathbf{x}_0)\cdot\hat{\mathbf{n}}(s))_+\,ds$
parameterized over a boundary measure space $(B, \mu_{\partial\Omega})$ with position `pos` and outward unit normal `normal`. -/
noncomputable def A_plus {B : Type*} [MeasurableSpace B] (μB : Measure B)
    (pos normal : B → R2) (x0 : R2) : ℝ :=
  (1 / 2) * ∫ s : B, max (inner ℝ (pos s - x0) (normal s)) 0 ∂μB

/-- Dilation-subcriticality deficit
$D_{\mathrm{dil}}(\Omega) = 2 w A - \int_{\partial\Omega} G_{\mathrm{loc}}(s)\,(\mathbf{x}\cdot\hat{\mathbf{n}}(s))\,ds$. -/
noncomputable def D_dil {B : Type*} [MeasurableSpace B] (μB : Measure B)
    (pos normal : B → R2) (G_loc : B → ℝ) (w A : ℝ) : ℝ :=
  2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB

/-- Spectral moment $m_k(\mu) = \int_0^\infty q^k\,d\mu(q)$ for a nonnegative wavenumber measure $\mu$ on $[0, \infty)$. -/
noncomputable def spectralMoment (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ q : ℝ, q ^ k ∂μ

/-- Periodic cell $\mathbb{T}_L^2 = [0, L]^2 \subset \mathbb{R}^2$. -/
def torusCell (L : ℝ) : Set R2 :=
  {x : R2 | x 0 ∈ Set.Icc (0 : ℝ) L ∧ x 1 ∈ Set.Icc (0 : ℝ) L}

/-- Discrete 2D Fourier coefficient on the periodic cell $\mathbb{T}_L^2 = [0, L]^2$ at wavevector
$\mathbf{q}_{\mathbf{m}} = (2\pi/L)\mathbf{m}$ ($\mathbf{m} \in \mathbb{Z}^2$):
$\hat{u}_L(\mathbf{m}) = \frac{1}{L^2}\int_{[0,L]^2} u(\mathbf{x})\,e^{-i\frac{2\pi}{L}\mathbf{m}\cdot\mathbf{x}}\,d^2\mathbf{x}$. -/
noncomputable def fourierCoeffTorus (L : ℝ) (u : R2 → ℝ) (m : ℤ × ℤ) : ℂ :=
  (((L ^ 2 : ℝ) : ℂ)⁻¹) *
    ∫ x in torusCell L,
      Complex.exp (-Complex.I * (((2 * Real.pi / L) * ((m.1 : ℝ) * x 0 + (m.2 : ℝ) * x 1) : ℝ) : ℂ)) *
        (u x : ℂ)

/-- Periodic-cell elastic strain energy on $\mathbb{T}_L^2 = [0, L]^2$ (Theorem 1d):
$U_{\mathrm{el},L}[u] = \frac{E^*}{4} L^2 \sum_{\mathbf{m}\in\mathbb{Z}^2} \left\|\frac{2\pi}{L}\mathbf{m}\right\| |\hat{u}_L(\mathbf{m})|^2$. -/
noncomputable def U_el_torus (E_star L : ℝ) (u : R2 → ℝ) : ℝ :=
  (E_star / 4) * L ^ 2 *
    ∑' m : ℤ × ℤ,
      Real.sqrt (((2 * Real.pi / L) * (m.1 : ℝ)) ^ 2 + ((2 * Real.pi / L) * (m.2 : ℝ)) ^ 2) *
        ‖fourierCoeffTorus L u m‖ ^ 2

/-- Periodic-cell cohesive energy on $\mathbb{T}_L^2 = [0, L]^2$ with scaled topography
$h_L(\mathbf{x}) = \tilde{h}(\mathbf{x}/L)$:
$\Phi_L[u] = \int_{[0,L]^2} \phi(u(\mathbf{x}) + \tilde{h}(\mathbf{x}/L) - d)\,d^2\mathbf{x}$. -/
noncomputable def Phi_torus (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d L : ℝ) (u : R2 → ℝ) : ℝ :=
  ∫ x in torusCell L, φ (u x + h_tilde (L⁻¹ • x) - d)

/-- Periodic-cell binding energy $U_{\mathrm{adh},L}[u] = -\Phi_L[u]$. -/
noncomputable def U_adh_torus (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d L : ℝ) (u : R2 → ℝ) : ℝ :=
  -(Phi_torus φ h_tilde d L u)

/-- Total periodic-cell potential energy $\Pi_L[u; d] = U_{\mathrm{el},L}[u] + \Phi_L[u]$ on $\mathbb{T}_L^2$. -/
noncomputable def Pi_torus (E_star : ℝ) (φ : ℝ → ℝ) (h_tilde : R2 → ℝ) (d L : ℝ) (u : R2 → ℝ) : ℝ :=
  U_el_torus E_star L u + Phi_torus φ h_tilde d L u

/-- Spherical Bessel function of order 2:
$j_2(\rho) = \left(\frac{3}{\rho^3} - \frac{1}{\rho}\right)\sin\rho - \frac{3}{\rho^2}\cos\rho$
(with removable singularity $j_2(0) = 0$). -/
noncomputable def sphericalBesselJ2 (ρ : ℝ) : ℝ :=
  if ρ = 0 then 0 else (3 / ρ ^ 3 - 1 / ρ) * Real.sin ρ - (3 / ρ ^ 2) * Real.cos ρ

/-- Galin radial pressure mode on the unit disk $D_1 = \{X^2 + Y^2 < 1\}$:
$\mu_+(X, Y) = (X^2 + Y^2 - \frac{2}{3})(1 - X^2 - Y^2)^{-1/2}$. -/
noncomputable def galinMuPlus (x : R2) : ℝ :=
  if x 0 ^ 2 + x 1 ^ 2 < 1 then
    (x 0 ^ 2 + x 1 ^ 2 - 2 / 3) / Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2))
  else 0

/-- Galin quadrupolar pressure mode on the unit disk $D_1 = \{X^2 + Y^2 < 1\}$:
$\mu_-(X, Y) = (X^2 - Y^2)(1 - X^2 - Y^2)^{-1/2}$. -/
noncomputable def galinMuMinus (x : R2) : ℝ :=
  if x 0 ^ 2 + x 1 ^ 2 < 1 then
    (x 0 ^ 2 - x 1 ^ 2) / Real.sqrt (1 - (x 0 ^ 2 + x 1 ^ 2))
  else 0

/-- Galin zero-mean quadratic pressure field on the ellipse $\Omega_{a,b} = \{x^2/a^2 + y^2/b^2 < 1\}$
parameterized by $\tilde{\mathbf{c}} = (c_1, c_2) = (\frac{1}{3} c_+, c_-)$:
$p_0(x, y) = \frac{1}{a b}\big(3 c_1\,\mu_+(x/a, y/b) + c_2\,\mu_-(x/a, y/b)\big)$. -/
noncomputable def galinPressure (a b c1 c2 : ℝ) (x : R2) : ℝ :=
  (1 / (a * b)) *
    ((3 * c1) * galinMuPlus (WithLp.toLp 2 ![x 0 / a, x 1 / b]) +
      c2 * galinMuMinus (WithLp.toLp 2 ![x 0 / a, x 1 / b]))

end AdhesionContactLaw
