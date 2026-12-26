<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Eighteen standalone formalizations covering parts of all six main theorems and both corollaries of version 1 of the paper are proved directly from Mathlib with zero `sorry`, zero custom Lean axioms, and zero assumed own-paper steps (`A: 0, B: 0`).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proof compiles in Lean 4's kernel with no `sorry` and only the standard axioms | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d_elastic_adhesion_laws/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization — Six Exact 3D Laws Break the 50-Year Smooth-Shape Barrier in Elastic Adhesion

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d_elastic_adhesion_laws).

This formalization contains 18 compared declarations in `AdhesionContactLaw/Paper/Statements.lean`, matched 1-to-1 in `RegistryChallenge.lean`, `comparator.json`, and `CLAIM_MAP.tsv`. All 18 compared declarations are proved using only Lean's three standard axioms, with zero `sorry`, zero custom `axiom` declarations, zero untied free variables, and zero assumed own-paper intermediate steps (`A: 0, B: 0`). Additional conditional PDE/algebraic helper lemmas (e.g. for `1(b)`, `1(c)`, `2(a)`, `2(b)`, `2(d)`, `3(a)`, and conditional strict `4(c)`) remain proved in the library modules `AdhesionContactLaw/Proofs/*.lean` and are not listed in `RegistryChallenge.lean` or `comparator.json`.

## What Is Proved (18 Compared Declarations)

- **Theorem 1 (`thm_1a_cohesive_virial`, `thm_1a_horizontal_balance`, `thm_1b_signorini_scaling`, `thm_1c_jkr_scaling`, `thm_1d_periodic_virial`):**
  - `1(a)` cohesive Pohozaev–Virial identity, horizontal force balance, and origin-shift invariance on $\mathbb{R}^2$, proved from real-space Gagliardo dilation/translation scaling, `L¹`-dominated differentiation under the integral sign (Dominated Convergence), and either local minimality (`IsLocalMin`) or dilation/translation stationarity (`HasDerivAt ... 0`), with $p = -\phi'(u+h-d)$.
  - `1(b)` & `1(c)` exact linear $\lambda$-homogeneity of the measurable-$L^4(\mathbb{R}^2)$ variational functionals `E_signoriniENN`, `E_signorini`, and `E_jkr` (zero hypotheses beyond $\lambda > 0$).
  - `1(d)` concrete $\mathbb{T}_L^2 = [0, L]^2$ discrete-Fourier and cell-integral scaling (`U_el_torus L = L * U_el_torus 1`, `U_adh_torus L = L^2 * U_adh_torus 1` proved directly on `torusCell L`), concavity of $s \mapsto \Pi^*(1/s)s^2$ on $(0, \infty)$, existence of finite right and left derivatives of $\Pi^*$ at **every** $L > 0$, countability of the non-differentiability set $\{L > 0 : \neg \mathrm{DifferentiableAt}\ \mathbb{R}\ \Pi^*\ L\}$, and one-sided/exact derivative virial brackets for every global minimizer $u_L$.
- **Theorem 2(c) (`thm_2c_annulus_capacity_monotonicity`):**
  - Unconditional proof (zero hypotheses beyond $E^* > 0$) of Step 4 of Theorem 2(c) via the area-preserving outward pushforward $T_\lambda(r) = \sqrt{r^2 + \lambda}$: non-degeneracy $0 < K_{\mathrm{ringInv}}(b, a) < \infty$ for all $0 < b < a$, linear scale homogeneity $K_{\mathrm{ring}}(c b, c a) = c K_{\mathrm{ring}}(b, a)$, exact link $\tilde{K}_{\mathrm{ring}}(\rho) = K_{\mathrm{ring}}(\rho, 1)(1 - \rho^2)^{-1/2}$, **strict monotonicity** `StrictMonoOn (K_tilde_ring E_star) (Set.Ioo 0 1)`, **strict derivative positivity** `HasDerivAt (K_tilde_ring E_star) D ρ → 0 < D`, and exact ring-kernel derivative $\frac{d}{d\lambda}G_{\mathrm{axi}}(\sqrt{r_{\min}^2+\lambda},\sqrt{r_{\max}^2+\lambda})\big|_0 = \frac{E(m)-K(m)}{\pi^2 r_{\max} r_{\min}^2} < 0$.
- **Theorem 3(b) & Corollary 1 (`thm_3b_ellipsoid_ceiling`, `cor_1_conical_jkr`):**
  - `3(b)` complete unconditional proof of Steps 0, 3, 4, 5, and 6 (zero hypotheses beyond $w > 0, 0 < R_2 < R_1$): Step 0 Johnson–Greenwood Jensen dilation-subcriticality inequality $((1 - s) + s\sqrt{g})^4 \le 1 - (1 - g^2)s$ and $G_{\mathrm{loc}}(s)/w \le 1$ (strict on $s \in (0, 1)$ whenever $g < 1$); Step 3 exact Sonine 2D Fourier transforms $\widehat{\mu}_+(\rho\cos\theta, \rho\sin\theta) = -\frac{2\pi}{3} j_2(\rho)$ and $\widehat{\mu}_-(\rho\cos\theta, \rho\sin\theta) = -2\pi\cos(2\theta) j_2(\rho)$; Step 4 exact Weber–Schafheitlin integral $\int_0^\infty j_2(\rho)^2\,d\rho = \frac{\pi}{10}$, exact 2D Fourier elastic energy of Galin's elliptical pressure field $\frac{1}{E^*}\int\frac{d^2\mathbf{k}}{(2\pi)^2}|\widehat{p_0}(\mathbf{k})|^2/\|\mathbf{k}\| = \frac{\pi}{10 E^* a}(M_0 c_1^2 + 2 M_1 c_1 c_2 + M_2 c_2^2)$, and exact elliptic matrix reductions $M_0, M_1, M_2$ with smooth limit $M(0) = \operatorname{diag}(2\pi, \pi)$; Step 5 exact complementary-energy maximization yielding $\frac{8\pi E^* a^5}{45}\boldsymbol{\kappa}^\top \mathbf{M}(m)^{-1}\boldsymbol{\kappa}$; Step 6 $a$- and $E^*$-independence of `B2_ellipsoid`, strict pointwise anisotropy reduction, and uniform strict global ceiling $M < \frac{3}{2}\pi w\sqrt{R_1 R_2}$ over all $g \in (0, 1]$.
  - `Corollary 1` exact conical JKR virial quadratic, global maximum $54 w^2/(\pi E^*\tan^3\theta)$ attained at $a_{\mathrm{opt}} = 18w/(\pi E^*\tan^2\theta)$ with $F_{\mathrm{opt}} = \frac{1}{3}S_1$, and fixed-patch ceiling $B_1 = 4wa/\tan\theta$.
- **Theorem 4 & Corollary 2 (`thm_4a_gagliardo_floor`, `thm_4b_deterministic_destruction`, `thm_4b_stationary_expectation`, `thm_4c_stiffness_subadditivity`, `cor_2_spectral_moment_sandwich`):**
  - `4(a)` real-space Gagliardo–Slobodeckij lower bound $U_{\mathrm{Gag}}(\Omega;h) \le U_{\mathrm{rough}}(\Omega;h)$, full-contact exact equality for measurable $h$ (under the a.e. constraint), effective-work ceiling, exact Landen transformation $(1+t)E(4t/(1+t)^2) = 2E(t^2) - (1-t^2)K(t^2)$, exact elliptic moments $\int_0^1 K = 2$, $\int_0^1 E = \frac{4}{3}$, $\int_0^1 uK = \frac{10}{9}$, and exact sphere Gagliardo integral ratio $U_{\mathrm{Gag}}(D_a)/U_{\mathrm{rough}}(D_a) = \frac{1}{2}$.
  - `4(b)(i)–(ii)` necessary $H^{1/2}$ seminorm bound, full Besicovitch Lebesgue-density convergence $|E_\delta| \to |\Omega|$ as $\delta \to 0^+$ (and positive-measure core for $|\Omega| > 0$), bounded-domain $h \in L^2(\Omega)$ embedding from finite Gagliardo energy, quantitative dyadic-annulus lower bound (2.31), exact $H = 1/2$ and $H < 1/2$ closed forms, divergence of the dyadic sum to $+\infty$, and complete destruction $U_{\mathrm{rough}}(\Omega; h) = \infty$.
  - `4(b)(iii)` Tonelli expectation lower bound with factor $2^{-2H}c_0$ on any sigma-finite measure space for any $H > 0$.
  - `4(c)` unconditional Beurling–Deny lattice contraction, 2-set and $N$-island non-strict capacity subadditivity $K_{\mathrm{var}}(\bigcup_{i=0}^{N-1} E_i) \le \sum_{i=0}^{N-1} K_{\mathrm{var}}(E_i)$, exact linear dilation scaling $K_{\mathrm{var}}(c\Omega) = c K_{\mathrm{var}}(\Omega)$, and strict $L^4(\mathbb{R}^2)$ energy positivity $0 < U_{\mathrm{el}}[v]$ for every nonzero measurable $v \in L^4(\mathbb{R}^2)$ (zero hypotheses beyond $E^* > 0$).
  - `Corollary 2` exact Cauchy–Schwarz and Hölder $(3/2, 3)$ spectral-moment sandwich with the $1/8$ Jacobs–Junge–Pastewka factor.
- **Theorem 5 (`thm_5a_cohesive_envelope`, `thm_5b_rigid_dmt_ellipsoid`, `thm_5b_all_tabor_virial`):**
  - `5(a)` pointwise strength ceiling $F_{\mathrm{pull}} \le \sigma_0 A$, thermodynamic energy ceiling $U_{\mathrm{el}}[u] \le w A$ proved directly from $\Pi_\Omega \le 0$ and $\phi \ge -w$, linked real-space $\dot{H}^{1/2}$ Cauchy–Schwarz bound $|B_{\mathrm{el}}(u, v)| \le \sqrt{2 K U_{\mathrm{el}}[u]}$ (and $\le \sqrt{2 w K A}$ under $\Pi_\Omega \le 0$), plus the equilibrium and Gao–Yao flaw-tolerance crossovers.
  - `5(b)(i)` direct 2D linear-polar change of variables and improper FTC proof of the rigid/DMT ellipsoid pull-off ceiling $2\pi\sqrt{R_1 R_2}(-\phi(-d)) \le 2\pi w\sqrt{R_1 R_2}$ and exact attainment at $-d = g_{\min}$.
  - `5(b)(ii)` all-Tabor cohesive virial balance for all positively $\alpha$-homogeneous indenters $h(\lambda^{-1}\mathbf{y}) = \lambda^{-\alpha} h(\mathbf{y})$ (covering $\alpha \in (0, 1]$ without requiring `fderiv` at $0$, local-minimizer and dilation-stationary branches).
- **Theorem 6 (`thm_6a_anisotropic_halfspace`, `thm_6b_finite_thickness_layer`):**
  - `6(a)` linked real/Fourier scaling via `fourierTransform2D_dilate` (`u_hat := fourierTransform2D u`, zero untied `u_hat`), anisotropic cohesive virial law, and $E^*_{\min} = 2/\gamma_{\max}$ isotropic floor for any positive 0-homogeneous symbol $\gamma \le \gamma_{\max}$.
  - `6(b)` linked real/Fourier signed finite-thickness layer virial law for both `Phi_fric` and `Phi_bond κ` ($\kappa \ge 1$, including incompressible $\kappa = 1$), deriving `AntitoneOn`, uniform relative derivative bounds $|\xi\Phi'_{\mathrm{fric}}(\xi)| \le 2\Phi_{\mathrm{fric}}(\xi)$ and $|\xi\Phi'_{\mathrm{bond}}(\kappa, \xi)| \le (\kappa + 3)\Phi_{\mathrm{bond}}(\kappa, \xi)$, thickness differentiability `HasDerivAt (U_el_layer ...) dU_dH H` via Dominated Convergence, and `dU_dH ≤ 0` internally (zero monotonicity or thickness-differentiability hypotheses), together with unconditional proofs of $\Phi_{\mathrm{fric}}(\xi) > 1$, $\Phi'_{\mathrm{fric}}(\xi) < 0$, $\Phi_{\mathrm{bond}}(\kappa,\xi) > 1$, $\Phi'_{\mathrm{bond}}(\kappa,\xi) < 0$, and the $\kappa = 1$ limit.

## Parts of the Paper Not Formalized in the Compared Suite

- **Sections 3–4:** numerical 3D boundary-element simulations and experimental rough-contact / PDMS–nanodiamond dataset comparisons.
- **Theorem 1(b)–(c) PDE derivatives:** Signorini convex complementary-energy duality, weak-$*$ pressure Radon measure convergence, $\dot{H}^{1/2}$-harmonic extension, and Hadamard–Irwin–Griffith boundary shape derivative (algebraic/ODE helper lemmas live in `Theorem1.lean` outside `RegistryChallenge.lean`).
- **Theorem 1(d):** minimizer attainment and uniqueness-implies-differentiability via compact embedding $H^{1/2}(\mathbb{T}_1^2) \hookrightarrow\hookrightarrow L^2(\mathbb{T}_1^2)$.
- **Theorem 2(a), 2(b), 2(d), 3(a) PDE derivations:** capacitary minimizer existence in $\dot{H}^{1/2}$, Hadamard–Kendall boundary identity from the 3D PDE, fractional Serrin circular-disk rigidity, $2(c)$ Hadamard equivalences and thin-ring asymptotic $\sqrt{\frac{1}{2}\ln(32a/t)}$, $2(d)$ Frostman/Riesz integral cross-talk deficit, and deriving the 3D PDE virial quadratic (variational/algebraic helper lemmas live in `Theorem2.lean`, `Theorem3Algebra.lean`, and `Theorem5.lean` outside `RegistryChallenge.lean`).
- **Theorem 3(b):** classical elliptical potential-theory formulas for $K, d_0$ and Galin's polynomial theorem (the Sonine 2D Fourier transforms, Weber–Schafheitlin integral, Galin Fourier elastic energy, complementary-energy maximization, elliptic matrix reductions, and global strict ceiling are all proved unconditionally).
- **Theorem 4(a) & 4(c):** Fourier $\dot{H}^{1/2} = \text{Gagliardo}$ Plancherel equivalence, quasi-everywhere (Newton capacity) vs. almost-everywhere constraints, capacitary minimizer existence and Riesz-potential strict positivity for strict $N$-island subadditivity (conditional strict $N$-island subadditivity lives in `Theorem4.lean` outside `RegistryChallenge.lean`), and the left-hand Pólya–Szegő isoperimetric disk lower bound $K(\Omega) \ge 2E^*\sqrt{A/\pi}$.
- **Corollary 2 & Theorem 5(a):** proving $U_{\mathrm{el}}^{\mathrm{full}}/A = \frac{E^*}{4}m_1$, weak fractional-Laplacian pairing $F_{\mathrm{pull}} = -\frac{E^*}{2}\langle u, v_\Omega\rangle_{\dot{H}^{1/2}}$, and $\Pi = +wA$ at Kendall's load.
- **Theorem 6:** constructing the 21-constant Barnett–Lothe surface Green's function, deriving $\Phi_{\mathrm{fric}}, \Phi_{\mathrm{bond}}$ from the 3D Navier–Cauchy slab equations, the space $\mathcal{V}_H$ and hydrostatic offset $c = 0$, and general 21-constant anisotropic bonded layers.

## Proof Guide

See `WHAT_TO_READ.md` for module structure, proof overview, concrete non-vacuity witnesses (`AdhesionContactLaw/Proofs/NonVacuity.lean`), and checker details.

## How to Verify

Install Lean `v4.37.1` via [elan](https://github.com/leanprover/elan), then from this `lean/` directory run:

```bash
lake exe cache get && lake build && lake env lean PrintAxioms.lean && lake comparator
```

Expected output: `Build completed successfully`, every theorem in `PrintAxioms.lean` depends only on Lean's three standard axioms, and `lake comparator` ends with `Your solution is okay!`.

## License

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
