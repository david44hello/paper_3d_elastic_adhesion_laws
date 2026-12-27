# Reading the two shape bounds

Theorem numbers follow [version 2 of the paper](https://doi.org/10.5281/zenodo.25679119).
Lean compares two results, Theorems 2(c) and 3(b). Each proves a shape
bound directly and separately connects it to an elastic displacement
problem **given named external results**. These are supplementary
references for the formalization. The comparison covers neither the other
theorems nor the two corollaries.

The comments above the two comparison targets describe their inputs.
Elsewhere, comments summarize the argument and may omit conditions.
Read the full Lean statement below each comment for its hypotheses.

For annuli, the stiffness of the radial model is differentiable at
every hole ratio in (0,1). Its equality with the elastic stiffness
uses the four planar inputs described below. In the radial model
the rim rates are normalized stiffness derivatives.
The outer rim reaches the critical rate first. The onset force exceeds
the energy-balance force `sqrt(4 w K A)` computed with the ring's own
stiffness K and area A. It is strictly below the positive-projection
bound at the centre of the ring.
For ellipses, a nonpositive dilation derivative gives the force ceiling.
The proof derives that sign for local minimizers over scale and for
maximizing Galin pressures whose two signed axis intensities equal
`sqrt(2 E* w)`.

The field implications use the half-order surface energy with measurable
L⁴ fields of finite Gagliardo energy. The annular field result assumes planar equilibrium and capacity
identities for every annulus, potential traces and planar shape derivatives
for the given annulus, and a Coulomb dual norm bound. Under these inputs
the rim rates equal `K_I²/(2 E*)` in the opening convention.
The ellipse uses the inverse half-Laplacian for L^(4/3) loads.
The comparison starts with the surface description. It leaves out the
bulk elasticity reduction and existence of detachment states for the
named physical models. Annular intensities use the displacement opening
convention. Their independent identification by pressure limits is outside
the comparison.

The [source list](README.md#external-results-in-the-two-field-implications)
gives the hypotheses and page references.

## Compared proofs

Read `RegistryChallenge.lean` beside `AdhesionContactLaw/Paper/ShapeBounds.lean`.
The definitions and external hypotheses are in `Defs` under
`AdhesionContactLaw`. All module paths below are relative to that folder.

1. `Proofs/AnnulusCapacity.lean` compares infima by pushing forward trial
   charges. `Proofs/RadialQuantile.lean` couples arbitrary trial charges
   by ordering them on one uniform interval. `Proofs/RadialKernel.lean`
   compares the angular kernel under interpolation and translation.
   `Proofs/RadialVariation.lean` passes both estimates to the infimum.
   `Proofs/RadialDerivative.lean` proves equality of the two one-sided
   derivatives and rescales to unit outer radius. `Proofs/AnnulusRims.lean`
   then recovers the normalized rates and force for every ratio.
   `Proofs/InnerRim.lean` moves a small part of a trial charge into the hole.
   The Thin modules compare increments of weighted kernels and
   pass logarithmic and derivative bounds through the infimum.
2. `Proofs/GalinWork.lean` integrates chords of the disk in both orders
   to compute pressure work and shows attainment of the aspect-ratio
   maximum. `Proofs/SonineWeber.lean` evaluates Fourier cost.
   `Proofs/EllipseCeiling.lean` proves attainment over coefficients,
   differentiates the reduced potential and applies the square identity.
   `Proofs/EllipseEdge.lean` starts at the two prescribed axis intensities.
   `Proofs/EllipseModels.lean` uses variations of a maximizing pressure to
   prove the angular identity. Its other case takes only local minimality
   in the scale variable. The general subcritical implication is separate.
3. For the annular field implication, `Proofs/AngularAverage.lean` evaluates
   the kernel off the diagonal. `Proofs/RadialAverage.lean` and
   `Proofs/PlanarReduction.lean` project an equilibrium to radii and lift trial
   charges. `Proofs/ObstacleCapacity.lean` compares compact tests with almost
   everywhere obstacles. `Proofs/PlanarPairing.lean` varies the equality case
   of the Coulomb bound to recover the weak reaction. `Proofs/AnnularHadamard.lean`
   and `Proofs/AnnularField.lean` recover the opening rates for that field.
4. For the ellipse, `Proofs/GalinChord.lean` through `Proofs/GalinPotential.lean`
   integrate the pressure along chords and then over directions.
   `Proofs/GalinMinimum.lean` solves for both coefficients and compares all
   feasible fields. `Proofs/GalinFlat.lean` and `Proofs/TraceMinimum.lean` prove the
   stiffness and the energy decomposition. `Proofs/EllipseMeasure.lean` permits
   the use of the closed ellipse. `Proofs/EllipsePatch.lean` relates the two
   potentials. `Proofs/EllipsePressure.lean`, `Proofs/EllipseLimit.lean` and
   `Proofs/EllipseReaction.lean` give the pressure moment, normal limit and
   weak reaction. `Proofs/ShapeGeometry.lean` computes the annular area and
   positive projection and proves smoothness of the angular moments.
5. Outside the comparison, `Proofs/EllipseTrace.lean` takes the inward
   limit on a homothetic ray and computes its normal projection.
   `Proofs/ShapeExamples.lean` exhibits a noncircular equal-axis solution
   with principal radii 64 and 1, aspect ratio 1/4 and positive force.
   It also constructs a local scale minimum at positive force for
   every valid scale, aspect ratio and positive pair of radii by
   choosing the work of adhesion.

## Additional results outside the comparison

* `Paper/Cohesive.lean` proves the dilation and directional translation
  identities of 1(a) for a local minimum in the finite-field energy
  topology or for the respective stationary motion. The potential is
  extended measurably, differentiable at admissible gaps. The gaps
  remain admissible almost everywhere on the motion interval. The
  work density and derivative bounds are integrable. The proof derives
  the chain rules and continuity of the motions without differentiating
  the displacement. The pressure is minus the derivative of the potential.
* `Paper/ShapeConsequences.lean` proves the chain of strict inequalities
  and equivalences for any nonnegative onset displacement. Given
  `RieszHalfSpace`, local minimization over both semiaxes implies the
  scale condition in the ellipse result. The radial-model equivalences
  follow because all three inequalities hold. The ellipse result does
  not construct a two-axis minimum.
* `Paper/Signorini.lean` gives both virial identities, horizontal balance
  for a continuously differentiable profile, strict positivity of energy and
  load (`thm_1b_strict_pos`), and the force power law for given contact states
  at positive displacement d and at one (`thm_1b_signorini_complete`). The force
  is total pressure mass. `Proofs/ContactPressure.lean` specifies a finite
  nonnegative pressure of compact support, concentrated on contact, whose weak
  equation holds against all quasi-continuous finite-energy fields. This
  formulation assumes that equation and the critical Sobolev inequality. Each
  such state minimizes the energy. `Proofs/PressureVariation.lean` proves
  `radial_ext_zero_eq_zero` via the radial Mean Value Theorem, deriving
  $g(0) = 0$ from any continuous extension $g$ of $\mathbf{x}\cdot\nabla h$
  by a radial limit. For positive homogeneous profiles,
  `thm_1b_homogeneous_exists` and `thm_6a_homogeneous_pressure`
  construct states at every positive indentation, with positive unit
  load and the stated force exponent. See `Paper/HomogeneousPressure.lean`,
  `Paper/AnisotropicPressure.lean` and `Proofs/ObstacleBall.lean`.
  A ball contains the positive part of the obstacle. A local extension
  gives a competitor. Projecting onto the closed inequality gives a
  positive reaction. The inverse kernel then enforces the constraint
  outside the ball. Testing toward the extension gives coincidence.
  These proofs use `Obstacle.Background` for extension on balls,
  measurable quasi-continuous representatives and representation of a
  positive continuous functional by a finite-energy measure. For the
  latter two facts see [Klimsiak and Rozkosz, §2](https://arxiv.org/pdf/1410.4927#page=2)
  and Fukushima, Oshima and Takeda, *Dirichlet Forms and Symmetric Markov
  Processes*, §§2.1–2.2. The input applies this theory to the extended
  half-order space. Positivity on a ball gives zero on tests supported
  off its closure, hence compact support. The load is total pressure mass.
* `Paper/SharpJKR.lean` and `Proofs/SharpCurve.lean` prove the two-parameter
  scaling pullback $\mathcal{E}(\lambda_1,\lambda_2) = \lambda_1\varphi(\lambda_2/\lambda_1)$,
  construct the Hilbert-space harmonic extension $T_1 = P_{K_\Omega^\perp}$,
  construct the $C^1$ trace-extension curve $w(r)$ directly from
  $h, \mathbf{x}\cdot\nabla h \in H^{1/2}(U)$ (`exists_C1_trace_curve`, using
  the ray identity proved in `Proofs/DistributionalRadial.lean`), differentiate $\varphi(r)$ along $w(r)$
  to obtain $B_{\mathrm{el}}(u_0, w'(1))$, derive the trace identity
  $w'(1)|_\Omega = +\mathbf{x}\cdot\nabla h$ a.e. for both $C^1$ and singular
  profiles, and prove the shifted-origin version (`thm_1c_shifted_origin` and
  `thm_1c_shifted_from_Hhalf_profile`) given the cited fixed-profile Hadamard
  boundary derivative. In both materials the distributional formulation
  uses `ShiftedRadial` and the general local approximation
  `FriedrichsRadial`. See [Ruppenthal, Theorem 3.1](https://www2.math.uni-wuppertal.de/~ruppenth/papers/friedrichs14102009.pdf#page=5).
  Localize on a smooth compact neighborhood inside U and select a
  subsequence with summable errors in L². The sum of their absolute
  values plus the limit gives an integrable majorant there. Lean proves
  integrability on almost every ray and passes the smooth fundamental
  theorem to the limit for each endpoint. Both distributional equations
  use `SmoothPlane` for all finite orders of differentiability.
  `smooth_test_on_ball` constructs a test of positive integral in every
  disk, equal to one at its center.
* `Paper/Periodic.lean` treats the two coercive-wall cases in Theorem 1(d)
  in Mathlib. For a prescribed mean with clearance,
  `thm_1d_prescribed_mean` gives a constant-gap trial, concavity,
  finite one-sided derivatives, a countable exceptional set, attainment
  and differentiability at uniqueness. For a free mean,
  `thm_1d_unconstrained_mean` gives concavity, attainment at the chosen
  scale and differentiability there at uniqueness. It uses a bounded
  measurable profile, decay of the potential at positive infinity and a
  negative trial at that scale. The zero-load result
  `thm_1d_unconstrained_zero_load` takes gap clearance and integrable
  domination. The same file proves the $C^1(\mathbb{T}_1^2) \hookrightarrow H^{1/2}(\mathbb{T}_1^2)$
  embedding (`inHhalfTorus_of_C1`, `thm_1d_prescribed_mean_of_C1`). The
  general virial sandwich without a coercive wall is in `Paper/Statements.lean`.
* `Paper/FlatPunch.lean`, `Proofs/DiskKelvin.lean`, and `Proofs/RadialDecomp.lean`
  prove translation invariance of `K_varENN`, exact linear scaling of
  `flatEnergy` around every origin $x_0$, the Hadamard–Kendall identity for all
  $x_0$, uniform $G_{\mathrm{loc}} \equiv w \implies F_{\mathrm{pull}} = F_{\mathrm{EB}}$,
  the positive-projection ceiling, star-shaped collapse $A_+ = A$, strictly
  star-shaped equality $\implies G_{\mathrm{loc}} \equiv w$ everywhere
  (`thm_2b_flat_punch_complete`), the disk's uniform release and an
  energy drop for concentric rings. The older converse in that module
  assumes radial symmetry under constant release and a Hadamard formula
  with zero area rate.
* `Paper/ExteriorRigidity.lean` proves `thm_2b_uniform_release_disk` and
  `thm_2b_strict_pinned_exterior`. The external symmetry input is
  [Soave and Valdinoci, Theorem 1.1](https://arxiv.org/pdf/1412.5074#page=2)
  for a bounded C² patch with finitely many separated components.
  Its exterior may be disconnected. The common edge derivative is a
  special case of the derivative prescribed on each component.
  In the strict pinned theorem the shape need not be symmetric in advance.
  The boundary law (`PunchBoundaryLaw`) gives half-Hölder regularity, a
  continuous half-order normal derivative, and release proportional to its
  square with a strictly positive proportionality factor `0 < c`;
  accordingly `thm_2b_strict_pinned_exterior` applies strictly to positive
  tensile loads `F_pull > 0` (`d < 0`), excluding the zero-load case
  `F_pull = 0` (`d = 0`), where `0 < F_EB` holds immediately from
  `w, K, A > 0`. The proof uses the weak exterior equation, decay, the
  upper bound one and the common sign of the edge derivatives. This
  argument uses no ring-flow derivative. The strict pinned ceiling uses
  the ordinary dilation Hadamard derivative and the divergence formula.
* `Paper/PatchDecomposition.lean` gives the mean against the equilibrium
  probability, a unique displacement up to null sets, the energy
  decomposition and force as the negative derivative and negative weak
  reaction on any unit test. It uses the critical Sobolev inequality,
  `CoulombDualEstimate`, and `PatchInput`. The latter supplies an
  absolutely continuous equilibrium on the closure with no mass outside
  the patch, the capacity identity and the unit potential's trace and
  norm. `ExtensionInput` uses the half-order
  extension property for Lipschitz domains with bounded boundary
  [Di Nezza, Palatucci and Valdinoci, Theorem 5.4, p. 36](https://arxiv.org/pdf/1104.4345#page=36)
  and the whole-space Sobolev embedding.
* `Paper/CrossTalk.lean` computes the exact interaction sum for at
  least two disjoint measurable islands. It uses `PatchInput` on the
  union and each island and `CoulombDualEstimate`. Strict positivity
  also uses the critical Sobolev inequality. Uniform release on
  disjoint disks is not ruled out by this proof. The separate splitting
  bound in `Paper/Statements.lean` has additional assumptions.
* `Paper/Destruction.lean` and `Proofs/MeasurableEnergy.lean` cover Theorem 4(b).
  `Paper/Destruction.lean` uses the quasi-everywhere trace in
  `Defs/QuasiEnergy.lean` and extended-real work, including infinite
  energy, with finite area sufficing for the necessary condition, closed
  shells, and cutoff-dependent final indices (`shellBound` in
  `Proofs/DyadicCutoff.lean`; no external results). `Proofs/MeasurableEnergy.lean`
  uses `FractionalSobolevData` on a measurable patch of finite positive
  area. Lower semicontinuity on $L^2(\Omega)$ and separability yield
  measurability of `unrestrictedEnergy E Ω (h ω)` for jointly measurable
  data. For `quasiRough` the patch is open, the paths are continuous on
  its closure and `QuasiRepresentativeInput` is given. Under the
  increment bound, `thm_4b_random_measurable` gives the extended-real
  expectation estimate. Its Bochner form also requires almost sure
  finiteness and integrability of the real-valued energy.
* `Proofs/BoundedCapacity.lean` and `Paper/CapacityRigidity.lean` cover
  Theorems 4(c) and 2(d). `Proofs/BoundedCapacity.lean` proves finiteness of
  `K_varENN E Ω` for every bounded set (pure Mathlib), existence of a
  unit-bounded nonnegative capacitary minimizer $0 \le v \le 1$ given
  `FractionalSobolevData`, superlevel rearrangement $v^* \ge 1$ on $D_a$,
  and pointwise inter-disk distance increase under radial center shifts.
  `Paper/CapacityRigidity.lean` restricts `AlmgrenLiebInput` to $0 \le v \le 1$ in
  $L^4$, proves the two-sided stiffness sandwich, strict subadditivity for
  bounded islands, disk rigidity and the $N^{1/4}$ congruent-disks
  ceiling. In `thm_4c_qcap_complete`, equality means zero outer capacity
  outside the closed disk and zero missing area inside the open disk.
  For separated congruent disks, `thm_2d_disk_array_no_uniform_G`
  assumes the radial center-shift derivative exists and proves it is
  positive. The exclusion of uniform release uses the Hadamard formula
  for that derivative and the vanishing normal integral on each circle.
* `outerHalfCap` uses the squared L⁴ norm plus the squared seminorm on
  open neighborhoods. `Proofs/QuasiTrace.lean` bounds this cost by a constant
  times the seminorm cost given the critical Sobolev estimate. For the space and inequality see
  [Brasco, Gómez-Castro and Vázquez, (3.1) and Theorem 3.1](https://arxiv.org/pdf/2007.08000#page=11).

* `Paper/Rigid.lean` derives the ellipsoid coarea identity, integrability
  equivalence and rigid pull-off formula in 5(b) under the potential
  hypotheses on the realized half-line. `Paper/FiniteRange.lean`
  derives the homogeneous balance from admissible gaps, integrable
  potential and derivative bound, positive homogeneity and either
  energy minimality or dilation stationarity. Its 5(a) envelope uses
  `PatchInput`, `CoulombDualEstimate`, an integrable pressure with
  pointwise strength bound, and the weak equilibrium equation against
  smooth compactly supported tests. The energy branch requires an integrable
  face potential bounded below by minus the work of adhesion and
  nonpositive total energy. Pressure and face potential are general,
  with the cohesive law recovered by substitution. `Proofs/WeakTest.lean`
  extends the equation to fields bounded on the face. The input
  `SmoothDensity` uses positive mollifiers and cutoffs between zero and
  one as in [Brasco, Gómez-Castro and Vázquez, proof of Theorem 3.1](https://arxiv.org/pdf/2007.08000#page=12).
  This preserves a global bound. Lean proves the energy limit under
  truncation to remove that global restriction, including for the
  anisotropic pairing. The rigid result includes the ceiling and equality criterion at zero
  displacement field. It does not assert convergence as stiffness grows.
* `Paper/Crossover.lean` proves the two disk radii with the variational
  disk stiffness, the positive total energy at Kendall's load, the factor √2,
  exact equality `disk_projection_ceiling_eq_Kendall` (`projectionCeiling = F_Kendall`
  on a disk), and the unified `thm_5a_complete`. The latter uses
  `RieszHalfSpace`, `CoulombDualEstimate`, `PatchInput`, smooth density,
  weak balance and the tensile strength bound on integrable pressure.
  The fracture estimate takes an integrable potential bounded below by
  minus the work of adhesion and nonpositive total energy.
  `arbitrary_crossover` compares scaled strength and
  projection ceilings on arbitrary geometrically similar punches.
* `Paper/Sphere.lean` integrates the original two-point Gagliardo kernel
  on a disk by the chord method in `Proofs/PlaneChords.lean`,
  `Proofs/ChordMoments.lean` and `Proofs/SphericalKernel.lean`. This calculation needs
  no hypothesis beyond the parameters. The ratio to the almost-everywhere
  minimum uses `RieszHalfSpace`. `Paper/OpenTrace.lean` proves
  `continuous_halfQuasiContinuous` and `thm_4a_full_continuous`.
  Its full-contact equality uses `ModuloConstantsInput`. On an open
  patch with data continuous on the closure, `open_trace_energy` equates
  the two infima given `QuasiRepresentativeInput`. For positive area,
  `thm_4a_coincides_2a` also identifies the minimizing energy of Theorem
  2(a) given the half-order trace hypotheses, `FractionalSobolevData`,
  `CoulombDualEstimate`, `PatchInput` and `ExtensionInput`.
* `Paper/Subcritical.lean` proves Theorem 3(a) and Corollary 1:
  `memLp_and_gagliardo_lt_top_of_homogeneous` derives `MemLp h 2` and
  `gagliardoEnergyENN Ω h < ⊤` automatically for every $\alpha > 0$ homogeneous
  profile in $C^0(\mathbb{R}^2) \cap C^1(\mathbb{R}^2 \setminus \{0\})$ on a
  bounded patch; `thm_3a_homogeneous_complete` combines `thm_3a_by_dilation`
  (virial quadratic, nonnegative square deficit, ceiling, equality criterion)
  with `thm_3a_hadamard_link` (equating $\Delta = 2 w A - \int G_{\mathrm{loc}}(x\cdot\hat{n})$
  and proving $F \le \mathcal{B}_\alpha$ in all three paper regimes);
  `thm_3a_actual_B2_invariance_with_mean` proves scale and modulus invariance
  of $\mathcal{B}_2$ on the actual functionals `K_varENN`, `volume.real`,
  equilibrium capacitary mean $\int h\,d\mu_\lambda = \lambda^2 \int h\,d\mu$,
  and `unrestrictedEnergy`; `thm_3a_invariance_and_sphere` verifies the sphere
  exact values. `cor_1_conical_full` uses `RieszHalfSpace` and the
  nonadhesive `LoveCone` pressure, load and displacement solution in
  [Popov, Heß and Willert, §2.5.2](https://pdf.lib.vntu.edu.ua/books/Springer/2020/2019_Book_HandbookOfContactMechanics.pdf#page=27).
  The logarithmic pressure belongs to L¹ and L⁴ᐟ³. `Proofs/ConeEnergy.lean`
  derives the energy by testing rescaled fields and obtains the full
  trace parabola by adding a flat punch and reversing that shift on
  each competitor.
* **Corollary 2.** `Paper/SpectralDensity.lean` identifies the energy
  per area with the first radial spectral moment times E*/4, in the
  full-contact spectral model. `torus_energy_eq` treats the Fourier
  series, and `cor_2_full_energy` uses the two-dimensional spectral
  measure, with normalization included in that measure.
  `Paper/TorusMoments.lean` gives the sandwich for the periodic
  energy itself and identifies the three mean squares by Parseval
  given the Fourier coefficients of the weak derivatives.

## Anisotropy and finite thickness

For Theorem 6(a)(i), start with [SharpLoad.lean](AdhesionContactLaw/Paper/SharpLoad.lean).
The patch has finite positive area, the compliance is measurable with
positive lower and finite upper bounds, and the proof uses
`FourierScaling2D`, `FractionalSobolevData` and `ExtensionInput`.
The profile is square integrable on the patch with finite half-order
seminorm. It may change sign.

1. `aniso_patch_parabola` in `Paper/Anisotropic.lean` constructs the
   unit field and the orthogonal zero-load field. It evaluates the
   minimum at every displacement. The capacitary mean uses the reaction
   on any finite-energy extension of the profile.
2. `thm_6a_capacitary_mean` differentiates this minimum in the approach
   variable. The tensile load `anisoPull` is minus that derivative.
   For a test with constant trace c, the trial field obtained by adding
   t times the test is admissible at approach d + tc. Its energy touches
   the minimum at t = 0. Equating derivatives in `aniso_virtual_work`
   gives zero on zero-trace tests and the compressive load on every
   unit test. This proves the force identification for every minimizing
   field, uniqueness up to almost-everywhere equality, and the orthogonal
   energy decomposition for every signed load. When an integrable
   pressure gives the balance on smooth tests, smooth density also
   identifies the tensile load with minus the pressure integral.
3. `thm_6a_pythagorean_and_flat_punch` takes the zero profile and zero
   extension. The mean vanishes, giving `F_pull = K * (-d)` for every
   displacement `d`. In its final implication, both the Hadamard–Kendall
   boundary identity (from degree-zero homogeneity of compliance and the
   Hadamard shape derivative) and the pinned ceiling sit together under
   the combined hypotheses `0 ≤ F_pull`, `0 ≤ G_loc ≤ w`, and
   integrability of both the release-weighted flux and the
   positive-projection term (so unlike `thm_2b_flat_punch_complete`, this single declaration excludes
   supercritical tensile states with `max G_loc > w` from the boundary
   identity). The star-shaped case uses the area formula for the flux.

For cohesive contact, `aniso_cohesive_estimate` is a separate estimate
given a work pairing. The weak equilibrium result
`thm_6a_cohesive_strength` derives the pairing from smooth tests.

Other inputs have separate proofs. In `Proofs/PressureVariation.lean`,
`radial_ext_zero_eq_zero` identifies the continuous radial derivative
even at the origin. In `Paper/Anisotropic.lean`, `aniso_flat_potential`
gives the minimizing unit field and strictly positive finite stiffness
from the two-sided compliance bounds and the Sobolev and extension
inputs. This also applies to the reference disk in the splitting bound.

Read `Paper/Anisotropic.lean` alongside `Proofs/AnisoGreenAndSlab.lean`.
`FourierScaling2D` is an input. It supplies agreement with the integral
transform on integrable fields, linearity almost everywhere, dilation,
translation and the half-space Plancherel identities. The Abel limit for
the Green function is proved in `aniso_green_abel_limit`. The elastic
symbol of the crystal is given. The proofs do not construct the
Barnett–Lothe tensor from bulk elastic coefficients.

* **Equilibria.** `thm_6a_dilation` and `thm_6a_translation` allow either
  local minimality in the ambient energy space or stationarity along
  the indicated path. `thm_6a_homogeneous_continuous` in
  `Paper/HomogeneousAnisotropic.lean` includes profiles with a cusp at
  the origin. `thm_6a_cohesive_strength` tests the weak equation on the
  unit potential. The strength bound does not require a favorable total
  energy. The fracture bound does.
* **Periodic cells.** `thm_6a_periodic_any_class` gives the virial
  inequalities at an attained minimum without coercivity. The free-mean zero-load result needs
  gap clearance and domination of the derivative.
  `torusElasticControl_aniso` establishes two-sided
  spectral control and compactness with lower semicontinuity. The
  weighted theorems in `Paper/Periodic.lean` then apply.
  `thm_6a_periodic_torus` includes prescribed-mean attainment and the
  one-sided virial inequalities. `thm_6a_periodic_torus_unconstrained`
  assumes a negative trial energy, a bounded profile, a coercive wall
  and decay of the interaction at positive infinity. In both cases a
  unique minimizer gives the derivative of the minimum.
* **Patch bounds.** `aniso_flat_potential` and `aniso_patch_parabola`
  use `FractionalSobolevData` and `ExtensionInput`. The mean is the
  normalized reaction pairing with any extension of the profile.
  `thm_6a_subcritical_patch_bound` uses the actual positive roughness
  energy. It proves the dilation identity, the square deficit and the
  bound in the sign regimes of the paper. A boundary interpretation
  requires the Hadamard derivative and the divergence identity.
  `thm_6a_capacitary_mean` identifies the mean for profiles of either
  sign. `thm_6a_ellipse_reaction` uses the Galin–Willis constant-mode
  density. Directional release rates enter the Hadamard input. The
  stretched crystal is treated separately below.
  `Paper/SymbolConvexity.lean` proves convexity of the symbol on the
  plane equivalent to nonnegative angular curvature. It uses the
  transverse second derivative in one direction and the integral
  representation as a weighted integral of absolute values in the other.
  `kernel_of_convex` constructs the nonnegative kernel input for splitting.
* **Stretched crystal.** `Paper/StretchedCrystal.lean` constructs a
  positive-definite tensor with three orthogonal symmetry planes and
  unequal moduli. `impedance_rule` transforms both phases of an arbitrary
  horizontal wave in both directions. With the classical isotropic
  normal impedance at E-star equal to one as input, `crystal_symbol`
  gives the transformed compliance. `Paper/StretchedPunch.lean` uses
  the general Fourier inversion input below. It transforms the
  circular potential, obtains the unit-pressure solution and actual
  variational stiffness of an ellipse of semiaxes s and 1/s, and
  computes its edge limit along the physical inward normal. The
  factor from the normal derivative cancels the directional compliance.
  The release is constant w and the force equals the energy-balance
  ceiling. The pressure in the limit is the positive tensile magnitude.
* **Splitting.** `AnisoKernelIdentity` takes twice continuously differentiable, π-periodic
  directional stiffness, nonnegative rotated curvature density and
  `AngularPlancherel` as inputs. The angular factor uses the cosine
  transform of [Ros-Oton, Serra and Valdinoci, proof of Lemma 3.1](https://www.ub.edu/pde/xros/articles/poh_anisotropic_6.pdf#page=8).
  The full normalized Plancherel identity on homogeneous half-order
  fields is an explicit background assumption. `angular_inversion`
  proves the inversion for this stiffness. `StrictKernelRoute` gives
  two alternatives. For a smooth symbol, `AbelConvolution` supplies
  the Fourier convolution theorem for the inverse of an even,
  degree-one multiplier on dual loads in L⁴ᐟ³. This combines ordinary
  [Fourier inversion and convolution on distributions, §§3.4 and 3.9](https://users.jyu.fi/~salomi/lecturenotes/FA_distributions.pdf#page=61)
  with the order-one Riesz estimate, as in [Lu, Moroz and Muratov,
  §4](https://arxiv.org/pdf/1405.4949#page=17). In detail, convolve
  first on smooth compact loads. The bound by a constant times the
  inverse distance gives the extension from L⁴ᐟ³ to L⁴. The weak
  solution extends by duality and ellipticity. The combined general
  input is stated explicitly, including almost-everywhere integrability
  of the convolution. The Abel integral is
  evaluated in Lean. Its positive lower bound gives a probe on each
  compact set. `Proofs/PositiveInverse.lean` tests this probe against
  a positive reaction and uses `SmoothDensity` to rule out a
  positive-area zero set of its potential. This argument does not
  need strict positivity of the angular density. If the symbol is
  analytic, `Proofs/AngularKernel.lean` gives the alternative proof
  by showing that exceptional directions give a null set in the plane.
  `aniso_strict_subadditivity_N` uses finite capacities with two
  positive ones. `Paper/AnisoCharge.lean` derives a total charge
  measure using positive functional representation on continuous
  traces, zero boundary capacity, and continuous representatives
  of isolated potentials. `thm_6a_cross_talk_charge` derives the
  exact interaction sum and its strict positivity. The compact-closure
  justification for `CompactTraceRepresentation` concerns bounded
  arrays. The declaration asks for that representation explicitly
  and does not derive it from finite area. The separate
  `thm_6a_cross_talk_deficit` assumes area-absolutely-continuous
  equilibrium measures and their weak equations. No density for the
  constructed measure is asserted.
* **Compressible bonded slabs.** `BondedSlabField` specifies square-integrable
  displacements and gradients by horizontal and vertical line integral
  identities. The vertical identity reaches both faces. `U_slab_3DENN`
  assigns infinite energy to an empty admissible class. Use the real
  infimum `U_slab_3D` only for admissible traces. `Proofs/SlabExample.lean`
  proves a positive-energy example with a smooth bump and the symmetric
  strain tensor. `slab_domain_iff` uses the unit-strip trace lifting.
  `Proofs/BondedSlab.lean` constructs the forms on the closure of
  the space of displacement gradients. `BondedSlab.unit_korn_half`
  gives the Korn estimate. `thm_6b_slab_regular` gives the derivative,
  continuity and sign for every admissible trace. The strong dilation
  limit leads from a local minimum to the virial identity.
  `slab_attainment_via_trace_realization` is a separate result about
  attainment given the unit-slab Hilbert identification
  (`UnitSlabTrace`, `UnitSlabForms`, `UnitSlabKornInput`).
* **Isotropic layers.** `FiniteLayerField` requires the real homogeneous
  half-order field and finite Fourier multiplier energy. The three
  `finiteLayerField_*_iff` theorems give the spectral characterizations.
  `layer_domains_L2` uses the two-way L² Plancherel identification.
  `thm_6b_bonded_volume_conservation` proves zero net displacement when
  an incompressible bonded trace is integrable. The two
  `thm_6b_plancherel_*_regular` theorems give the derivative, continuity
  and strict sign for a nonzero trace at positive modulus. The
  incompressible case uses the multiplier at κ = 1. The separate
  divergence-preserving bulk argument is outside this proof.
  `Paper/LayerCleanup.lean` proves the half-thickness integrability
  estimate and eliminates a constant hydrostatic offset given decay.

The modal calculation in `Proofs/AiryModes.lean` starts from the Airy
stress-function reduction in a plane through the wavevector.
For the general biharmonic Fourier basis see
[Appendix A, equations A.3–A.6](https://arxiv.org/pdf/1905.13509#page=27).
The preliminary `AiryReduction` statements condition the energy on
modal work. The variational route below does not use that input.

* `Proofs/AiryExistence.lean` solves both boundary systems and proves
  positivity of the compliance. `Proofs/ModeMinimum.lean` starts with
  the two longitudinal displacement components and their ordinary
  isotropic strain energy. The normal strain sum vanishes at
  incompressibility. Integration of the traction-displacement pairing
  gives virtual work. The strain energy of the difference supplies the
  lower bound, attained by the explicit Airy response. Both multipliers
  follow as minima. For a classical plane-wave treatment see [Greenwood
  and Barber, sections on the two bases](https://websites.umich.edu/~jbarber/Greenwood.pdf).
* `Paper/PhysicalLayer.lean` defines three-dimensional displacement
  trials with line derivatives and Lamé energy. In the frictionless
  case horizontal displacements are free at the base. For bonded
  compressible layers `bonded_isotropic` identifies the existing
  `U_slab_3D` on a tensor with that density. `symmetric_example` checks
  the density match on a concrete positive-definite tensor.
* `Paper/StripFourier.lean` proves `PhysicalLayer.separation` from
  `StripTransform`. The latter is the general horizontal Sobolev
  transform of vector fields, independent of the constitutive law.
  It uses two scalar Parseval identities for the symmetric gradient
  and the divergence, smooth approximation of the one-dimensional
  slices with fixed traces, and inverse transformation of continuous
  longitudinal profiles with integrable strain. These analytic facts
  are inputs. They involve no elastic energy, stiffness or minimization.
  See [Parseval, Theorem 4.6](https://www.dpmms.cam.ac.uk/~cmw50/resources/Part-II-AoF/AoFCh4.pdf#page=12)
  and [Sobolev spaces, §4.6](https://www.dpmms.cam.ac.uk/~cmw50/resources/Part-II-AoF/AoFCh4.pdf#page=39)
  for the underlying transform. The precise joint formulation for
  the strip is given explicitly here.
* In the frame along the horizontal frequency, rotate the complex
  phase to make the normal trace real. The two real phases then have
  normal traces equal to its modulus and zero. The two spatial
  derivatives act by the frequency along that direction and by zero
  perpendicular to it. After scaling depth, the two shear entries in
  a given plane have the same phase. This gives the matrix in
  `Phase.matrix` for the two squared norms, with frequency factor
  `freqWeight`. Ordinary H¹ approximation in depth preserves the
  fixed traces. For divergence-free fields approximate the normal
  component in H² and use its derivative as the longitudinal component
  with negative sign. For synthesis, reflect opposite frequencies by
  conjugation. The horizontal displacement for the free base need
  only have square-integrable gradient. Strain controls that gradient
  by Korn's inequality. In scaled intervals of length at most one
  this follows for the longitudinal pair from the vertical zero
  trace, bounding W by W′ and X′ by X′−W and W. For longer intervals
  partition into lengths between one and two. On each, test X′−W
  against a rescaled smooth bump of integral one. Integration by parts
  bounds the weighted mean of W by the norms of X and X′−W. Poincaré
  bounds the remainder by the norm of W′, uniformly in the interval.
  These explanations concern the transform input.
* Lean applies those identities to the Lamé density, proves the
  contribution of the transverse component nonnegative, rescales
  arbitrary trace amplitudes (including zero), and passes the
  pointwise bound to limits of the two phases. In the reverse
  direction it constructs continuous Airy profiles and bounds both
  strain moments even for a negative first Lamé parameter.
  `bulk_formula`, `bulk_regular` and `bulk_virial` give the energy
  formula, the finite-energy criterion, continuity and strict sign
  of the derivative for nonzero traces, and the signed height law
  for the three-dimensional minimum.
* `Proofs/SmallFrequency.lean` gives both low-frequency limits.
  `Paper/IsotropicLayers.lean` takes measurable Fourier representatives
  and derives the dilation minimum from the full intersection topology
  and the stated gap and domination bounds.
`Proofs/HydrostaticOffset.lean` derives a constant pressure offset from
mean-zero tests, then eliminates it by decay, almost everywhere.
The full traction equation is outside these results. These modules are
separate from the comparison pair.

## Earlier library statements and their limits

The fourteen results in `Paper/Statements.lean` are outside the two proof
targets. In particular the records in `Defs/CitedInputs.lean` mix classical
inputs with extra hypotheses. The following limitations concern those earlier statements.

- **1(a), 5(b), 6.** Local minimality along each dilation or translation
  path, or the specified stationarity, is used directly. Strong continuity
  from the ambient energy space is now proved for the isotropic half-space in `Proofs/StrongMotion.lean`. The full layer traction equation remains open.
  The layer statements use multipliers, without the three-dimensional
  slab argument.
- **1(b), 2(a), 5(a).** Projection uses the critical Sobolev inequality
  and feasible competitors. The general Signorini measure identity and
  the identification of its mass with the derivative are outside those earlier statements.
- **1(c), 2(b), 3(a).** Conditional inputs include the profile derivative
  and its continuity, boundary flux, the alternative between a disk
  and a stationary annulus, the strict positive deficit, denominator positivity and
  the scalar homogeneity, decomposition and traction pairings. The
  disk is a metric ball. Multi-ring exclusion is unresolved.
- **1(d).** The older `thm_1d_periodic_torus` uses bounds on minimizing
  sequences and nearby minimizers. For the paper's two coercive-wall
  cases, use `thm_1d_prescribed_mean_of_C1` and
  `thm_1d_unconstrained_mean` in `Paper/Periodic.lean`. These give
  attainment and differentiability at a unique minimizer. In the free
  case a negative infimum supplies the required negative trial.
- **2(c), 3(b).** The older auxiliary formulations use additional
  hypotheses on shape derivatives and pressure moments.
  Use the two compared statements above for the stronger results.
  The additional cone claim in Corollary 1 remains conditional in that
  earlier file; see `Paper/Subcritical.lean` (`cor_1_conical_full`) for
  the proof given `RieszHalfSpace` and `LoveCone`.
- **4(a,b).** The sphere calculation starts at the reduced integral. The
  roughness infimum does not enforce the full homogeneous-space condition.
  The square-integrability result uses bounded patches. See `Paper/Destruction.lean` for the finite-area formulation.
- **4(c), 2(d).** The library uses rearrangement and rigidity, the disk
  capacity value and the critical Sobolev inequality. The projection
  in `Proofs/CapacityProjection.lean` proves attainment for finite
  capacity. A variational argument forces two positive-capacity
  minimizers to overlap, sufficient for strict subadditivity. The
  equality case in the rearrangement argument still takes a nonnegative
  minimizer as input. Almost-everywhere constraints do not encode capacity
  exceptions in that earlier file; see `Paper/CapacityRigidity.lean`
  (`thm_4c_qcap_complete`) for the quasi-capacity characterization. The full disk characterization and cross-talk integral
  are outside the comparison. See `Paper/CrossTalk.lean` for the interaction sum.
