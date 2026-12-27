<!-- LIVE-LINKS-START -->
**Checked by Lean 4 and nanoda. Lake Comparator checked two selected statements.**

The library treats all 14 of 14 main result groups below under the stated
conditions and named background inputs, with no own proof steps assumed.
In Theorem 6(a)(i) it derives the reaction formula and the flat-punch
load law from the minimum elastic energy. The numerical studies are
outside Lean.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4 | Library proofs, with axiom reports for 71 declarations | Passed |
| nanoda 0.4.32 | Independent check of the exported library | Passed |
| Comparator | Two selected results from Theorems 2(c) and 3(b) against their Lean statements in `RegistryChallenge.lean` | Passed |

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d_elastic_adhesion_laws/
<!-- LIVE-LINKS-END -->

# Elastic adhesion

Theorem numbers as in version 2 of the paper.

Lean 4 source: https://github.com/david44hello/paper_3d_elastic_adhesion_laws/tree/main/lean

The mathematical inputs occur as hypotheses in the Lean statements.
There are no custom axioms. The comparison covers the selected
Theorems 2(c) and 3(b) only.

## Results by theorem

The table lists the
main deductions and summarizes their inputs. The [reading guide](WHAT_TO_READ.md)
gives the background results, their scope and the named assumptions.
[PrintAxioms.lean](PrintAxioms.lean) prints the full statements and their
axioms by result group. Hypotheses occur in the statements themselves.
The numerical suites are outside these proofs.

For isotropic layers, the bulk form of Theorem 6(b) uses
`StripTransform`, a named assumption combining
Fourier–Plancherel identities on a strip, approximation in depth and
reconstruction of displacement fields. No cited source states it in
exactly this form. The energy minima and stiffness formulas are derived
in Lean from that input. The bonded slab result for general compressible
tensors is independent of this assumption.

| Result | Subject | Main inputs and scope |
| --- | --- | --- |
| 1(a) | Cohesive dilation and translation | Local minimality or stationarity, admissible gaps and integrable bounds on the differentiated potential. |
| 1(b) | Unilateral contact and the load exponent | General profiles take a finite contact pressure. Homogeneous profiles use Sobolev extension, positive functional representation and the inverse kernel. |
| 1(c) | Sharp contact about arbitrary origins | Local first-order approximation, trace extension and the boundary shape derivative. |
| 1(d) | Periodic variational law | A coercive wall for attainment. The zero-load observation needs gap clearance and derivative domination. |
| 2(a) | Patch decomposition | Extension, Sobolev and Coulomb estimates and regular-patch potential theory. |
| 2(b) | Pinned force and disk rigidity | Boundary variation, edge normalization, divergence and fractional exterior symmetry. The strict pinned exterior theorem (`thm_2b_strict_pinned_exterior`) applies to strictly positive tensile loads `F_pull > 0` (`d < 0`); flat-punch stiffness and `F_pull = K * (-d)` enter as parameters discharged by Theorem 2(a) at `h = 0`. |
| 2(c) | The annulus | The radial proof is unconditional within its parameter range. The field implication uses the planar inputs listed below. |
| 3(a) | Subcritical patches and the spherical limit | Trace and patch inputs, boundary variation, dilation condition and the Riesz solution. |
| 3(b) and Corollary 1 | Elliptical ceiling and conical pull-off | Galin signs or scale minimality for the physical bound, the Riesz solution and the nonadhesive cone solution. |
| 4(a) and Corollary 2 | Energy floor and spectral bounds | Quasi-continuous representatives and the modulo-constants identity. The sphere ratio uses `RieszHalfSpace`. Stationary full energy uses the spectral model. Periodic energy uses the Fourier series on the torus. |
| 4(b) | Loss of adhesion on a fixed patch | Positive density core, a dyadic increment bound or its expectation version, and the stated measurability hypotheses. |
| 4(c) and 2(d) | Capacity, splitting and cross-talk | Potential theory, rearrangement and its equality case, quasi-continuity and shape differentiation where used. |
| 5(a,b) | Strength, crossover and finite-range balance | Smooth density, distributional equilibrium and the patch estimates. The disk calculation uses `RieszHalfSpace`. The energy branch requires a nonpositive total potential. |
| 6(a,b) | Crystals and finite thickness | Fourier, Sobolev and trace extension inputs, a given bounded surface compliance symbol γ (derived from a three-dimensional elastic tensor only for the stretched orthotropic crystal), and boundary variation where used. Cross-talk uses compact trace representation for bounded arrays. The layers use the stated Fourier, Green and boundary inputs, isotropic impedance for the example and the kinematic strip transform for isotropic layers (covering isotropic incompressible bonded slabs). The bonded three-dimensional argument also treats general positive-definite compressible tensors. |

## Two results selected for comparison

Theorem numbers follow [version 2 of the paper](https://doi.org/10.5281/zenodo.25679119).
Lean compares two results, Theorems 2(c) and 3(b). Each proves a shape
bound directly and separately connects it to an elastic displacement
problem **given named external results**. These are supplementary
references for the formalization. The comparison covers neither the other
theorems nor the two corollaries.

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

The compared proofs are in [ShapeBounds.lean](AdhesionContactLaw/Paper/ShapeBounds.lean).
The [reading guide](WHAT_TO_READ.md) identifies the modules used in each argument.

## Theorem 2(c) on annuli

For every positive elastic modulus and every pair of radii 0 < b < a,
the infimum of the radial kernel energy over probability measures on
[b,a] is finite and positive. Moving every squared radius outward by
the same amount preserves area. The proof quantifies the decrease in
inverse stiffness. Normalized stiffness increases strictly and its
right difference quotients are eventually bounded below by a positive
constant at each hole ratio in (0,1).

For fixed width, the reciprocal stiffness up to the modulus factor is
convex in the inner radius b. For 0 < t < b the centered second
difference is at most `2t²/(b² − t²)` times the value at b. This proves
differentiability at **every** ratio in (0,1), with no assumed
existence of an equilibrium charge. The derivative of the normalized
stiffness is strictly positive. The proof obtains both partial
derivatives, defines the rim rates as their normalized values and shows
that the outer one exceeds the strictly positive inner one. For each positive
work of adhesion the proof constructs the onset displacement and
derives the exact force. It lies strictly between the ring's own
energy-balance force `sqrt(4 w K A)` and the positive-projection
bound at the centre.

As width t tends to zero at fixed a, the ratio to the energy-balance
force grows like `sqrt(log(32a/t)/2)`. The force divided by `sqrt(t)`
tends to `sqrt(4 π³ E* w a²)`, and the area-normalized stiffness
diverges. These are leading-order equivalents. They do not isolate the
constant inside the logarithm as a higher-order correction.

The angular integral is evaluated for distinct positive radii.
The area and the positive projection at the origin are computed
directly. Given the four planar inputs below, with `PlanarCapacityInput`
for every pair of radii 0 < b < a, the radial infimum times π equals
the planar minimum. The obstacle stiffness equals the
radial stiffness. For every displacement −d the normalized equilibrium
potential multiplied by −d has trace −d and weak reaction −dK times
the equilibrium probability measure. The trace minimum is Kd²/2.
At each rim its opening divided by the square root of distance tends
to `4d K_I/(E* sqrt(2π))`, with `K_I` the unit coefficient. The square
of the scaled intensity divided by twice the modulus gives d² times
the normalized stiffness derivative, with the inward sign at the hole.

## Theorem 3(b) on ellipses

The model uses the Galin pressure family, with semi-axes a and ga for
a > 0 and 0 < g ≤ 1. For positive modulus, work of adhesion and principal
radii R1 ≥ R2 > 0, the proof integrates the pressure and its work against
the quadratic profile. It computes the Fourier cost and proves that
the supremum of work minus cost is positive, attained and equal to the
elliptic-integral expression. It differentiates the reduced potential
at fixed displacement. A nonpositive derivative under dilation gives
the force ceiling and its equality criterion. The ceiling attains its
maximum over g. For R1 > R2 the maximum is strictly less than
`(3/2) π w sqrt(R1 R2)`.

The general force inequality assumes a nonpositive dilation derivative.
Two cases establish that condition within the model.

1. Under the fixed-aspect-ratio local minimization used in the
   Giudici–Vella–Griffiths scale argument, the derivative vanishes.
2. For any maximizing Galin coefficient pair, the derivative equals the
   angular rate integral times the product of the semi-axes, less twice
   the adhesion work times area. Under the Johnson–Greenwood condition
   that the two signed axis intensities both equal the positive critical
   value `sqrt(2 E* w)`, the rate never exceeds the work of adhesion. For g < 1 the
   integrated deficit is positive and the force bound is strict.

Each angular moment extends smoothly through the circular limit.
The rate law is `G = K_I²/(2 E*)`. The independent lemma `inward_intensity`
computes the inward normal pressure limit. The comparison uses this lemma
in the implication given `RieszHalfSpace`. There the proof constructs the
unit flat-punch field in `Proofs/GalinFlat.lean`. The statement gives the total
pressure, pressure-weighted height and variational stiffness. It proves
that the unrestricted zero-load minimum over offsets and fields is
the maximum over the two Galin modes. The fixed-displacement minimum
is `U + K(d−d₀)²/2` and its negative derivative gives the tensile force.
The patch potential agrees with the reduced potential at every positive
scale. For each maximizing pair the same pressure supplies the net force,
the normal limits and the weak reaction of a minimizing field.

## External results in the two field implications

The definitions give the exact hypotheses. None is a global Lean axiom.
They specialize the following results to the normalizations used here.

* `PlanarCapacityInput` uses the unique absolutely continuous equilibrium
  on a compact annulus and the compact-test capacity identity.
  `PlanarTraceInput` uses the unit trace and squared norm of its
  normalized potential. See [Muratov, Novaga and Ruffini, Lemma 10 and
  (3.6)–(3.12), pp. 7–8](https://people.dm.unipi.it/novaga/papers/cyrill/conductdrop3.pdf#page=7).
* `PlanarShapeInput` uses [Theorem 7, (2.18)–(2.20), p. 6](https://people.dm.unipi.it/novaga/papers/cyrill/conductdrop3.pdf#page=6)
  for the **minimum inverse-distance energy**. Moving one circle with
  unit radial speed gives outward speed +1 on the outer circle or −1
  on the inner circle. The specialization includes existence of the
  exterior half-order traces and both energy derivatives. The conversion
  to elastic rates and constancy of each trace are proved in Lean.
* `CoulombDualEstimate` uses the dual norm inequality for the density
  of a finite absolutely continuous measure of finite Coulomb energy.
  See [Lu, Moroz and Muratov, (4.16)–(4.18), p. 17](https://arxiv.org/pdf/1405.4949#page=17).
* `RieszHalfSpace` gives a weak solution and its convolution representation.
  [Greco, (2.4)–(2.6), (2.13) and (2.15), pp. 9–10](https://arxiv.org/pdf/2302.12586#page=10)
  applies with dimension 2, order 1 and source `2p/E*`. The required
  dual membership for `p` in L^(4/3) is [Lu, Moroz and Muratov, (4.19)](https://arxiv.org/pdf/1405.4949#page=17).
  The resulting elastic convolution has kernel `1/(π E* |x|)`.
* Both use the concrete half-order space in [Brasco, Gómez-Castro and
  Vázquez, Theorem 3.1, p. 11](https://arxiv.org/pdf/2007.08000#page=11)
  with dimension 2, order 1/2 and exponent 2. The trace constraints
  hold almost everywhere for planar Lebesgue measure.

## Scope of the larger library

The proofs beyond the two comparison targets are organized by the
mathematical question they answer.

* **Equilibrium.** The cohesive and unilateral contact results include
  the radial identity. In the unilateral problem the load is positive
  at positive indentation for a continuous profile that vanishes at
  the origin, given a contact state (`Paper/Signorini.lean`).
  For a continuous homogeneous indenter of
  positive degree, continuously differentiable and strictly positive
  away from the origin, the proof constructs a contact measure at every
  positive indentation. It uses the critical Sobolev inequality, the
  trace and measure inputs in `Proofs/ObstacleBall.lean`, and the inverse
  kernel. The sharp-contact ray identity uses local Friedrichs
  approximation. The trace curve and its derivative about a shifted
  origin are in `Proofs/SharpCurve.lean` and `Paper/SharpJKR.lean`.
  `Paper/Periodic.lean` treats the periodic virial law. The zero-load
  observation requires gap clearance and domination of the derivative.
* **Punches.** `Paper/PatchDecomposition.lean` gives the energy
  decomposition. `Paper/FlatPunch.lean` treats pull-off and an
  area-preserving outward shift of concentric rings.
  `Proofs/DiskKelvin.lean` bounds the disk potential outside the disk
  by its radius divided by distance from the center and proves
  uniqueness given `RieszHalfSpace`. `Paper/ShapeConsequences.lean`
  covers the annular onset equivalences and, given `RieszHalfSpace`,
  the implication from a local minimum over both semiaxes.
* **Subcritical patches.** `Paper/Subcritical.lean` gives the ceiling
  on a bounded open patch of positive area for a nonnegative
  continuous homogeneous profile of positive degree, continuously
  differentiable off the origin, with positive roughness energy.
  The ceiling requires a nonpositive derivative of the patch potential
  under dilation at fixed displacement.
  It uses patch, extension, Sobolev and Coulomb inputs. The scale and
  modulus invariance result is for degree two. The cone energy in
  Corollary 1 follows from the nonadhesive cone solution and the
  flat punch.
* **Roughness.** The spherical double integral is in `Paper/Sphere.lean`.
  For data continuous on the closure of an open patch, the almost-everywhere
  and quasi-everywhere trace energies coincide given
  `QuasiRepresentativeInput` (`Paper/OpenTrace.lean`).
  For a jointly measurable surface on a measurable patch of finite
  positive area, `Proofs/MeasurableEnergy.lean` proves measurability
  of `unrestrictedEnergy` given the critical Sobolev inequality.
  Its result for `quasiRough` also requires an open patch, sample
  paths continuous on the closure and `QuasiRepresentativeInput`.
  `Proofs/BoundedCapacity.lean` and `Paper/CapacityRigidity.lean`
  treat capacity bounds and the energy change under radial separation
  of congruent disks with disjoint closures. In the lower bound for
  a bounded measurable patch of
  positive area, equality holds exactly when a disk of the same area
  satisfies two conditions. The part of the open disk missing from the
  patch has zero area. The part of the patch outside the closed disk
  has zero capacity for the quasi-everywhere stiffness `K_qcapENN`,
  or zero area for the almost-everywhere stiffness `K_varENN`.
* **Finite range.** The strength and fracture bounds, the two
  crossover radii and rigid pull-off are in `Paper/Crossover.lean`,
  `Paper/FiniteRange.lean` and `Paper/Rigid.lean`. The use of bounded
  tests follows from smooth density and the distributional equation.
  `Paper/LayerCleanup.lean` eliminates the constant pressure offset
  given far-field decay.

### Disk rigidity

`Paper/ExteriorRigidity.lean` uses `PatchInput`, `CoulombDualEstimate`,
`FractionalSobolevData`, the exterior geometry and the boundary law
to derive the disk conclusion from the
[exterior theorem of Soave and Valdinoci, Theorem 1.1](https://arxiv.org/pdf/1412.5074#page=2).
It allows finitely many separated components and a disconnected exterior.
The boundary input (`PunchBoundaryLaw`) includes half-Hölder regularity,
a continuous normal opening coefficient and its squared relation to the
release rate with a strictly positive proportionality factor; accordingly
`thm_2b_strict_pinned_exterior` applies strictly to positive tensile
loads `F_pull > 0` (`d < 0`), excluding the zero-load case `F_pull = 0`
(`d = 0`). The proof derives the constant normal derivative and exterior
equation for the capacitary potential. The older ring-flow implication
separately assumes radial symmetry for uniform release and a Hadamard
derivative with zero area rate.

### Anisotropic contacts and layers

For a sharp contact, [SharpLoad.lean](AdhesionContactLaw/Paper/SharpLoad.lean)
defines tensile load as minus the displacement derivative of the
minimum. It proves differentiability and identifies the load with
minus the elastic reaction on any finite-energy test equal to one
on the patch. This holds for signed profiles and loads.
For a flat punch the capacitary mean is zero, so
the load equals minus the stiffness times the approach for every
displacement. In `thm_6a_pythagorean_and_flat_punch`, the final
implication places both the Hadamard–Kendall boundary identity and the
pinned ceiling together under `0 ≤ F_pull`, `0 ≤ G_loc ≤ w`, the
Hadamard shape derivative, and integrability of both the release-weighted
flux and the positive-projection term (so unlike `thm_2b_flat_punch_complete`, this single declaration
does not separate the boundary identity for supercritical tensile states
with `max G_loc > w`). The surface compliance symbol γ is taken as a
given surface input (constructed from a three-dimensional elastic tensor
only for the stretched orthotropic crystal below).

`Paper/Anisotropic.lean` gives the periodic virial inequalities at
each minimizer in a nonempty admissible class. Attainment uses wall
coercivity, with negative trial energy for free mean. The same file
identifies the fixed-patch energy parabola
and the capacitary mean. The patch ceiling requires a nonpositive
dilation derivative of the patch potential at fixed displacement.
It also requires a nonnegative kernel, a nonnegative reaction or
a positive denominator.
The ellipse reaction uses the Galin–Willis density as an input.
The Fourier, extension, Sobolev and Hadamard inputs are explicit.

The real-space energy identity follows from angular inversion and a
general directional Plancherel input. The full convexity equivalence
is in `Paper/SymbolConvexity.lean`. Strict splitting uses general
Abel convolution and smooth density, or analytic stiffness as a
separate alternative. For two or more bounded, pairwise disjoint open islands
of positive area and finite total area, `Paper/AnisoCharge.lean`
derives the cross-talk identity for a charge measure. It takes a
nonnegative kernel, a compliance bounded above and away from zero,
the strictness, extension and Sobolev inputs, a compact trace
representation, polar boundary and continuous isolated potentials.
The Lean implication takes the representation as a hypothesis. The compact
closure argument applies to bounded arrays. Finite area alone does not
ensure compact closure.
Absolute continuity
of this measure with respect to area is outside that result. The older
density formulation assumes the equilibrium measures and weak equations.
The stretched crystal example uses the Fourier convolution input and
the normal impedance of an isotropic half-space, with the tensor, ellipse, transformed compliance, variational
stiffness and uniform release derived in the two `Stretched` modules.

`Proofs/BondedSlab.lean` constructs the three strain forms and proves
Korn's inequality, continuity under dilation and the signed layer law.
A separate attainment statement uses a Hilbert trace representation.
For isotropic layers, `Proofs/ModeMinimum.lean` proves that the Airy
solutions minimize the depth energy. Both Fourier multipliers and the
bulk virial law follow from the general Sobolev transform for a strip.
`Paper/StripFourier.lean` derives the variational separation in
`Paper/PhysicalLayer.lean` from that input. The separate calculations
assuming a modal work formula are superseded by this argument.
The strong dilation limit transfers local minimality in the layer
space to the dilation path (`Paper/IsotropicLayers.lean`).
For isotropic layers with positive modulus, the height derivative is
strictly negative for finite-energy traces nonzero on a set of positive
area. For a general compressible bonded slab the result is nonpositivity.
An integrable trace of finite layer energy on an isotropic incompressible
bonded layer has zero net volume.
The [reading guide](WHAT_TO_READ.md#anisotropy-and-finite-thickness)
describes the inputs and the precise scope of these results.

The fourteen declarations in `AdhesionContactLaw/Paper/Statements.lean` are earlier
library statements; several are superseded by the stronger modules above.
The two-theorem comparison covers only Theorems 2(c) and 3(b) in
`RegistryChallenge.lean` and `Paper/ShapeBounds.lean`, and leaves all other
theorems, both corollaries, and all numerical work outside the comparison.
[The reading guide](WHAT_TO_READ.md) lists the modules and remaining
assumptions. No claim of complete paper coverage is made.

## Reproduction

Use Lean and Mathlib v4.37.1 with the pinned manifest. From this directory run

```sh
lake exe cache get
lake build AdhesionContactLaw RegistrySolution
lake env lean PrintAxioms.lean
lake comparator
```

The library build includes the results in the table. The axiom
command lists 71 declarations from those sections. The comparator
checks the two target statements listed below.

`RegistryChallenge.lean` holds only the two target types, with placeholder
proofs by design. `RegistrySolution.lean` imports their proofs. The
[claim map](CLAIM_MAP.tsv) gives the two names in `comparator.json`.

## Terms

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean
files and documentation. Earlier material retains its Apache License, Version 2.0.
See [NOTICE](../NOTICE) and [LICENSE](../LICENSE).
