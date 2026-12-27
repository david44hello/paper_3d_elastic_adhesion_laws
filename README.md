# Six Exact 3D Laws Break the 50-Year Smooth-Shape Barrier in Elastic Adhesion

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/BVXGV.XDGGZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25679119  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25641596

## Abstract

Exact laws for how hard elastic solids stick together—and why microscopic roughness destroys macroscopic adhesion—have remained largely confined for over half a century to smooth axisymmetric geometries (Hertz 1882, Kendall 1971, JKR 1971, DMT 1975). Working directly from the three-dimensional linear-elastic Dirichlet-to-Neumann operator without axisymmetric, Gaussian-roughness, or independent-asperity approximations, we prove six exact laws spanning arbitrary shapes, multiply connected and multi-island contact topologies, finite-range smooth or singular-wall cohesive potentials, 21-constant anisotropic half-spaces, and rigidly backed finite-thickness elastic layers. First, dilatation invariance yields a derivative-free cohesive Pohozaev–Virial identity for Ḣ^(1/2)-local minimizers on localized C¹ topographies, unifying finite-range cohesive, Signorini/Hertz, sharp-crack JKR, and periodic-cell (𝕋_L²) equilibria, together with an exact rigid/DMT coarea ceiling (2π w R_e) and a signed finite-thickness layer deficit (H ∂_H U_el^(H)|_u ≤ 0). Second, an Ḣ^(1/2) Pythagorean decomposition establishes the universal pinned flat-punch ceiling inf_{x₀} √(4 w K A_+(Ω; x₀)), shows by fractional Serrin rigidity that uniform G_loc ≡ w holds only on a single circular disk, proves analytically that every pinned hollow annulus satisfies G_out > G_in and exceeds √(4 w K A) (with ratio ~ √((1/2) ln(32a/t)) while F_pull = O(√t) → 0), and quantifies the exact 3D elastic cross-talk deficit capping energy-balance contact splitting below independent N^(1/4) scaling. Third, a nonnegative-square deficit identity yields an exact patch-wise JKR bound for dilation-subcritical patches and a closed-form complete-elliptic-integral ceiling strictly below (3/2) π w √(R₁ R₂) for every R₁ > R₂, bounding both Johnson–Greenwood (2005) and Giudici–Vella–Griffiths (2025). Fourth, restricting the Gagliardo–Slobodeckij seminorm bounds partial-contact roughness energy deterministically below, proving that Hurst exponents H ≤ 1/2 destroy thermodynamic adhesion as λ_min → 0⁺ on any fixed positive-measure patch with positive Lebesgue-density core obeying a dyadic increment bound (and in expectation for stationary surfaces), alongside a three-moment full-contact energy sandwich. Direct 3D boundary-element and spectral simulations test all six laws and benchmark them against rough-contact and PDMS–nanodiamond datasets.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_3d_elastic_adhesion_laws/tree/main/lean

## Contents

- `paper/3d_elastic_adhesion_laws_v2.pdf`: the paper (v2, 31 pages).
- `paper/3d_elastic_adhesion_laws_v2.tex`: its LaTeX source.
- `paper/figures/fig1_virial_tabor_layer.pdf, paper/figures/fig2_topology_splitting.pdf, paper/figures/fig3_elliptical_jkr.pdf, paper/figures/fig4_rough_gagliardo_dalvi.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean files and documentation are copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier material retains its Apache License, Version 2.0. See [NOTICE](NOTICE) for the affected files and [LICENSE](LICENSE) for scope.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 21:58:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981605** (`2026-12-25 22:29:15 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:55:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981812** (`2026-12-27 08:07:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
