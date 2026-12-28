# Six Exact 3D Laws Break the JKR (1971) Smooth-Shape Barrier in Elastic Adhesion

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/BVXGV.XDGGZ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25704030  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25641596

## Abstract

While Hertz (1882) solved non-adhesive elliptical contact, exact closed-form laws for elastic adhesion have stayed almost wholly confined for over fifty years to smooth axisymmetric shapes (Kendall 1971, Johnson–Kendall–Roberts 1971, Derjaguin–Muller–Toporov 1975). Within small-strain three-dimensional linear elasticity and frictionless normal contact, we work directly from the surface Dirichlet-to-Neumann operator to prove six exact laws without axisymmetric, Gaussian-roughness, or independent-asperity approximations. Inner dilatations yield a cohesive Pohozaev–Virial identity requiring no derivatives of the displacement, producing related virial identities and inequalities for smooth finite-range cohesive, unilateral Signorini, bounded C² sharp-crack, periodic-cell, 21-constant anisotropic, and rigidly backed finite-thickness layer equilibria. An orthogonal energy decomposition establishes a universal ceiling for pinned C² rigid flat punches, proves on isotropic half-spaces that uniform edge fracture occurs only on a single circular disk and that every pinned concentric circular annulus detaches from its outer rim, and quantifies the exact cross-talk deficit capping the energy-balance splitting gain below N^(1/4). A nonnegative-square identity yields an aspect-ratio-dependent ceiling for dilation-subcritical elliptical patches strictly below the equivalent-sphere force for every ellipsoid with unequal principal curvatures, alongside an arbitrary-shape strength–fracture envelope. Finally, restricting the Gagliardo–Slobodeckij seminorm proves that, as the short-wavelength cutoff vanishes, roughness with Hurst exponent H ≤ 1/2 obeying a dyadic increment lower bound destroys zero-load thermodynamic adhesion on fixed patches of finite positive area. Direct boundary-element and spectral simulations test all six laws, with comparisons to published rough-contact and PDMS–nanodiamond datasets.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_3d_elastic_adhesion_laws/tree/main/lean

## Contents

- `paper/3d_elastic_adhesion_laws_v3.pdf`: the paper (v3, 36 pages).
- `paper/3d_elastic_adhesion_laws_v3.tex`: its LaTeX source.
- `paper/figures/fig1_elliptical_before_after.pdf, paper/figures/fig2_roughness_before_after.pdf, paper/figures/fig3_virial_tabor_layer.pdf, paper/figures/fig4_topology_splitting.pdf, paper/figures/fig5_elliptical_aspect_conv.pdf, paper/figures/fig6_rough_gagliardo_dalvi.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `third_party/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean files and documentation are copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier material retains its Apache License, Version 2.0 (see [third_party/Apache-2.0.txt](third_party/Apache-2.0.txt)). See [NOTICE](NOTICE) for the affected files and [LICENSE](LICENSE) for scope.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 21:58:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981605** (`2026-12-25 22:29:15 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:55:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981812** (`2026-12-27 08:07:35 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d_elastic_adhesion_laws/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 04:00:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981938** (`2026-12-28 04:27:09 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
