-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

open MeasureTheory UnitAddTorus

namespace AdhesionContactLaw

attribute [local instance] instMeasureSpaceUnitAddCircle

/-!
# Periodic 2-Torus Fractional Sobolev Definitions (`TorusDefs.lean`)

Pure definitions for the unit 2-torus $\mathbb{T}_1^2 = (\mathbb{R}/\mathbb{Z})^2$,
its $L^2$ Hilbert space, angular frequency magnitude $|\mathbf{q}_{\mathbf{m}}| = 2\pi\|\mathbf{m}\|$,
unit-torus elastic energy $U_{\mathrm{el},1}[u]$, and squared $H^{1/2}(\mathbb{T}_1^2)$ norm.
-/

/-- Discrete 2D torus index $\mathbb{Z}^2 = (\mathrm{Fin}\ 2 \to \mathbb{Z})$. -/
abbrev TorusIdx := Fin 2 → ℤ

/-- Unit 2-torus $\mathbb{T}_1^2 = (\mathbb{R}/\mathbb{Z})^2$. -/
abbrev Torus2 := UnitAddTorus (Fin 2)

/-- Complex Hilbert space $L^2(\mathbb{T}_1^2; \mathbb{C})$ with unit Haar measure. -/
noncomputable abbrev TorusL2 := Lp ℂ 2 (volume : Measure Torus2)

/-- Angular frequency magnitude $|\mathbf{q}_{\mathbf{m}}| = 2\pi\sqrt{m_0^2 + m_1^2}$ on $\mathbb{T}_1^2$. -/
noncomputable def torusFreq (m : TorusIdx) : ℝ :=
  Real.sqrt ((2 * Real.pi * (m 0 : ℝ)) ^ 2 + (2 * Real.pi * (m 1 : ℝ)) ^ 2)

/-- Unit-torus elastic energy $U_{\mathrm{el},1}[u] = \frac{E^*}{4} \sum_{\mathbf{m}\in\mathbb{Z}^2}
|\mathbf{q}_{\mathbf{m}}| |\hat{u}(\mathbf{m})|^2$ on $L^2(\mathbb{T}_1^2)$. -/
noncomputable def U_el_torusL2 (E_star : ℝ) (u : TorusL2) : ℝ :=
  (E_star / 4) * ∑' m : TorusIdx, torusFreq m * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2

/-- Unit-torus squared $H^{1/2}$ norm $\|u\|_{H^{1/2}(\mathbb{T}_1^2)}^2 =
\sum_{\mathbf{m}\in\mathbb{Z}^2} (1 + |\mathbf{q}_{\mathbf{m}}|) |\hat{u}(\mathbf{m})|^2$. -/
noncomputable def torusHhalfNormSq (u : TorusL2) : ℝ :=
  ∑' m : TorusIdx, (1 + torusFreq m) * ‖mFourierCoeff (u : Torus2 → ℂ) m‖ ^ 2

end AdhesionContactLaw
