-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.PlanarEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

noncomputable def planarPotential (μ : Measure R2) (x : R2) :=
  ∫ y : R2, ‖x-y‖⁻¹ ∂μ

noncomputable def rimPoint (r θ : ℝ) : R2 := WithLp.toLp 2 ![r*cos θ,r*sin θ]

/-- Difference quotient in the outward direction. Use orientation 1
for the outer boundary and -1 for the inner boundary. -/
noncomputable def normalQuotient (μ : Measure R2) (r orientation θ t : ℝ) : ℝ :=
  (planarPotential μ (rimPoint (r+orientation*t) θ) -
    planarPotential μ (rimPoint r θ)) / √t

/-- The boundary variation of the *minimum planar Riesz energy*, specialized
to the two circular boundary components. Muratov, Novaga and Ruffini,
Conducting flat drops in a confining potential, Theorem 7, PDF p. 6,
(2.18)–(2.20). Increase either radius at speed one, leaving the other
fixed. The outward speeds are respectively +1 and -1. A smooth radial
cutoff equal to one near the moving circle and zero near the other
circle and the origin extends the velocity. Arc length is radius times
the angular differential. No trace symmetry or elastic rate is supplied. -/
def PlanarShapeInput (b a : ℝ) : Prop :=
  ∀ μ : Measure R2, IsProbabilityMeasure μ → μ (planarRing b a)ᶜ = 0 →
    planarEnergy μ = planarInf (planarRing b a) →
    ∃ τo τi : ℝ → ℝ,
      (∀ θ, Tendsto (normalQuotient μ a 1 θ) (𝓝[>] 0) (𝓝 (τo θ))) ∧
      (∀ θ, Tendsto (normalQuotient μ b (-1) θ) (𝓝[>] 0) (𝓝 (τi θ))) ∧
      HasDerivAt (fun A => (planarInf (planarRing b A)).toReal)
        (-(1/8) * (a * ∫ θ in (0:ℝ)..2*Real.pi, τo θ ^ 2)) a ∧
      HasDerivAt (fun B => (planarInf (planarRing B a)).toReal)
        ((1/8) * (b * ∫ θ in (0:ℝ)..2*Real.pi, τi θ ^ 2)) b
end AdhesionContactLaw
