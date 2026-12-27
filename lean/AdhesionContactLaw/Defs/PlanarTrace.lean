-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.ShapeInput
public import AdhesionContactLaw.Defs.TraceEnergy

@[expose] public section

open MeasureTheory Set Real

namespace AdhesionContactLaw

noncomputable def normalizedPotential (μ : Measure R2) (x : R2) :=
  planarPotential μ x / (planarEnergy μ).toReal

/-- External potential-theory input for a compact set of positive area
with finite boundary length. Muratov, Novaga and Ruffini, Conducting flat
drops in a confining potential, p. 8, (3.8)–(3.12). This specifies the
trace and homogeneous norm of the normalized inverse-distance potential.
The concrete L⁴ description uses Brasco, Gómez-Castro and Vázquez,
Theorem 3.1, p. 11. -/
def PlanarTraceInput (Ω : Set R2) : Prop :=
  ∀ μ : Measure R2, IsProbabilityMeasure μ → μ Ωᶜ = 0 → planarEnergy μ = planarInf Ω →
    FiniteField (normalizedPotential μ) ∧
    (∀ᵐ x ∂volume.restrict Ω, normalizedPotential μ x = 1) ∧
    ENNReal.ofReal (1/(4*Real.pi)) * gagliardoEnergyENN univ (normalizedPotential μ) = planarCap Ω

def openRing (b a : ℝ) := {x : R2 | b < ‖x‖ ∧ ‖x‖ < a}

/-- Half-order outward quotient of a displacement at either circular rim. -/
noncomputable def openingQuotient (u : R2 → ℝ) (r orientation θ t : ℝ) : ℝ :=
  (u (rimPoint (r+orientation*t) θ) - u (rimPoint r θ)) / √t

end AdhesionContactLaw
