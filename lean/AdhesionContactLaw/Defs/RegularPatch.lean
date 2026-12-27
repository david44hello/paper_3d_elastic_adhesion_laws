-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.PlanarTrace

@[expose] public section

open MeasureTheory Set Real

namespace AdhesionContactLaw

/-- Half-order extension property of an open Lipschitz set with bounded
boundary. Di Nezza, Palatucci and Valdinoci, arXiv:1104.4345, Theorem
5.4 (p. 36), with the whole-space Sobolev embedding after (6.21),
p. 46, dimension two, s = 1/2 and p = 2. -/
def ExtensionInput (Ω : Set R2) : Prop :=
  ∀ f : R2 → ℝ, MemLp f 2 (volume.restrict Ω) → gagliardoEnergyENN Ω f < ⊤ →
    ∃ v : R2 → ℝ, FiniteField v ∧ v =ᵐ[volume.restrict Ω] f

/-- Potential theory on the closure of a bounded regular open set with
positive area and finite boundary length. Muratov, Novaga and Ruffini,
Conducting flat drops in a confining potential, Lemma 10, pp. 7–8,
(3.3) and (3.6)–(3.12). Only existence is used. The equilibrium charges
no boundary, hence is concentrated on the open set. -/
structure PatchInput (Ω : Set R2) : Prop where
  equilibrium : ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ Ωᶜ = 0 ∧ μ ≪ volume ∧
    planarEnergy μ = planarInf (closure Ω)
  capacity : planarCap (closure Ω) = ENNReal.ofReal (2*Real.pi) / planarInf (closure Ω)
  trace : PlanarTraceInput (closure Ω)

end AdhesionContactLaw
