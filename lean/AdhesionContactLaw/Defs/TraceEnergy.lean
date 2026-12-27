-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.HalfSpace

@[expose] public section

open MeasureTheory Set Real

namespace AdhesionContactLaw

def closedEllipse (a b : ℝ) := {x : R2 | (x 0/a)^2 + (x 1/b)^2 ≤ 1}

/-- All elastic energies at prescribed displacement. The comparison
fields have finite energy on the whole plane. Only the trace is fixed. -/
def traceValues (E : ℝ) (Ω : Set R2) (h : R2 → ℝ) (d : ℝ) : Set ℝ :=
  {y | ∃ v : R2 → ℝ, FiniteField v ∧
    (∀ᵐ x ∂volume.restrict Ω, v x = d-h x) ∧ U_el E v = y}

/-- Elastic infimum minus adhesion work, evaluated at the actual patch area. -/
noncomputable def patchPotential (E w : ℝ) (Ω : Set R2) (h : R2 → ℝ) (d : ℝ) : ℝ :=
  sInf (traceValues E Ω h d) - w * volume.real Ω

end AdhesionContactLaw
