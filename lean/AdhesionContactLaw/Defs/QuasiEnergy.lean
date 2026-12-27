-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.HalfSpace

@[expose] public section

open MeasureTheory Set Real

namespace AdhesionContactLaw

/-- Outer capacity with the graph norm of the homogeneous half-order
space in dimension two. Only smallness and nullity of this capacity
are used. The critical Sobolev bound gives equivalence to the seminorm. -/
noncomputable def outerHalfCap (S : Set R2) : ENNReal :=
  ⨅ (O : Set R2) (_ : IsOpen O) (_ : S ⊆ O)
    (v : R2 → ℝ) (_ : FiniteField v) (_ : ∀ᵐ x ∂volume.restrict O, 1 ≤ v x),
      (eLpNorm v 4 volume)^2 + gagliardoEnergyENN univ v

def HalfQuasiContinuous (f : R2 → ℝ) : Prop :=
  ∀ ε : ENNReal, 0 < ε → ∃ O : Set R2, IsOpen O ∧ outerHalfCap O < ε ∧ ContinuousOn f Oᶜ

/-- The representative need not be Borel on an exceptional set. -/
def QuasiTrace (Ω : Set R2) (v g : R2 → ℝ) : Prop :=
  ∃ f : R2 → ℝ, f =ᵐ[volume] v ∧ HalfQuasiContinuous f ∧
    ∃ S : Set R2, outerHalfCap S = 0 ∧ ∀ x ∈ Ω \ S, f x = g x

noncomputable def quasiRough (E : ℝ) (Ω : Set R2) (h : R2 → ℝ) : ENNReal :=
  ⨅ (d : ℝ) (v : R2 → ℝ) (_ : FiniteField v)
    (_ : QuasiTrace Ω v (fun x => d-h x)), U_elENN E v

end AdhesionContactLaw
