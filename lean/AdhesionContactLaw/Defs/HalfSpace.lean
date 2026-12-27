-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Core

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- Concrete representatives of the real homogeneous half-order space.
See Brasco, Gómez-Castro and Vázquez, arXiv:2007.08000, Theorem 3.1,
p. 11, with s = 1/2, p = 2 and n = 2. -/
def FiniteField (v : R2 → ℝ) : Prop :=
  Measurable v ∧ MemLp v 4 volume ∧ gagliardoEnergyENN Set.univ v < ⊤

def openEllipse (a b : ℝ) := {x : R2 | (x 0/a)^2 + (x 1/b)^2 < 1}

/-- General Riesz representation in the elastic normalization. This
is an external input. Greco, arXiv:2302.12586, pp. 9–10, (2.4)–(2.6)
and (2.13)–(2.15), with dimension 2, order 1, q = 4/3 and load 2p/E.
The dual membership of an L^(4/3) load is (4.19) on p. 17 of
Lu, Moroz and Muratov, arXiv:1405.4949. No shape, pressure ansatz,
energy minimization or boundary values are supplied by this input. -/
def RieszHalfSpace : Prop :=
  ∀ E : ℝ, 0 < E → ∀ p : R2 → ℝ, Measurable p → MemLp p (4/3) volume →
  ∃ u : R2 → ℝ, FiniteField u ∧
    (∀ᵐ x ∂volume, u x = (1/(Real.pi*E)) * ∫ y : R2, p y / ‖x-y‖) ∧
    (∀ v : R2 → ℝ, FiniteField v → B_el E u v = ∫ y : R2, p y * v y)

/-- Unrestricted zero-load minimization over all finite-energy L⁴
displacements and all real indentation offsets. -/
noncomputable def unrestrictedEnergy (E : ℝ) (Ω : Set R2) (h : R2 → ℝ) : ENNReal :=
  ⨅ (d : ℝ) (v : R2 → ℝ) (_ : FiniteField v)
    (_ : ∀ᵐ x ∂volume.restrict Ω, v x = d-h x), U_elENN E v

end AdhesionContactLaw
