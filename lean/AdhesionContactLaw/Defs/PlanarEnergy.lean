-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Core
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- Closed planar annulus, including both boundary circles. -/
def planarRing (b a : ℝ) := {x : R2 | b ≤ ‖x‖ ∧ ‖x‖ ≤ a}

/-- The inverse-distance energy of a planar charge. The diagonal has
infinite cost, including for an atomic probability measure. -/
noncomputable def planarKernel (x y : R2) : ENNReal := (ENNReal.ofReal ‖x-y‖)⁻¹

noncomputable def planarEnergy (μ : Measure R2) : ENNReal :=
  ∫⁻ x, ∫⁻ y, planarKernel x y ∂μ ∂μ

noncomputable def planarInf (Ω : Set R2) : ENNReal :=
  ⨅ (μ : Measure R2) (_ : IsProbabilityMeasure μ) (_ : μ Ωᶜ = 0), planarEnergy μ

/-- Half-order capacity in the compactly supported continuously differentiable
test-function convention, with the factor 1/(4π) of (3.7)–(3.8) in
Muratov, Novaga and Ruffini, Conducting flat drops in a confining potential. -/
noncomputable def planarCap (Ω : Set R2) : ENNReal :=
  ⨅ (f : R2 → ℝ) (_ : ContDiff ℝ 1 f) (_ : HasCompactSupport f)
    (_ : ∀ x, Ω.indicator (fun _ => (1 : ℝ)) x ≤ f x),
      ENNReal.ofReal (1/(4*Real.pi)) * gagliardoEnergyENN Set.univ f

/-- Explicit external inputs for an annulus with 0 < b < a. The closed
annulus is compact of positive area with finite boundary length.
Muratov, Novaga and Ruffini, Conducting flat drops in a confining
potential, Lemma 10 (p. 7) and (3.6)–(3.8) (pp. 7–8). The first two
fields use only uniqueness, attainment and absolute continuity. The
last is the capacity identity in the test-function convention above.
The radial formula, symmetry and angular integral are not inputs. -/
structure PlanarCapacityInput (b a : ℝ) : Prop where
  equilibrium : ∃! μ : Measure R2, IsProbabilityMeasure μ ∧ μ (planarRing b a)ᶜ = 0 ∧
    planarEnergy μ = planarInf (planarRing b a)
  density : ∀ μ : Measure R2, IsProbabilityMeasure μ → μ (planarRing b a)ᶜ = 0 →
    planarEnergy μ = planarInf (planarRing b a) → μ ≪ volume
  capacity : planarCap (planarRing b a) =
    ENNReal.ofReal (2*Real.pi) / planarInf (planarRing b a)

/-- Positive density specialization of Coulomb duality. For a finite
absolutely continuous measure its density is integrable. Lu, Moroz and
Muratov, arXiv:1405.4949, p. 17, (4.16)–(4.18), give the dual functional
and squared norm for any density of finite absolute Coulomb energy.
The inequality is the dual norm bound with the Gagliardo normalization
on p. 15. For the concrete L⁴ domain see Brasco, Gómez-Castro and
Vázquez, arXiv:2007.08000, Theorem 3.1, p. 11. No obstacle is involved. -/
def CoulombDualEstimate : Prop :=
  ∀ (μ : Measure R2) [IsFiniteMeasure μ], μ ≪ volume → planarEnergy μ < ⊤ →
    ∀ f : R2 → ℝ, Measurable f → MemLp f 4 volume → gagliardoEnergyENN Set.univ f < ⊤ →
      Integrable f μ ∧
      (∫ x, f x ∂μ)^2 ≤ ((planarEnergy μ).toReal / (2*Real.pi)) *
        ((gagliardoEnergyENN Set.univ f).toReal / (4*Real.pi))

end AdhesionContactLaw
