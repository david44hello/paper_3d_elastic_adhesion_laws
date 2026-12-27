-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Core

@[expose] public section

open MeasureTheory

namespace AdhesionContactLaw

/-- Complementary energies over the two Galin modes, with work evaluated
against the physical profile and elastic cost in the Fourier convention of §2.4.
No value for either integral or its optimum is part of the definition. -/
noncomputable def galinValue (E_star r1 r2 a g : ℝ) (c : ℝ × ℝ) : ℝ :=
    let p := galinPressure a (g * a) c.1 c.2
    (∫ x : R2, p x * (0 - ellipsoidProfile r1 r2 x)) -
      (1 / E_star) * ∫ k : R2, (1 / (2 * Real.pi) ^ 2) *
        (‖fourierTransform2D p k‖ ^ 2 / ‖k‖)

noncomputable def galinValues (E_star r1 r2 a g : ℝ) : Set ℝ :=
  Set.range (galinValue E_star r1 r2 a g)

/-- Tensile Mode-I coefficient at s = cos² θ in the Galin model.
Here b = ga and F is the tensile force. The radial coefficient is
normalized as in galinPressure. -/
noncomputable def edgeIntensity (a g F : ℝ) (c : ℝ × ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (a ^ 2 * (g*a))) *
    (F / (2 * Real.pi) - c.1 - c.2 * (2*s-1)) /
    Real.sqrt (Real.sqrt (1 - (1-g^2)*s))

/-- Rim energy release G = K_I²/(2E*) in the reduced surface model. -/
noncomputable def edgeRate (E_star a g F : ℝ) (c : ℝ × ℝ) (θ : ℝ) : ℝ :=
  edgeIntensity a g F c (Real.cos θ ^ 2) ^ 2 / (2 * E_star)

/-- Reduced elliptical energy at fixed displacement d and fixed aspect ratio g.
The flat-punch stiffness and mean height are the expressions of Theorem 3(b).
The zero-load term is the supremum over actual pressure fields above. -/
noncomputable def ellipsePotential (E_star w r1 r2 a g d lam : ℝ) : ℝ :=
  let K := Real.pi * E_star * a / ellipticK (1 - g ^ 2)
  let d0 := (a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹)
  sSup (galinValues E_star r1 r2 (lam * a) g) +
    (lam * K / 2) * (d - lam ^ 2 * d0) ^ 2 - w * (lam ^ 2 * (Real.pi * g * a ^ 2))

end AdhesionContactLaw
