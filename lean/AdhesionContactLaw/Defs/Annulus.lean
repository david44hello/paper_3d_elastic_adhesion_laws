-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Core

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-- Unit-displacement rim rates of the radial energy model, defined via
the actual partial derivatives. No sign or derivative formula is built in. -/
noncomputable def outerRate (E b a : ℝ) :=
  deriv (fun r => K_ring E b r) a / (4*Real.pi*a)

noncomputable def innerRate (E b a : ℝ) :=
  -deriv (fun r => K_ring E r a) b / (4*Real.pi*b)

noncomputable def ringForce (E w b a : ℝ) := K_ring E b a * Real.sqrt (w / outerRate E b a)

end AdhesionContactLaw
