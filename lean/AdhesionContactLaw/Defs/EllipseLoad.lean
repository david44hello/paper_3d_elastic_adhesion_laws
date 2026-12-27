-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Ellipse

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Galin

/-- Pressure numerator divided by the edge square root on the unit disk.
The coefficient l supplies the constant mode. -/
noncomputable def disk (l c d X Y : ℝ) :=
  if X^2+Y^2 < 1 then
    (l + 3*c*(X^2+Y^2-2/3) + d*(X^2-Y^2))/√(1-(X^2+Y^2)) else 0

noncomputable def load (a b l c d : ℝ) (x : R2) :=
  (1/(a*b)) * disk l c d (x 0/a) (x 1/b)

/-- Unit-punch pressure on the ellipse of semiaxes a and ga. -/
noncomputable def unitPressure (E a g : ℝ) :=
  load a (g*a) (E*a/(2*ellipticK (1-g^2))) 0 0

/-- Coordinate at signed distance t from the rim along the inward unit
normal to the ellipse at (a cos θ, ga sin θ). -/
noncomputable def inwardPoint (a g θ t : ℝ) : R2 :=
  let N := √(1-(1-g^2)*cos θ^2)
  WithLp.toLp 2 ![a*cos θ-t*(g*cos θ/N),g*a*sin θ-t*(sin θ/N)]

end AdhesionContactLaw.Galin
