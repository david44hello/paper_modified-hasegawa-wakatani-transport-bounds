/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Lifted
public import Transport.Defs.WeightedBounds

@[expose] public section
noncomputable section
open Real
namespace Transport.Variant

/-- The kinetic test uses viscosity μ in the spectral denominator even
when the actual density equation has a different diffusion coefficient.
The replacement below is only for evaluating scalar functions of parameters. -/
def viscous (c : Params) : Params := { c with D := c.μ, diff_pos := c.visc_pos }

def best (c : Params) :=
  c.α/2 * Weight.factor (viscous c) (Weight.maximumAt (viscous c))

def eta (c : Params) := c.d * √(best c*c.G/c.D)
def ceiling (c : Params) := 1 + best c*c.G/(4*c.D*(1-eta c)^2)

def Q (c : Params) (u : Fields) := avg (normSq c (fluct c (u.pv c)))
def K (c : Params) (u : Fields) (t : ℝ) := gradSq c u.φ t / 2

/-- The viscosity-only majorant at radial index j and squared frequency t. -/
def majorant (c : Params) (j : ℕ) (t : ℝ) :=
  √3*c.α/(4*π*c.D) * (π^2/3+t) / (((j:ℝ)*π)^2+t)^2

end Transport.Variant
end
