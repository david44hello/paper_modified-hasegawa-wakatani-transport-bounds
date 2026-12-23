/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.OnsetSteps

@[expose] public section
noncomputable section
open Real
namespace Transport.Exchange

/-- One potential mode and two density modes on the channel of period 2π. -/
def potential : Field := fun _ x y => Real.sin (π*x)*Real.cos y
def low : Field := fun _ x _ => Real.sin (π*x)
def high : Field := fun _ x y => Real.sin (2*π*x)*Real.sin y
def sample : Fields := ⟨potential, low+high⟩

/-- A line in the direction of the nonlinear density term at the sample.
The parameter measures displacement, not the time of a solution. -/
def displaced (a : ℝ) : Field := sample.n - a • jac sample.φ sample.n

end Transport.Exchange
end
