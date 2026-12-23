/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.WeightedBounds

@[expose] public section
noncomputable section
open Real Set
namespace Transport.Example

/-- Eight-cosine analytical bound for the total Nusselt number. -/
def weighted (c : Params) := 1 + (8283/10000)*c.G^2*Weight.B c/(4*c.D)

/-- A six-place decimal ceiling, with error strictly less than one unit
in the last place. The exact analytical expression is x. -/
def upward (x b : ℝ) : Prop := b - 1/1000000 < x ∧ x ≤ b

/-- Gain to two decimal places. The strict interval covers both the
displayed numbers and the ratio before rounding. -/
def gain (f : Fixture) (b r : ℝ) : Prop :=
  (∀ x ∈ Ioc (b-1/1000000) b, x / (f.exactValue:ℝ) ∈ Ioo (r-1/200) (r+1/200)) ∧
  b / (f.ceiling:ℝ) ∈ Ioo (r-1/200) (r+1/200)

end Transport.Example
end
