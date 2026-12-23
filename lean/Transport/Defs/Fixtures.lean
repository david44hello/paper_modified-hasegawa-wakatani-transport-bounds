/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.All
public import Transport.Defs.Parameters

@[expose] public section
namespace Transport

def Fixture.den (f : Fixture) := (f.aE+f.aQ)*f.G - f.lam

def slopeCost (a : List (ℕ × ℚ)) := (a.map (fun u => u.2^2)).sum / 2

def Fixture.objective (f : Fixture) :=
  1 + (f.aE*slopeCost f.a + f.aQ*slopeCost f.b + f.γ*f.G^2/(4*f.ν))/(f.G*f.den)

/-- Arithmetic only. A positive floor and a rounded objective do not decide
the sign of the modal matrices. -/
def Fixture.Arithmetic (f : Fixture) : Prop :=
  0 < f.G ∧ 0 < f.ν ∧ 0 < f.α ∧
  0 ≤ f.aE ∧ 0 ≤ f.aQ ∧ 0 ≤ f.cφ ∧ 0 ≤ f.cζ ∧ 0 ≤ f.γ ∧
  f.den = f.G ∧ 0 < f.floor ∧ f.floor ≤ 1 - (f.p.map (fun u => |u.2|)).sum ∧
  f.objective = f.exactValue ∧ f.exactValue ≤ f.ceiling

end Transport
