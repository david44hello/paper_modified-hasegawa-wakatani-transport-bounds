/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Modes

@[expose] public section
noncomputable section
open Real
namespace Transport

/-- Radial velocity at a fixed poloidal mode from the sine coefficient of potential. -/
def velocityTerm (k x : ℝ) (φ : ℕ → ℂ) (i : ℕ) : ℂ :=
  -Complex.I * (k : ℂ) * ((√2 * sin ((↑(i+1) : ℝ)*π*x) : ℝ) : ℂ) * φ i

end Transport
end
