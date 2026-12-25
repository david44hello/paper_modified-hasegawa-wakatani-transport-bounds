/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.All
public import Transport.Defs.Parameters

@[expose] public section
noncomputable section
open Real
namespace Transport.Growth

def atViscosity (c : Params) (v : ℝ) : Params :=
  { c with μ := if 0 < v then v else c.μ, visc_pos := by split; assumption; exact c.visc_pos }

end Transport.Growth
end
