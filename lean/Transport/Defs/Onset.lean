/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.All
public import Transport.Defs.Master
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Onset

/-- Input indices i are zero based. The density and potential have sine
coefficients n and φ. Potential vorticity is in the coordinates of Profile.block. -/
def pv (k : ℝ) (n φ : ℕ → ℂ) (i : ℕ) :=
  -(spectrum (i+1) k:ℂ)*φ i-n i

def Domain (k : ℝ) (n φ : ℕ → ℂ) : Prop :=
  Summable (fun i => spectrum (i+1) k * ‖n i‖^2) ∧
  Summable (fun i => spectrum (i+1) k ^ 3 * ‖φ i‖^2)

end Transport.Onset
end
