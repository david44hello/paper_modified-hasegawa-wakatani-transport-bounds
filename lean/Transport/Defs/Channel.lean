/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.All
public import Transport.Defs.Parameters
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology
namespace Transport

def Fields.totalDensity (u : Fields) (c : Params) : Field :=
  fun t x y => c.G*(1-x) + u.n t x y
def Fields.pv (u : Fields) (c : Params) : Field := u.ζ - u.totalDensity c

end Transport
end
