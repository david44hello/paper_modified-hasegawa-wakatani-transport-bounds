/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Lifted
public import Transport.Defs.Balances

@[expose] public section
noncomputable section
open Set
namespace Transport.Edge

/-- A signed drop A gives either the density or potential-vorticity lift.
The two pieces meet when the layer width is one half. -/
def profile (A δ x : ℝ) := A*(1-x) + A*(x-(min x δ + max 0 (x-(1-δ)))/(2*δ))

def derivative (A δ x : ℝ) :=
  if x ≤ δ ∨ 1-δ ≤ x then -A/(2*δ) else 0

def band (δ : ℝ) (f : ℝ → ℝ) :=
  (∫ x in (0:ℝ)..δ, f x) + ∫ x in 1-δ..1, f x

/-- Signed convection integrated over both boundary layers.
The radial velocity is minus the poloidal derivative of the potential. -/
def convection (c : Params) (u : Fields) (f : Field) (δ t : ℝ) :=
  band δ (zonal c (fluct c f * (-dy u.φ)) t)

end Transport.Edge
end
