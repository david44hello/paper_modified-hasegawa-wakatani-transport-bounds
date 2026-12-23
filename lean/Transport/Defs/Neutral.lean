/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.All
public import Transport.Defs.Modes

@[expose] public section
noncomputable section
open Real Set
namespace Transport.Neutral

def characteristic (c : Params) (s k : ℝ) (z : ℂ) :=
  let L := z + (↑(c.D*s):ℂ)
  (s:ℂ)*L^2 + ↑(c.α*(1+s))*L + Complex.I*(k:ℂ)*c.G*c.α

def frequency (c : Params) (s k : ℝ) := -(k*c.G*c.α)/(2*c.D*s^2+c.α*(1+s))

def small (s k : ℝ) := 2*s^3/k

def stationary := (1+π^2)/2
def squareLimit (r t : ℝ) := (coupled r (π^2+t) (√t))^2

/-- h is the spacing of positive poloidal frequencies. -/
def tie (m : ℕ) (h : ℝ) : Prop :=
  lead (spectrum 1 (m*h)) (m*h) =
    lead (spectrum 1 ((m+1:ℝ)*h)) ((m+1:ℝ)*h)

end Transport.Neutral
end
