/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Dome
public import Transport.Defs.Growth
public import Transport.Defs.Generator
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Real Set
namespace Transport.Variation

def scale (a : ℝ) (u : Fields) : Fields := ⟨a • u.φ, a • u.n⟩

/-- Left side minus right side in the two evolution equations.
Vorticity is computed from the potential, including after scaling. -/
def vorticity (c : Params) (u : Fields) : Field := fun t x y =>
  dt u.ζ t x y + jac u.φ u.ζ t x y -
    (c.α*fluct c (u.φ-u.n) t x y + c.μ*lap u.ζ t x y)

def density (c : Params) (u : Fields) : Field := fun t x y =>
  dt u.n t x y + jac u.φ u.n t x y -
    (c.α*fluct c (u.φ-u.n) t x y + c.D*lap u.n t x y - c.G*dy u.φ t x y)

def firstV (c : Params) (u : Fields) : Field := fun t x y =>
  dt u.ζ t x y - (c.α*fluct c (u.φ-u.n) t x y + c.μ*lap u.ζ t x y)

def firstN (c : Params) (u : Fields) : Field := fun t x y =>
  dt u.n t x y - (c.α*fluct c (u.φ-u.n) t x y + c.D*lap u.n t x y - c.G*dy u.φ t x y)

/-- Vanishing first variation at conduction along a real direction. -/
def Linearized (c : Params) (u : Fields) : Prop :=
  ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
    HasDerivAt (fun a => vorticity c (scale a u) t x y) 0 0 ∧
    HasDerivAt (fun a => density c (scale a u) t x y) 0 0

/-- Real part of a temporal exponential times a normalized sine–Fourier mode.
A complex amplitude retains both quadratures. -/
def carrier (j : ℕ) (k : ℝ) (z A : ℂ) : Field := fun t x y =>
  (A * Complex.exp (z*t + Complex.I*↑(k*y)) * ↑(√2 * Real.sin (j*π*x))).re

def mode (j : ℕ) (k : ℝ) (z a b : ℂ) : Fields :=
  ⟨carrier j k z a, carrier j k z b⟩

/-- The contribution of one non-zonal mode to the weighted energy derivative. -/
def rate (c : Params) (ε s k : ℝ) (n φ : ℂ) :=
  ε*c.G*(-(star n*(Complex.I*k*φ)).re) - ε*c.D*s*‖n‖^2 - c.μ*s^2*‖φ‖^2 +
    c.α*(star (φ-(ε:ℂ)*n)*(n-φ)).re

def Nonpositive (c : Params) (ε : ℝ) : Prop :=
  allModes c (fun s k => ∀ n φ : ℂ, rate c ε s k n φ ≤ 0)

end Transport.Variation
end
