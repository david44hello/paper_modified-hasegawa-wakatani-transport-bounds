/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.SharedSpectrum
public import Transport.Defs.Neutral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Real
namespace Transport.SingleMode

/-- Formal cubic calculation at the first radial mode and poloidal frequency two.
The functions here are ansatz fields and algebraic coefficients. -/
def s := π^2+4
def ω (c : Params) :=
  -(2*Neutral.linear c*c.α)/(2*c.D*s^2+c.α*(1+s))

def ρ (c : Params) : ℂ :=
  1 + (s:ℂ)*(↑(c.D*s)+Complex.I*↑(ω c))/c.α

def polynomial (c : Params) (G : ℝ) (z : ℂ) :=
  let L := z + ↑(c.D*s)
  L^2 + ↑(c.α*(1+1/s))*L + Complex.I*↑(2*c.α*G/s)

def slope (c : Params) : ℂ :=
  (-Complex.I*↑(2*c.α/s)) /
    (2*(Complex.I*↑(ω c)+↑(c.D*s))+↑(c.α*(1+1/s)))

def f (x : ℝ) := Real.sin (π*x)
def phase (w t y : ℝ) := Complex.exp (Complex.I*↑(2*y+w*t))
def wave (A : ℂ) (w t x y : ℝ) : ℂ := A*↑(f x)*phase w t y
def paired (A : ℂ) (w t x y : ℝ) := wave A w t x y + star (wave A w t x y)

def bracket (p q : ℝ → ℝ → ℂ) (x y : ℝ) :=
  deriv (fun z => p z y) x * deriv (q x) y - deriv (p x) y * deriv (fun z => q z y) x

def laplacian (p : ℝ → ℝ → ℂ) (x y : ℝ) :=
  deriv (deriv (fun z => p z y)) x + deriv (deriv (p x)) y

def quadraticFlux (a A : ℂ) := -2*a.im*‖A‖^2
def zonalFlux (a A : ℂ) (w t x : ℝ) :=
  (∫ y in (0:ℝ)..2*π,
    -(paired (a*A) w t x y * deriv (paired A w t x) y).re)/(2*π)

def meanProfile (ν Γ x : ℝ) := -Γ/(2*π*ν)*Real.sin (2*π*x)
def feedback (ν Γ : ℝ) (A : ℂ) (w t x y : ℝ) :=
  deriv (wave A w t x) y * ↑(deriv (meanProfile ν Γ) x)

def amplitudeScale (c : Params) := √(2*c.D*Neutral.linear c/(-2*(ρ c).im))
def smallParameter (E G : ℝ) := √((G-E)/E)
def nusselt (E G : ℝ) := 1+2*(1-E/G)

/-- Signed shell contribution at period 2π with the two signs paired. -/
def shell (c : Params) (u : Fields) (t : ℝ) (m : ℕ) :=
  let a : ℝ := if m=0 then 1 else 2
  a/(c.D*c.G) * (∫ x in (0:ℝ)..1, star (SkewFlux.yCoeff c u.n t m x) *
    (-Complex.I * (m:ℂ) * SkewFlux.yCoeff c u.φ t m x)).re

/-- Kinetic energy at one absolute frequency, with a single zonal copy. -/
def kinetic (c : Params) (u : Fields) (t : ℝ) (m : ℕ) :=
  let a : ℝ := if m=0 then 1 else 2
  let p := SkewFlux.yCoeff c u.φ t m
  a/2 * ∫ x in (0:ℝ)..1, (m:ℝ)^2*‖p x‖^2+‖deriv p x‖^2

end Transport.SingleMode
end
