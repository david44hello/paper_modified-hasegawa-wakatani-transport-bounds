/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Modes
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.StrainTransform

/-- The real Dirichlet series at three, indexed from one. -/
def zetaThree := ∑' i : ℕ, 1 / (↑(i+1):ℝ)^3

/-- The inverse power with exponent n + 1/2. -/
def kernel (n : ℕ) (k x : ℝ) :=
  1 / ((x^2+k^2)^n * √(x^2+k^2))

def profile (k x : ℝ) := k^2*x^2 * kernel 2 k x

/-- The hyperbolic integral fixes the convention for the modified Bessel function K. -/
def integrand (n : ℕ) (z v : ℝ) :=
  Real.exp (-z*Real.cosh v) * Real.cosh (↑n*v)

def K (n : ℕ) (z : ℝ) := ∫ v in Ioi (0:ℝ), integrand n z v

/-- Angular frequency convention with no factor of 2π in the exponent. -/
def oscillation (ω x : ℝ) : ℂ := Complex.exp (-Complex.I * ↑ω * ↑x)
def transform (f : ℝ → ℝ) (ω : ℝ) :=
  ∫ x : ℝ, (f x:ℂ) * oscillation ω x

end Transport.StrainTransform
end
