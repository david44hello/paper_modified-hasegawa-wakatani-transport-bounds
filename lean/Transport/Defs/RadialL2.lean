/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.All
public import Transport.Defs.Onset
public import Transport.Defs.WeightedBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.RadialL2

/-- The physical sine frequency is one more than the coefficient index. -/
def sine (i : ℕ) (x : ℝ) : ℂ := ↑(√2 * Real.sin ((↑(i+1):ℝ)*π*x))

def truncation (v : ℝ → ℂ) (N : ℕ) := Weight.polynomial N (Onset.sineCoeff v)
def quadratic (p : ℝ → ℝ) (v : ℝ → ℂ) := ∫ x in (0:ℝ)..1, p x * ‖v x‖^2
def term (d : ℕ → ℝ) (v : ℝ → ℂ) (i : ℕ) := d (i+1)*‖Onset.sineCoeff v i‖^2

/-- Comparison on every complex L² test function, without a boundary condition. -/
def Comparison (p : ℝ → ℝ) (γ : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ (v : ℝ → ℂ), MemLp v 2 measure →
    Integrable (fun x => p x * ‖v x‖^2) measure ∧
    Summable (term d v) ∧ (∑' i, term d v i) ≤ γ * quadratic p v

end Transport.RadialL2
end
