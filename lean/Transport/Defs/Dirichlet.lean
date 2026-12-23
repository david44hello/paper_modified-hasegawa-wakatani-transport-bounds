/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.SkewFlux
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Dirichlet
open SkewFlux

abbrev Partial (c : Params) := Space c →ₗ.[ℂ] Space c

/-- Smooth periodic functions vanishing at the two radial walls. Only the
time-zero slice is used in the completion, so time-independent functions suffice. -/
def SmoothZero (c : Params) (f : Field) : Prop :=
  smooth f ∧
  (∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (f t x) c.Ly) ∧
  ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0

/-- The complex field is stored as two real functions. Each indicated classical
derivative converges in the physical L² norm on the channel cell. -/
def Approximates (c : Params) (F G : ℕ → Field) (D : Field → Field) (v : Space c) : Prop :=
  ∃ V : ℕ → Space c, Tendsto V atTop (𝓝 v) ∧
    ∀ n, (V n : ℝ × ℝ → ℂ) =ᵐ[measure c] fun p =>
      sectionValue (D (F n)) 0 p + Complex.I * sectionValue (D (G n)) 0 p

/-- The H² completion of smooth periodic Dirichlet functions. One common
sequence approximates the function and all first and second derivatives.
The recorded outputs are the shifted negative Laplacian and the y derivative. -/
def Jet (c : Params) (v h y : Space c) : Prop :=
  ∃ F G : ℕ → Field, (∀ n, SmoothZero c (F n) ∧ SmoothZero c (G n)) ∧
    Approximates c F G id v ∧ Approximates c F G dy y ∧
    ∃ x xx xy yy : Space c, Approximates c F G dx x ∧
      Approximates c F G (fun f => dx (dx f)) xx ∧
      Approximates c F G (fun f => dx (dy f)) xy ∧
      Approximates c F G (fun f => dy (dy f)) yy ∧ h = v - xx - yy

/-- Graph of the shifted differential operator defined by physical derivatives. -/
def Realizes (c : Params) (A : Partial c) : Prop :=
  ∀ v h : Space c, (v,h) ∈ A.graph ↔ ∃ y, Jet c v h y

def Inverts (c : Params) (A : Partial c) (R : Operator c) : Prop :=
  ∀ v h : Space c, R h = v ↔ (v,h) ∈ A.graph

end Transport.Dirichlet
end
