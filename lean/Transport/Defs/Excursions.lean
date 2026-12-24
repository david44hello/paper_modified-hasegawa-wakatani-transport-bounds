/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Dirichlet

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Excursions

def clipped (c : Params) (u : Fields) : Field :=
  fun t x y => max (-c.G) (min (u.pv c t x y) 0)

def residual (c : Params) (u : Fields) : Field := Lifted.above c u - Lifted.below c u

/-- Values of the weak derivatives can be chosen to be zero on the level sets. -/
def upperPart (c : Params) (u : Fields) (F : Field) : Field :=
  fun t x y => if 0 < u.pv c t x y then F t x y else 0

def lowerPart (c : Params) (u : Fields) (F : Field) : Field :=
  fun t x y => if u.pv c t x y < -c.G then -F t x y else 0

def residualPart (c : Params) (u : Fields) (F : Field) : Field :=
  upperPart c u F - lowerPart c u F

def loss (c : Params) (u : Fields) (P : Params → Fields → Field → Field) :=
  normSq c (P c u (dx (u.pv c))) + normSq c (P c u (dy (u.pv c)))

def projectedLoss (c : Params) (u : Fields) :=
  normSq c (fluct c (residualPart c u (dx (u.pv c)))) +
  normSq c (fluct c (residualPart c u (dy (u.pv c))))

def sectionAt (f : Field) (t : ℝ) (z : ℝ × ℝ) := f t z.1 z.2

/-- Convergence in physical L² on one fundamental cell at the indicated time. -/
def Converges (c : Params) (t : ℝ) (F : ℕ → Field) (f : Field) : Prop :=
  MemLp (sectionAt f t) 2 (SkewFlux.measure c) ∧
  (∀ n, MemLp (sectionAt (F n) t) 2 (SkewFlux.measure c)) ∧
  Tendsto (fun n => ∫ z, (sectionAt (F n) t z - sectionAt f t z)^2 ∂SkewFlux.measure c)
    atTop (𝓝 0)

/-- The H¹ completion of smooth periodic fields with zero radial boundary
values. The same sequence approximates the value and both derivatives. -/
def ZeroTrace (c : Params) (t : ℝ) (f g h : Field) : Prop :=
  ∃ F : ℕ → Field, (∀ n, Dirichlet.SmoothZero c (F n)) ∧
    Converges c t F f ∧ Converges c t (fun n => dx (F n)) g ∧
    Converges c t (fun n => dy (F n)) h

def supportCell (f : Field) (t : ℝ) :=
  closure {z : ℝ × ℝ | z.1 ∈ Icc (0:ℝ) 1 ∧ sectionAt f t z ≠ 0}

def stored (c : Params) (u : Fields) (t : ℝ) :=
  (normSq c (Lifted.above c u) t + normSq c (Lifted.below c u) t)/2

end Transport.Excursions
end
