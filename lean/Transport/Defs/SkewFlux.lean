/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.All
public import Transport.Defs.Lifted
public import Transport.Defs.Onset
public import Transport.Defs.WeightedBounds
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.SkewFlux

def sectionValue (f : Field) (t : ℝ) (z : ℝ × ℝ) : ℂ := ↑(f t z.1 z.2)
def Represents (c : Params) (v : Space c) (f : Field) (t : ℝ) : Prop :=
  (v : ℝ × ℝ → ℂ) =ᵐ[measure c] sectionValue f t

def pairing (c : Params) (v w : Space c) := (inner ℂ v w).re/c.Ly

def q (c : Params) (u : Fields) := fluct c (u.ζ-u.n)
def coeff (c : Params) (f : Field) (t : ℝ) := coefficient c (sectionValue f t)

def yCoeff (c : Params) (f : Field) (t : ℝ) (m : ℤ) (x : ℝ) :=
  fourierCoeffOn c.period_pos (fun y => (f t x y:ℂ)) m

def modalFlux (c : Params) (u : Fields) (t : ℝ) (m : ℕ) :=
  let l := (m:ℤ)+1
  (∫ x in (0:ℝ)..1, star (yCoeff c u.n t l x) *
    (-Complex.I * ↑(waveNumber c l) * yCoeff c u.φ t l x)).re

end Transport.SkewFlux
end
