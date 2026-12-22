/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Neutral
public import Transport.Defs.SkewFlux
public import Mathlib.Analysis.Convex.Function

@[expose] public section
noncomputable section
open Real Set
namespace Transport.Dome

/-- The limiting squared threshold at the discrete matching weight. -/
def F := Neutral.squareLimit (Neutral.matching (π^2+4))

/-- The rational lower bound at weight 6/13 for R at most 50. -/
def H (t : ℝ) :=
  let s := 197/20+t
  28*s*(13+6*s)*(1+s+s^2/50)/(169*t)

/-- Squared modulus of the mixed coefficient divided by four times the
product of the diagonal coefficients in the scalar test. -/
def ratio (c : Params) (ε s k : ℝ) :=
  (ε^2*c.G^2*k^2+c.α^2*(1+ε)^2)/(4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α))

def scaledDrive (c : Params) := c.α*c.G/c.D^2
def beta (c : Params) (ε : ℝ) := c.R^2/ε

def coupled (c : Params) (u : Fields) (r t : ℝ) :=
  (1-r)*energy c u t + r/2*normSq c (u.ζ-u.n) t

def weighted (c : Params) (u : Fields) (ε t : ℝ) :=
  (ε*normSq c u.n t + gradSq c u.φ t)/2

def diagonal (c : Params) (r s : ℝ) (q w : ℂ) :=
  ((1-r)/(1+s)+r)*c.D*s*‖q‖^2 + (1-r)*(c.α+c.D*s^2/(1+s))*‖w‖^2

/-- The two projected fields vanish at poloidal frequency zero. -/
def loss (c : Params) (u : Fields) (r t : ℝ) (z : SkewFlux.Index) :=
  diagonal c r (SkewFlux.eigenvalue c z)
    (SkewFlux.coeff c (SkewFlux.q c u) t z) (SkewFlux.coeff c (Lifted.w c u) t z)

def zonalLoss (c : Params) (u : Fields) (r t : ℝ) :=
  (1-r)*c.D*(gradSq c u.n t - projectedGrad c u.n t +
    (normSq c u.ζ t - normSq c (fluct c u.ζ) t)) +
    r*c.D*(gradSq c (u.ζ-u.n) t - projectedGrad c (u.ζ-u.n) t)

/-- The scalar family supplies no positive certified drive at a mode
where the radicand is nonpositive. The real square root then gives zero. -/
def scalarMode (c : Params) (ε s k : ℝ) :=
  √(4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α)-c.α^2*(1+ε)^2)/(ε*k)

def sampleR (i : Fin 150) := (55/1000:ℝ)*(190000/(55/1000:ℝ))^((i:ℝ)/149)
def sampleWeight (j : Fin 122) := (10:ℝ)^(((j:ℝ)-121)/20)

/-- The unrounded solid curve evaluates each infimum over modes first. -/
def solid (c : Params) :=
  max (Neutral.energy c (465/1000)) (⨆ j : Fin 122, threshold c (scalarMode c (sampleWeight j)))

end Transport.Dome
end
