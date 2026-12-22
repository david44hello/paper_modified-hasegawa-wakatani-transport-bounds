/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Dome
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set
namespace Transport

namespace Onset

/-- Radial indices in sequences start at zero. -/
def effective (c : Params) (h η : ℝ) (i : ℕ) :=
  c.G+h-(if i=0 then η else 0)

def mixed (c : Params) (r s k g : ℝ) : ℂ :=
  Complex.ofReal (r*c.D*s^2-(1-r)*c.α) + Complex.I*Complex.ofReal (k*g/2)

/-- Real eigenvalues of a Hermitian two by two block, specified by the
two component equations with a nonzero eigenvector. -/
def eigenvalues (A B : ℝ) (z : ℂ) : Set ℝ :=
  {l | ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧
    (A:ℂ)*x+z*y = (l:ℂ)*x ∧ star z*x+(B:ℂ)*y = (l:ℂ)*y}

def unitEntry (c : Params) (r s k g : ℝ) :=
  mixed c r s k g / (↑(√(a c r s * b c r s)):ℂ)

def U (c : Params) (r k : ℝ) (n : ℕ → ℂ) (i : ℕ) :=
  √(a c r (spectrum (i+1) k))*‖n i‖

def V (c : Params) (r k : ℝ) (φ : ℕ → ℂ) (i : ℕ) :=
  √(b c r (spectrum (i+1) k))*‖φ i‖

/-- Extension of the local ceiling to zero excess for its right slope. -/
def ceiling (E K h : ℝ) := 1+root K h ^ 2/(2*(E+h)*h)

end Onset

namespace Drive

def total : ℝ := (B2.aE:ℝ)+B2.aQ
def ratio := (B2.aQ:ℝ)/total

def L (t : ℝ) :=
  let s := 493/50+t
  4*s*(1+4/5*(1+s))*(1+s)/((901/500)^2*t)

def lower (c : Params) : Params := {c with G := 57/20, drop_pos := by norm_num}
def upper (c : Params) : Params := {c with G := 16/5, drop_pos := by norm_num}

/-- Nonconstant slopes are scaled by ρ, the multiplier by ρ squared.
The weighted test function stays fixed. -/
def blend (ρ : ℝ) : Profile :=
  { B2.profile ρ with
    lam := (1-ρ)*total*(57/20)+ρ*B2.lam
    γ := ρ^2*B2.γ }

/-- The constant slopes at drives up to the lower endpoint. -/
def flat (c : Params) : Profile := {blend 0 with lam := total*c.G}

def dissipation (c : Params) (u : Fields) (t : ℝ) :=
  (B2.aE:ℝ)*(c.D*(projectedGrad c u.n t + normSq c (fluct c u.ζ) t) +
    c.α*normSq c (Lifted.w c u) t) + (B2.aQ:ℝ)*c.D*projectedGrad c (u.ζ-u.n) t

end Drive
end Transport
end
