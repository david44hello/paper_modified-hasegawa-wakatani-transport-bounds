/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Archive

@[expose] public section
noncomputable section
namespace Transport.Reduced

/-- The constants below specialize Appendix B.3 to the B5 profile.
The positive radial index of coordinate i is i+1. -/
def b := (2:ℝ) + amplitude (Archive.reduced.profile 1).b

def C (s : ℝ) := (s/1000 + (1+1/s)/10)/2
def Dq (s : ℝ) := s/1000 + 6426/1000000

def mulSlope (N : ℕ) (q : ℕ → ℂ) (i : ℕ) :=
  2*q i + cosAction (Archive.reduced.profile 1).b N q i

/-- The adjoint of the mixed block applied to q. The inverse spectrum
acts after the multiplication by the slope. -/
def adjoint (k : ℝ) (N : ℕ) (q : ℕ → ℂ) (i : ℕ) :=
  -(q i)/40 - Complex.I * (↑(k/spectrum (i+1) k) : ℂ) * mulSlope N q i

def minimizing (k : ℝ) (N : ℕ) (q : ℕ → ℂ) (i : ℕ) :=
  -(adjoint k N q i) / (C (spectrum (i+1) k) : ℂ)

def mass (N : ℕ) (q : ℕ → ℂ) := ∑ i ∈ Finset.range N, ‖q i‖^2

def loss (k : ℝ) (N M : ℕ) (q : ℕ → ℂ) :=
  ∑ i ∈ Finset.range M, ‖adjoint k N q i‖^2 / C (spectrum (i+1) k)

def diagonal (k : ℝ) (N : ℕ) (q : ℕ → ℂ) :=
  ∑ i ∈ Finset.range N, Dq (spectrum (i+1) k) * ‖q i‖^2

/-- Schur complement after minimizing over the vorticity z = n+q. -/
def H (k : ℝ) (N : ℕ) (q : ℕ → ℂ) := diagonal k N q - loss k N N q

def margin (sq sz t : ℝ) :=
  Dq sq - (1/40 + b*t)^2 / ((sz/1000 + 1/10)/2)

def outer := margin (spectrum 1 37) (spectrum 1 37) (1/37)

def radial (k : ℝ) :=
  margin (spectrum 65 k) (spectrum 49 k) (k / spectrum 49 k)

/-- Keep the first 64 rows and their interactions, using 80 intermediate
vorticity modes and 96 PV modes. The last 32 coordinates receive the
radial lower bound in place of the high block. -/
def augmented (k : ℝ) (q : ℕ → ℂ) :=
  diagonal k 64 q - (loss k 96 80 q - loss k 96 80 (high 64 q)) +
    radial k * mass 96 (high 64 q)

end Transport.Reduced
end
