/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Master

@[expose] public section
noncomputable section
open Real
namespace Transport

def amplitude (a : Harmonics) := (a.map (fun e => |e.2|)).sum

def Profile.Band (P : Profile) (d : ℕ) : Prop :=
  (∀ e ∈ P.a, e.1 ≤ d) ∧ (∀ e ∈ P.b, e.1 ≤ d) ∧ (∀ e ∈ P.p, e.1 ≤ d)

def Profile.commonLoss (P : Profile) (c : Params) (s : ℝ) :=
  P.aE*P.cφ*c.D + P.cζ*c.D*s

/-- The lower bound uses s as a lower bound on the Laplace eigenvalues
and t as an upper bound on the ratio of wavenumber to eigenvalue. -/
def Profile.tailA (P : Profile) (c : Params) (s t : ℝ) :=
  P.aE*(c.D*s+c.α) + P.commonLoss c s + P.cζ*c.α - 2*t*(P.aE*amplitude P.a)

def Profile.tailB (P : Profile) (c : Params) (s t : ℝ) :=
  P.aQ*c.D*s + P.γ*(1-amplitude P.p) + P.commonLoss c s - 2*t*(P.aQ*amplitude P.b)

def Profile.tailC (P : Profile) (c : Params) (s t : ℝ) :=
  P.commonLoss c s + P.cζ*c.α/2 + P.aE*c.α*(1+P.cφ)/(2*s) +
    t*(|-P.aE*c.G+P.lam/2-P.aQ*c.G| + P.aE*amplitude P.a + P.aQ*amplitude P.b)

def Profile.TailTest (P : Profile) (c : Params) (s t : ℝ) : Prop :=
  0 < P.tailA c s t ∧ 0 < P.tailB c s t ∧ P.tailC c s t ^ 2 < P.tailA c s t * P.tailB c s t

def Profile.tailMargin (P : Profile) (c : Params) (s t : ℝ) :=
  (P.tailA c s t * P.tailB c s t - P.tailC c s t ^ 2) / (P.tailA c s t + P.tailB c s t)

def high (J : ℕ) (v : ℕ → ℂ) (i : ℕ) := if i < J then 0 else v i

def modeMass (N : ℕ) (n q : ℕ → ℂ) :=
  ∑ i ∈ Finset.range N, (‖n i‖^2 + ‖q i‖^2)

/-- Preserve the low block and every crossing term. Replace the block
on the last d radial coordinates by the tail margin times the identity. -/
def Profile.augmented (P : Profile) (c : Params) (k : ℝ) (J d : ℕ) (margin : ℝ)
    (n q : ℕ → ℂ) :=
  P.block c k (J+d) n q - P.block c k (J+d) (high J n) (high J q) +
    margin * modeMass (J+d) (high J n) (high J q)

def Profile.LowTest (P : Profile) (c : Params) (k : ℝ) (J d : ℕ) : Prop :=
  let s := spectrum (J+1) k
  P.TailTest c s (k/s) ∧
    ∀ n q, 0 ≤ P.augmented c k J d (P.tailMargin c s (k/s)) n q

/-- At period 2π the admissible positive frequencies are the positive integers. -/
def Profile.FiniteTests (P : Profile) (c : Params) (J K d : ℕ) : Prop :=
  P.Band d ∧ P.TailTest c (spectrum 1 (↑(K+1))) (1/(↑(K+1))) ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ K → P.LowTest c m J d

end Transport
end
