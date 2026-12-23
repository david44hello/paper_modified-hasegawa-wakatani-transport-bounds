/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SchurRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Transport.Proofs.Parity

/-- The parity is taken on the zero-based radial index. The even and odd
coordinates within each pair are density and potential vorticity respectively. -/
def radial (par t : ℕ) := 2*(t/2)+par

def evenHarmonics (P : Profile) : Prop :=
  (∀ e ∈ P.a, e.1 % 2 = 0) ∧ (∀ e ∈ P.b, e.1 % 2 = 0) ∧ (∀ e ∈ P.p, e.1 % 2 = 0)

def common (P : Profile) (c : Params) (s : ℝ) :=
  P.aE*P.cφ*(c.D+c.α/s^2) + P.cζ*(c.D*s+c.α/s)

def extra (P : Profile) (c : Params) (s : ℝ) :=
  P.cζ*c.α + P.aE*c.α*(1+P.cφ)/s

def speed (P : Profile) (c : Params) (x i j : ℕ) :=
  if x = 0 then P.aE*cosEntry P.a i j + (if i = j then -P.aE*c.G+P.lam/2 else 0)
  else P.aQ*cosEntry P.b i j + (if i = j then P.aQ*c.G else 0)

def diag (P : Profile) (c : Params) (k : ℝ) (L : ℕ) (m : ℝ) (par t : ℕ) : ℝ :=
  let i := radial par t
  let s := spectrum (i+1) k
  if i < L then
    if t % 2 = 0 then P.aE*(c.D*s+c.α) + common P c s + extra P c s
    else P.aQ*c.D*s + common P c s + P.γ*(1+cosEntry P.p i i)
  else m

/-- Only entries with t < u are used. A row at or beyond the cut has no
upper entries. An entry crossing the cut keeps the original coefficients. -/
def off (P : Profile) (c : Params) (k : ℝ) (L par t u : ℕ) : ℂ :=
  let i := radial par t
  let j := radial par u
  let s := spectrum (i+1) k
  let r := spectrum (j+1) k
  let x := t % 2
  let y := u % 2
  if i < L then
    ⟨if i = j then common P c s + extra P c s/2
      else if x = 1 ∧ y = 1 then P.γ*cosEntry P.p i j else 0,
     k*(speed P c x i j/r - speed P c y i j/s)⟩
  else 0

end Transport.Proofs.Parity
