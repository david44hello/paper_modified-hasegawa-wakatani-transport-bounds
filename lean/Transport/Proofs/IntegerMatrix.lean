/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ShortPlan
public import Transport.Proofs.ParityDecomposition
public import Transport.Proofs.SchurCompare

@[expose] public section
namespace Transport.Proofs.Grid
open RationalTest

/-- Exact scaled coefficients are used only after the denominator test. -/
def units (x : ℚ) : ℤ := ((scale:ℚ)*x).num

def exactUnits (x : ℚ) : Bool := decide ((units x:ℚ) = scale*x)

def harmonics (w : ℚ) (a : List (ℕ × ℚ)) (i j : ℕ) : ℤ :=
  (a.map fun e =>
    (if i-j+(j-i) = e.1 then units (w*e.2/2) else 0) -
    (if i+j+2 = e.1 then units (w*e.2/2) else 0)).sum

def harmonicsExact (w : ℚ) (a : List (ℕ × ℚ)) :=
  a.all fun e => exactUnits (w*e.2/2)

def exactData (f : Fixture) : Bool :=
  exactUnits (f.aE*f.ν) && exactUnits (f.aQ*f.ν) && exactUnits (f.aE*f.α) &&
  exactUnits (f.aE*f.cφ*f.ν) && exactUnits (f.aE*f.cφ*f.α) && exactUnits (f.cζ*f.ν) &&
  exactUnits (f.cζ*f.α) && exactUnits (f.aE*f.α*(1+f.cφ)) && exactUnits f.γ &&
  exactUnits (-f.aE*f.G+f.lam/2) && exactUnits (f.aQ*f.G) &&
  harmonicsExact f.aE f.a && harmonicsExact f.aQ f.b && harmonicsExact f.γ f.p

/-- Lower endpoint of the scaled eigenvalue. -/
def eigen (k i : ℕ) : ℤ :=
  (9869604401089358618 * (i+1)^2 + scale*k^2 : ℕ)

def direct (a s : ℤ) := a*s/scale
def inverse (a s : ℤ) := a*scale/s
def twice (a s : ℤ) := a*scale*scale/(s*s)

def common (f : Fixture) (s : ℤ) :=
  units (f.aE*f.cφ*f.ν) + twice (units (f.aE*f.cφ*f.α)) s +
    direct (units (f.cζ*f.ν)) s + inverse (units (f.cζ*f.α)) s

def extra (f : Fixture) (s : ℤ) :=
  units (f.cζ*f.α) + inverse (units (f.aE*f.α*(1+f.cφ))) s

def speed (f : Fixture) (x i j : ℕ) : ℤ :=
  if x = 0 then harmonics f.aE f.a i j + (if i = j then units (-f.aE*f.G+f.lam/2) else 0)
  else harmonics f.aQ f.b i j + (if i = j then units (f.aQ*f.G) else 0)

def diagonal (f : Fixture) (k L val par t : ℕ) : ℤ :=
  let i := Parity.radial par t
  let s := eigen k i
  if i < L then
    if t % 2 = 0 then direct (units (f.aE*f.ν)) s + units (f.aE*f.α) + common f s + extra f s
    else direct (units (f.aQ*f.ν)) s + common f s + units f.γ + harmonics f.γ f.p i i
  else val

def above (f : Fixture) (k L par t u : ℕ) : ℤ × ℤ :=
  let i := Parity.radial par t
  let j := Parity.radial par u
  let s := eigen k i
  let r := eigen k j
  let x := t % 2
  let y := u % 2
  if i < L then
    (if i = j then common f s + extra f s / 2
      else if x = 1 ∧ y = 1 then harmonics f.γ f.p i j else 0,
     (k:ℤ)*(inverse (speed f x i j) r - inverse (speed f y i j) s))
  else (0,0)

/-- Input error charge, in scale units. -/
def fee : ℤ := 100000000

def stored (z : ℤ × ℤ) : Schur.Pair :=
  ((Schur.offset+z.1).toNat,(Schur.offset+z.2).toNat)

def okRow (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ × ℤ) (n w i : ℕ) : Bool :=
  decide (fee ≤ a i) &&
  (List.range (min (n-(i+1)) w)).all fun h =>
    let z := b i (i+1+h)
    decide (0 ≤ (Schur.offset:ℤ)+z.1 ∧ 0 ≤ (Schur.offset:ℤ)+z.2)

def accept (n w : ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ × ℤ) : Bool :=
  (List.range n).all (okRow a b n w) &&
    Schur.check n (Schur.triangle n w (fun i => (a i - fee).toNat) (fun i j => stored (b i j)))

def parityTest (p : Plan) (k par : ℕ) : Bool :=
  let L := p.cut k
  accept (L+p.d) (p.d+1) (diagonal p.f k L (p.value k) par) (above p.f k L par)

def waveTest (p : Plan) (k : ℕ) : Bool :=
  if p.cut k = 0 then true else parityTest p k 0 && parityTest p k 1

end Transport.Proofs.Grid
