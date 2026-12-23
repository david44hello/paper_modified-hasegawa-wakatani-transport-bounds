/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

@[expose] public section
namespace Transport.Proofs.Schur

/-- Each row stores the real diagonal followed by a finite list of complex
entries above the diagonal. Omitted entries are zero. -/
abbrev Pair := Nat × Nat
abbrev Triangle := List (Nat × List Pair)

/-- Store each signed component plus this offset. Diagonals have no offset.
Every use of natural subtraction is guarded by the success conditions below. -/
def offset : Nat := 1000000000000000000000000000000000

/-- Floor the real part of z - conj(x)*y/p. Direct natural operations keep
the calculation small during kernel reduction. The same formula on the
diagonal needs no adjustment because z is used linearly. -/
def re (p x y a b z : Nat) :=
  Nat.div (Nat.sub (Nat.add (Nat.mul z p) (Nat.mul offset (Nat.add (Nat.add x y) (Nat.add a b))))
    (Nat.add (Nat.add (Nat.mul x a) (Nat.mul y b)) (Nat.mul 2 (Nat.mul offset offset)))) p

def im (p x y a b z : Nat) :=
  Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul z p) (Nat.mul offset (Nat.add x b))) (Nat.mul y a))
    (Nat.add (Nat.mul x b) (Nat.mul offset (Nat.add y a)))) p

def corr (p : Nat) (x y z : Pair) : Pair :=
  (re p x.1 x.2 y.1 y.2 z.1, im p x.1 x.2 y.1 y.2 z.2)

def sweep (p : Nat) (x : Pair) : List Pair → List Pair → List Pair
  | [], zs => zs
  | y::ys, z::zs => corr p x y z :: sweep p x ys zs
  | _::_, [] => []

def next (p c : Nat) : List Pair → Triangle → Triangle
  | [], rows => rows
  | x::xs, (d,zs)::rows =>
    (re p x.1 x.2 x.1 x.2 d - c, sweep p x xs zs) :: next p c xs rows
  | _::_, [] => []

/-- Every updated component must be strictly positive in the shifted
encoding. In particular no fill entry can fall outside the stored row. -/
def safe : List Pair → List Pair → Bool
  | [], _ => true
  | _::_, [] => false
  | _::xs, y::ys => Nat.ble 1 y.1 && Nat.ble 1 y.2 && safe xs ys

def valid (p c : Nat) : List Pair → Triangle → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, (d,zs)::rows =>
    Nat.ble c (re p x.1 x.2 x.1 x.2 d) &&
    safe xs (sweep p x xs zs) && valid p c xs rows

/-- Every pivot is positive. The charge on each affected diagonal covers
the two component errors per incident pair. -/
def check : Nat → Triangle → Bool
  | 0, r => r.isEmpty
  | _+1, [] => false
  | n+1, (p,b)::rows =>
     Nat.ble 1 p && valid p (2*b.length) b rows && check n (next p (2*b.length) b rows)


end Transport.Proofs.Schur
