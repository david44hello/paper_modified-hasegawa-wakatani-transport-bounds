/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.ModalMatrix
public import Transport.Defs.Tails

@[expose] public section
noncomputable section
open Real Finset
namespace Transport.Search

/-- Common scaling leaves both lifts, the normalized variance weight
and the relative coefficient of kinetic energy unchanged. -/
def scale (t : ℝ) (P : Profile) : Profile :=
  {P with aE := t*P.aE, aQ := t*P.aQ, cζ := t*P.cζ, lam := t*P.lam, γ := t*P.γ}

/-- Include zeros for absent harmonics. A common degree can be used
for all three lists by padding with zero coefficients. -/
def series {d : ℕ} (v : Fin d → ℝ) : Harmonics :=
  List.ofFn (fun i : Fin d => (i.val+1,v i))

/-- Epigraph of the closed quadratic perspective at a finite height.
For zero weight a nonzero vector has no finite upper bound. -/
def Epi {d : ℕ} (a : ℝ) (v : Fin d → ℝ) (r : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ r ∧ (∑ i, v i ^ 2) ≤ a*r

structure Point (d : ℕ) where
  e : ℝ
  q : ℝ
  z : ℝ
  g : ℝ
  a : Fin d → ℝ
  b : Fin d → ℝ
  p : Fin d → ℝ

variable {d : ℕ}

def mix (t : ℝ) (x y : Point d) : Point d where
  e := (1-t)*x.e+t*y.e
  q := (1-t)*x.q+t*y.q
  z := (1-t)*x.z+t*y.z
  g := (1-t)*x.g+t*y.g
  a := fun i => (1-t)*x.a i+t*y.a i
  b := fun i => (1-t)*x.b i+t*y.b i
  p := fun i => (1-t)*x.p i+t*y.p i

def height (c : Params) (x : Point d) (r : ℝ) : Prop :=
  ∃ u v : ℝ, Epi x.e x.a u ∧ Epi x.q x.b v ∧
    1+(u+v)/(2*c.G)+c.G*x.g/(4*c.D) ≤ r

def weight (x : Point d) (s : ℝ) := x.g + cosSeries (series x.p) s

def floor (x : Point d) (m : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, m*x.g ≤ weight x s

def lam (c : Params) (x : Point d) := (x.e+x.q)*c.G-1

/-- For the forward map only, x carries the original cosine coefficients. -/
def original (c : Params) (b : ℝ) (x : Point d) : Profile :=
  ⟨x.e,x.q,b,x.z,lam c x,x.g,series x.a,series x.b,series x.p⟩

def encode (x : Point d) : Point d :=
  {x with a := fun i => x.e*x.a i, b := fun i => x.q*x.b i, p := fun i => x.g*x.p i}

def recover (c : Params) (b : ℝ) (x : Point d) : Profile where
  aE := x.e
  aQ := x.q
  cφ := b
  cζ := x.z
  lam := lam c x
  γ := x.g
  a := series (fun i => x.a i / x.e)
  b := series (fun i => x.b i / x.q)
  p := series (fun i => x.p i / x.g)

/-- Quadratic form of the finite search matrix on density and PV amplitudes.
The slope and variance coefficients in x are already scaled. -/
def block (c : Params) (b k : ℝ) (N : ℕ) (x : Point d) (n q : ℕ → ℂ) :=
  ∑ i ∈ range N,
    let s := ModalMatrix.S k i
    let z := n i + q i
    let φ := ModalMatrix.potential k n q i
    let U := (↑(-x.e*c.G+lam c x/2):ℂ)*n i + cosAction (series x.a) N n i
    let V := (↑(x.q*c.G):ℂ)*q i + cosAction (series x.b) N q i
    x.e*c.D*s*‖n i‖^2 + x.e*b*c.D*‖z‖^2 + x.q*c.D*s*‖q i‖^2 +
    x.e*c.α*realPair (n i-(b:ℂ)*φ) (n i-φ) +
    x.z*(c.D*s*‖z‖^2 + c.α*s*‖φ‖^2 + c.α*realPair (n i) z) +
    realPair (q i) ((x.g:ℂ)*q i + cosAction (series x.p) N q i) +
    2*realPair (U+V) (-Complex.I*(k:ℂ)*φ)

def feasible (c : Params) (b m δ : ℝ) (K : Finset ℝ) (N : ℕ) (x : Point d) (r : ℝ) : Prop :=
  0 ≤ x.z ∧ 0 ≤ x.g ∧ height c x r ∧ floor x m ∧
  ∀ k ∈ K, ∀ n q, δ * (∑ i ∈ range N, (‖n i‖^2+‖q i‖^2)) ≤ block c b k N x n q

end Transport.Search
end
