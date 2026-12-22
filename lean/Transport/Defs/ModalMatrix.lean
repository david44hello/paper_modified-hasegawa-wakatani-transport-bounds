/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Onset
public import Transport.Defs.Combination

@[expose] public section
noncomputable section
open Real Finset
namespace Transport.ModalMatrix

/-- Matrix indices start at zero, so the sine index is i+1. -/
def S (k : ℝ) (i : ℕ) := spectrum (i+1) k
def delta (i j : ℕ) : ℝ := if i = j then 1 else 0
def M (b : ℝ) (a : Harmonics) (i j : ℕ) := b*delta i j + cosEntry a i j

def potential (k : ℝ) (n q : ℕ → ℂ) (i : ℕ) := -(n i + q i) / (S k i:ℂ)

/-- The density, potential and mixed blocks. The lower mixed block is
the conjugate transpose of the upper one. -/
def NN (P : Profile) (c : Params) (k : ℝ) (i j : ℕ) : ℂ :=
  ↑((P.aE*(c.D*S k i+c.α)+P.aQ*c.D*S k i)*delta i j + P.γ*M 1 P.p i j)

def comm (b : ℝ) (a : Harmonics) (k w : ℝ) (i j : ℕ) : ℂ :=
  Complex.I * ↑(k*w*(S k i-S k j)*M b a i j)

def PP (P : Profile) (c : Params) (k : ℝ) (i j : ℕ) : ℂ :=
  let s := S k i
  ↑((P.aE*(P.cφ*c.D*s^2+P.cφ*c.α)+(P.aQ+P.cζ)*c.D*s^3 + P.cζ*c.α*s)*delta i j +
    P.γ*s*M 1 P.p i j*S k j) + comm c.G P.b k P.aQ i j

def NP (P : Profile) (c : Params) (k : ℝ) (i j : ℕ) : ℂ :=
  let s := S k i
  Complex.ofReal ((-P.aE*c.α*(1+P.cφ)/2 - P.cζ*c.α*s/2 + P.aQ*c.D*s^2)*delta i j +
    P.γ*M 1 P.p i j*S k j) -
    Complex.I*↑(k*(P.aE*M (-c.G) P.a i j - P.aQ*M c.G P.b i j + P.lam/2*delta i j))

def term (P : Profile) (c : Params) (k : ℝ) (n φ : ℕ → ℂ) (i j : ℕ) : ℂ :=
  star (n i)*(NN P c k i j * n j + NP P c k i j * φ j) +
  star (φ i)*(star (NP P c k j i) * n j + PP P c k i j * φ j)

def form (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range N, ∑ j ∈ range N, term P c k n φ i j

def energyProfile (c : Params) : Profile :=
  ⟨1,0,1,0,c.G,0,[],[],[]⟩

def modalFlux (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :=
  ∑ i ∈ range N, (star (n i)*(-Complex.I*(k:ℂ)*φ i)).re

def dissipation (c : Params) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :=
  ∑ i ∈ range N, (c.D*S k i*‖n i‖^2 + c.D*(S k i)^2*‖φ i‖^2 + c.α*‖n i-φ i‖^2)

end Transport.ModalMatrix
end
