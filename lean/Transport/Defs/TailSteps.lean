/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Tails
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
open Real Finset
namespace Transport.TailSteps

/-- A radial coordinate i stands for the sine with index i+1. The tail
is the part of the finite section from J through N-1. -/
def Zone (k s t : ℝ) (J N : ℕ) : Prop :=
  0 < s ∧ 0 ≤ t ∧ ∀ i : ℕ, J ≤ i → i < N →
    s ≤ spectrum (i+1) k ∧ |k| / spectrum (i+1) k ≤ t

def size (N : ℕ) (x : ℕ → ℂ) := √(∑ i ∈ range N, ‖x i‖^2)

def constant (k u v : ℝ) (N : ℕ) (x y : ℕ → ℂ) :=
  ∑ i ∈ range N, 2*(k/spectrum (i+1) k)*
    realPair ((u:ℂ)*x i + (v:ℂ)*y i) (Complex.I*(x i + y i))

def oscillatory (P : Profile) (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :=
  ∑ i ∈ range N, 2*(k/spectrum (i+1) k)*
    realPair ((P.aE:ℂ)*cosAction P.a N x i + (P.aQ:ℂ)*cosAction P.b N y i)
      (Complex.I*(x i + y i))

def diffusion (k : ℝ) (N : ℕ) (x : ℕ → ℂ) :=
  ∑ i ∈ range N, spectrum (i+1) k * ‖x i‖^2

def common (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :=
  ∑ i ∈ range N, P.commonLoss c (spectrum (i+1) k) * ‖x i+y i‖^2

def resistive (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :=
  ∑ i ∈ range N,
    let φ := -(x i + y i) / (spectrum (i+1) k:ℂ)
    P.aE*c.α*realPair (x i - (P.cφ:ℂ)*φ) (x i - φ)

def self (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (x : ℕ → ℂ) :=
  ∑ i ∈ range N, P.aE*c.α*(1+P.cφ)*(spectrum (i+1) k)⁻¹*‖x i‖^2

def square (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :=
  ∑ i ∈ range N, P.aE*c.α*P.cφ*((spectrum (i+1) k)⁻¹)^2*‖x i+y i‖^2

def mixed (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :=
  ∑ i ∈ range N, P.aE*c.α*(1+P.cφ)*(spectrum (i+1) k)⁻¹*realPair (x i) (y i)

/-- The part of the enstrophy term outside the common dissipation. -/
def remainder (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :=
  ∑ i ∈ range N, P.cζ*c.α*(spectrum (i+1) k *
    ‖-(x i+y i)/(spectrum (i+1) k:ℂ)‖^2 + realPair (x i) (x i+y i))

def weighted (P : Profile) (N : ℕ) (y : ℕ → ℂ) :=
  ∑ i ∈ range N, realPair (y i) (y i + cosAction P.p N y i)

/-- B in (B4) with any certified pointwise lower bound on p. -/
def coeffB (P : Profile) (c : Params) (s t p : ℝ) :=
  P.aQ*c.D*s + P.γ*p + P.commonLoss c s - 2*t*(P.aQ*amplitude P.b)

def margin (P : Profile) (c : Params) (s t p : ℝ) :=
  (P.tailA c s t * coeffB P c s t p - P.tailC c s t ^ 2) /
    (P.tailA c s t + coeffB P c s t p)

def Test (P : Profile) (c : Params) (s t p : ℝ) : Prop :=
  0 < P.tailA c s t ∧ 0 < coeffB P c s t p ∧ P.tailC c s t ^ 2 < P.tailA c s t * coeffB P c s t p

/-- Suppress only the enstrophy multiplier for the secondary comparison. -/
def withoutEnstrophy (P : Profile) : Profile := { P with cζ := 0 }

end Transport.TailSteps
end
