/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.All
public import Transport.Defs.Channel
public import Transport.Defs.Modes
public import Transport.Defs.Fixtures

@[expose] public section
noncomputable section
open Real Set
namespace Transport

def harmonicsValid (a : Harmonics) : Prop :=
  (a.map Prod.fst).Nodup ∧ ∀ e ∈ a, 0 < e.1

def cosSeries (a : Harmonics) (x : ℝ) :=
  (a.map (fun e => e.2 * Real.cos ((e.1:ℝ)*π*x))).sum

def cosCost (a : Harmonics) := (a.map (fun e => e.2^2)).sum / 2

def Profile.densitySlope (P : Profile) (c : Params) (x : ℝ) := -c.G + cosSeries P.a x
def Profile.pvSlope (P : Profile) (c : Params) (x : ℝ) := c.G + cosSeries P.b x
def Profile.weight (P : Profile) (x : ℝ) := 1 + cosSeries P.p x
def Profile.den (P : Profile) (c : Params) := (P.aE + P.aQ)*c.G - P.lam
def Profile.cost (P : Profile) := P.aE*cosCost P.a + P.aQ*cosCost P.b
def Profile.objective (P : Profile) (c : Params) :=
  1 + (P.cost + P.γ*c.G^2/(4*c.D))/(c.G*P.den c)

/-- Normalization follows from the frequencies. No sign condition on the flux
multiplier is imposed. A zero variance multiplier discards the weight. -/
def Profile.Valid (P : Profile) : Prop :=
  0 ≤ P.aE ∧ 0 ≤ P.aQ ∧ 0 ≤ P.cφ ∧ 0 ≤ P.cζ ∧ 0 ≤ P.γ ∧
  harmonicsValid P.a ∧ harmonicsValid P.b ∧ harmonicsValid P.p ∧
  (P.γ = 0 ∨ ∃ pmin : ℝ, 0 < pmin ∧ ∀ x ∈ Icc (0:ℝ) 1, pmin ≤ P.weight x)

def radialWeight (w : ℝ → ℝ) (f : Field) : Field := fun t x y => w x * f t x y

def projectedGrad (c : Params) (f : Field) (t : ℝ) :=
  normSq c (fluct c (dx f)) t + normSq c (fluct c (dy f)) t

def Profile.variance (P : Profile) (c : Params) (u : Fields) :=
  let q := fluct c (u.ζ-u.n)
  mean c (radialWeight P.weight (q*q))

/-- The full non-zonal physical quadratic form. Squared gradients use
derivatives before projection. The velocity component is minus dy of potential. -/
def Profile.form (P : Profile) (c : Params) (u : Fields) (t : ℝ) :=
  let n := fluct c u.n
  let φ := fluct c u.φ
  let z := fluct c u.ζ
  let q := fluct c (u.ζ-u.n)
  let U := fun x => P.aE * P.densitySlope c x + P.lam/2
  let V := fun x => P.aQ * P.pvSlope c x
  P.aE * (c.D*projectedGrad c u.n t + P.cφ*c.D*normSq c z t +
    c.α*mean c ((n-P.cφ • φ)*(n-φ)) t) +
  P.aQ*c.D*projectedGrad c (u.ζ-u.n) t +
  P.cζ * (c.D*projectedGrad c u.ζ t + c.α*projectedGrad c u.φ t +
    c.α*mean c (n*z) t) + P.γ * P.variance c u t +
  2 * mean c ((radialWeight U n + radialWeight V q) * (-dy u.φ)) t

/-- Test fields satisfy the spatial conditions without evolution equations. -/
def SpatialTest (c : Params) (u : Fields) : Prop :=
  smooth u.φ ∧ smooth u.n ∧
  (∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1,
    Function.Periodic (u.φ t x) c.Ly ∧ Function.Periodic (u.n t x) c.Ly) ∧
  (∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y,
    u.φ t x y = 0 ∧ u.n t x y = 0 ∧ u.ζ t x y = 0)

def Profile.Positive (P : Profile) (c : Params) : Prop :=
  ∀ u : Fields, SpatialTest c u → ∀ t ≥ 0, 0 ≤ P.form c u t

def scaleHarmonics (s : ℝ) (a : List (ℕ × ℚ)) : Harmonics :=
  a.map fun e => (e.1, s*(e.2:ℝ))

/-- Multiply both slope profiles and the flux multiplier by the drive ratio.
The same profile at ratio one covers unscaled benchmarks. -/
def Fixture.profile (f : Fixture) (s : ℝ) : Profile where
  aE := f.aE
  aQ := f.aQ
  cφ := f.cφ
  cζ := f.cζ
  lam := s*(f.lam:ℝ)
  γ := f.γ
  a := scaleHarmonics s f.a
  b := scaleHarmonics s f.b
  p := scaleHarmonics 1 f.p

end Transport
end
