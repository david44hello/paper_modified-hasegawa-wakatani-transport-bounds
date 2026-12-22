/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.SkewFlux
public import Transport.Defs.Variant

@[expose] public section
noncomputable section
open Real MeasureTheory
namespace Transport.SharedSpectrum
open SkewFlux

/-- Radial integrals at a signed poloidal frequency, before pairing the two signs. -/
def mass (c : Params) (f : Field) (t : ℝ) (m : ℤ) :=
  ∫ x in (0:ℝ)..1, ‖yCoeff c f t m x‖^2

def liftedFlux (c : Params) (u : Fields) (b : ℝ → ℝ) (t : ℝ) (m : ℤ) :=
  (∫ x in (0:ℝ)..1, star (yCoeff c (Lifted.shifted u.n b) t m x) *
    (-Complex.I * ↑(waveNumber c m) * yCoeff c u.φ t m x)).re

/-- Projected fields have zero coefficient on the zonal mode. -/
def potential (c : Params) (u : Fields) := coeff c (fluct c u.φ)
def density (c : Params) (u : Fields) := coeff c (fluct c u.n)
def pv (c : Params) (u : Fields) := coeff c (q c u)
def mismatch (c : Params) (u : Fields) := coeff c (Lifted.w c u)

def adiabatic (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  -pv c u t z / ↑(1+eigenvalue c z)
def nonadiabatic (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  -mismatch c u t z / ↑(1+eigenvalue c z)

def splitFlux (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  (1+eigenvalue c z) * realPair (nonadiabatic c u t z)
    (Complex.I * ↑(waveNumber c z.1) * adiabatic c u t z)

/-- The viscosity in the kinetic balance is μ also when μ and D differ. -/
def M (c : Params) (z : Index) := Weight.M (Variant.viscous c) (eigenvalue c z)
def minimumCost (c : Params) (r : ℝ) := Weight.M (Variant.viscous c) (π^2+r)
def kSq (c : Params) (z : Index) := waveNumber c z.1 ^ 2

def inversePV (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  pv c u t z / ↑(M c z)
def shifted (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  potential c u t z + ↑(c.α/2) * inversePV c u t z
def square (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  M c z * ‖shifted c u t z‖^2
def pairingTerm (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  realPair (coeff c (dy (q c u)) t z) (shifted c u t z)

/-- Both moments use the same time averages of the actual PV coefficients.
All integers are included, so no extra factor of two is used. -/
def Z (c : Params) (u : Fields) (T : ℝ) (z : Index) :=
  avg (fun t => ‖pv c u t z‖^2) T / M c z
def X (c : Params) (u : Fields) (T : ℝ) := ∑' z, Z c u T z
def Y (c : Params) (u : Fields) (T : ℝ) := ∑' z, kSq c z * Z c u T z
def remainder (c : Params) (u : Fields) (T : ℝ) :=
  √(Y c u T * Variant.K c u 0 / T)

end Transport.SharedSpectrum
end
