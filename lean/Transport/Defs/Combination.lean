/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.SharedSpectrum

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.Combination

/-- Offset of the lift from the affine profile. -/
def offset (a : Harmonics) (x : ℝ) := ∫ r in (0:ℝ)..x, cosSeries a r

def profile (A : ℝ) (a : Harmonics) (x : ℝ) := A*(1-x) + offset a x

/-- Squared norm of the radial derivative of the zonal shifted field. -/
def zonalGradient (c : Params) (f : Field) (a : Harmonics) (t : ℝ) :=
  Lifted.cost (zonal c (dx f) t - cosSeries a)

/-- The four nonnegative zonal terms before projection. -/
def Z (c : Params) (u : Fields) (P : Profile) (t : ℝ) :=
  c.D * (P.aE*zonalGradient c u.n P.a t + P.aE*P.cφ*Lifted.cost (zonal c u.ζ t) +
    P.aQ*zonalGradient c (u.ζ-u.n) P.b t + P.cζ*Lifted.cost (zonal c (dx u.ζ) t))

/-- The signed endpoint combination including the kinetic energy and enstrophy. -/
def B (c : Params) (u : Fields) (P : Profile) (t : ℝ) :=
  P.aE * (Lifted.densityEnd c u (offset P.a) t - (P.cφ-1)*Variant.K c u t) +
    P.aQ * Lifted.endpoint c (u.ζ-u.n) (offset P.b) t - P.cζ*(normSq c u.ζ t/2)

def numerator (c : Params) (P : Profile) :=
  (P.aE * Lifted.cost (P.densitySlope c) + P.aQ * Lifted.cost (P.pvSlope c) -
    P.lam*c.G + P.γ*c.G^2/(4*c.D))/c.G

end Transport.Combination
end
