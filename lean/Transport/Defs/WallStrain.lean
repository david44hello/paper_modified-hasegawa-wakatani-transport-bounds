/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Defs.SkewFlux

@[expose] public section
noncomputable section
open Real MeasureTheory
namespace Transport.WallStrain

/-- Both factors in X are projected. In the averaged estimate the second
factor may be enlarged to the full vorticity gradient. -/
def X (c : Params) (u : Fields) (t : ℝ) :=
  √(2/(3*π) * √(normSq c (fluct c u.ζ) t) * √(projectedGrad c u.ζ t))

def W (c : Params) (u : Fields) (T : ℝ) := √(avg (fun t => X c u t ^ 2) T)

def distance (x : ℝ) := min x (1-x)
def slice (c : Params) (f : Field) (t x : ℝ) := √(zonal c (f*f) t x)

def modePower (c : Params) (u : Fields) (t : ℝ) (z : SkewFlux.Index) :=
  ‖SkewFlux.coeff c (fluct c u.φ) t z‖^2

/-- The s^(5/2) moment, at one signed poloidal frequency. -/
def halfTerm (c : Params) (u : Fields) (t : ℝ) (z : SkewFlux.Index) :=
  let s := SkewFlux.eigenvalue c z
  s^2 * √s * modePower c u t z

def strainTermAt (c : Params) (u : Fields) (t : ℝ) (m : ℤ) :=
  strainSum |SkewFlux.waveNumber c m| * ∑' i, halfTerm c u t (m,i)

/-- The absolute value is taken after the poloidal mean and before
integrating over the two radial layers. -/
def absoluteFlux (c : Params) (u : Fields) (f : Field) (δ t : ℝ) :=
  Edge.band δ (fun x => |zonal c (fluct c f * (-dy u.φ)) t x|)

end Transport.WallStrain
end
