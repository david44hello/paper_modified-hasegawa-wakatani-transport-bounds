/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Neutral

@[expose] public section
noncomputable section
namespace Transport.Neutral

/-- Time generator on the potential and density amplitudes at a non-zonal wave.
The spectral parameter s is the positive eigenvalue of minus the Laplacian. -/
def generator (c : Params) (s k : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (-(↑(c.μ*s):ℂ)*v.1 - ↑(c.α/s)*(v.1-v.2),
    (c.α:ℂ)*(v.1-v.2) - ↑(c.D*s)*v.2 - Complex.I*k*c.G*v.1)

end Transport.Neutral
end
