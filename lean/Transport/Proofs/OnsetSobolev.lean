/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetWeak
public import Transport.Proofs.OnsetSeries

public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Proofs

theorem onset_sobolev (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (m : ℕ) (hm : 1 ≤ m) (θ Φ : ℝ → ℂ) (hw : Onset.StressFree θ Φ) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    0 ≤ Onset.value c r h η (wave c m) (Onset.sineCoeff θ) (Onset.sineCoeff Φ) := by
  exact (onset_domain c he ha r hr δ K₀ gap h hh hg m hm _ _
    (onset_sine_domain (wave c m) θ Φ hw)).2.2.2

end Transport.Proofs
