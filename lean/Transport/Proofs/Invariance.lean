/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Regularity
public import Transport.Proofs.Potential
import Transport.Proofs.Maximum
import Mathlib.Tactic.Linarith

public section
noncomputable section
open Set
namespace Transport.Proofs

theorem periodic_pv {c : Params} {u : Fields} {w : Wall} (hu : Solution c u w) :
    PeriodicY c (u.pv c) := by
  apply hu.periodicφ.lap.sub
  intro t ht x hx y
  unfold Fields.totalDensity
  rw [hu.periodicN t ht x hx y]

theorem pv_wall {c : Params} {u : Fields} (hu : Solution c u .stressFree) (t : ℝ) (ht : 0 ≤ t)
    (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) (y : ℝ) : u.pv c t x y ∈ Icc (-c.G) 0 := by
  have hζ : u.ζ t x y = 0 := (hu.boundary t ht x hx y).2.2
  change u.ζ t x y - (c.G*(1-x) + u.n t x y) ∈ Icc (-c.G) 0
  rw [hζ, hu.zeroN t ht x hx y]
  rcases hx with rfl | hx
  · simp [c.drop_pos.le]
  · rw [mem_singleton_iff] at hx
    simp [hx,c.drop_pos.le]

theorem pv_invariant (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D)
    (hi : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c 0 x y ∈ Icc (-c.G) 0) :
    ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c t x y ∈ Icc (-c.G) 0 := by
  have hpde : ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
      dt (u.pv c) t x y + jac u.φ (u.pv c) t x y = c.μ * lap (u.pv c) t x y := by
    intro t ht x hx y
    simpa [he] using pv_equation c u hu t ht x hx y
  have hm := signed_bound (c := c) (pv_smooth hu) (periodic_pv hu) hpde
  intro t ht x hx y
  constructor
  · have h := hm (-1) c.G (fun a ha b => by linarith [(hi a ha b).1])
      (fun r hr a ha b => by linarith [(pv_wall hu r hr a ha b).1]) t ht x hx y
    linarith
  · simpa using hm 1 0 (fun a ha b => by simpa using (hi a ha b).2)
      (fun r hr a ha b => by simpa using (pv_wall hu r hr a ha b).2) t ht x hx y

end Transport.Proofs
end
