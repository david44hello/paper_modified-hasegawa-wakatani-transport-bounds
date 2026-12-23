/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.KineticBound
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


/-- Both steps of the short-period price estimate, including the first frequency. -/
theorem kinetic_short_chain (c : Params) (ha : 0 < c.α) (hl : c.Ly = π/√(1+π^2)) :
    let u := √(1+π^2)
    wave c 1 = 2*u ∧ (∀ m : ℕ, 1 ≤ m → 2*u ≤ wave c m) ∧
    ∀ k : ℝ, 2*u ≤ |k| → ∀ j : ℕ, 1 ≤ j →
      Weight.thinPrice c (2*u/c.α) k j ≤ (4*u^2+k^2)/(8*u*(u^2+k^2)) ∧
      (4*u^2+k^2)/(8*u*(u^2+k^2)) ≤ 1/(5*u) := by
  intro u
  have hu : 0 < u := by unfold u; positivity
  have h1 : wave c 1 = 2*u := by
    rw [wave,hl,Nat.cast_one]
    unfold u
    field_simp
  refine ⟨h1,?_,?_⟩
  · intro m hm
    rw [← h1,wave,wave]
    have hp := c.period_pos
    gcongr
  · intro k hk j hj
    refine ⟨(Kinetic.thin_bound c ha (by positivity : 0 < 2*u) k j hj).trans_eq ?_,?_⟩
    · have he : u^2 = 1+π^2 := Real.sq_sqrt (by positivity)
      rw [mul_pow,he]
      ring
    · have hx := pow_le_pow_left₀ (by positivity) hk 2
      rw [sq_abs] at hx
      field_simp
      linarith only [hx]

/-- Optimizer after dropping the resistive term alone. -/
theorem kinetic_viscous_maximum (ν : ℝ) (hν : 0 < ν) :
    let F := fun t : ℝ => √t/(ν*(π^2+t)^2)
    F (π^2/3) = 9/(16*√3*π^3*ν) ∧ IsGreatest (F '' Ici 0) (F (π^2/3)) := by
  intro F
  have he : F (π^2/3) = 9/(16*√3*π^3*ν) := by
    rw [show F (π^2/3) = √(π^2/3)/(ν*(π^2+π^2/3)^2) from rfl,
      Real.sqrt_div (by positivity), Real.sqrt_sq pi_pos.le]
    field_simp
    ring
  refine ⟨he,⟨_,by show 0 ≤ π^2 / 3; positivity,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  change 0 ≤ t at ht
  rw [he]
  let c : Params := ⟨1,ν,ν,0,1,one_pos,hν,hν,le_rfl,one_pos⟩
  have h := Kinetic.viscous c ht
  simpa [Weight.factor,Weight.M,c,F] using h

end Transport.Proofs
end
