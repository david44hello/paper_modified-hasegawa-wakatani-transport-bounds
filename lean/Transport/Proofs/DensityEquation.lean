/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Potential
public import Transport.Proofs.Centering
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


/-- The projected coupling is the difference of the two projected fields. -/
theorem projected_coupling (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    fluct c (u.φ-u.n) t x y = fluct c u.φ t x y - fluct c u.n t x y := by
  exact fluct_sub_eq c hu.potential_smooth.cont hu.density_smooth.cont ht hx y

/-- The radial background cancels the explicit drive from the equation
for the total density. Both wall conditions permit this identity. -/
theorem total_density_equation (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    let N := u.totalDensity c
    dt N t x y + jac u.φ N t x y = c.α*fluct c (u.φ-u.n) t x y + c.D*lap N t x y := by
  intro N
  have hxc := Ioo_subset_Icc_self hx
  have hb := base_smooth c
  have hn := hu.density_smooth
  have hN : N = base c + u.n := rfl
  have hsub : N - base c = u.n := by rw [hN,add_comm,add_sub_cancel_right]
  have hl := lap_sub (hb.add hn) hb ht.le hxc y
  rw [← hN,hsub,base_lap c t hxc,sub_zero] at hl
  have hdt : dt (base c) t x y = 0 := by simp [dt,base]
  have hdy : dy (base c) t x y = 0 := by unfold dy base; simp
  have h := hu.density t ht x hx y
  rw [← hl,hN,dt_add hb hn ht.le hxc,hdt,jac,
    dx_add hb hn ht.le hxc,dy_add hb hn ht.le hxc,base_dx c t hxc,hdy]
  unfold jac at h
  linarith only [h]

end Transport.Proofs
end
