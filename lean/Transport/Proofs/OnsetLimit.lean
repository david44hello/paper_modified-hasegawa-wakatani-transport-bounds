/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetConstants
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open Onset

theorem onset_chi_limit (c : Params) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    Tendsto (Onset.chi c r) atTop (𝓝 (1-r)) := by
  let A (t : ℝ) := c.D + (1-r)*c.α*t
  let B (t : ℝ) := (r+(1-r)*t)*c.D + (1-r)*c.α*t^3
  let C (t : ℝ) := r*c.D - (1-r)*c.α*t^2
  let F (t : ℝ) := 1-C t^2/(A t * B t)
  have hd := c.diff_pos
  have hpos := hr.1
  have hf : ContinuousAt F 0 := by
    have hh : A 0 * B 0 ≠ 0 := by simp [A,B,hd.ne',hpos.ne']
    exact continuousAt_const.sub (ContinuousAt.div (by unfold C; fun_prop)
      (by unfold A B; fun_prop) hh)
  have h0 : F 0 = 1-r := by
    simp only [F,A,B,C,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0),add_zero,sub_zero]
    field_simp
  have h := hf.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [h0] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have ha : A s⁻¹ = a c r s / s := by unfold A a; field_simp
  have hb : B s⁻¹ = b c r s / s^3 := by unfold B b; field_simp; ring
  have hc : C s⁻¹ = (r*c.D*s^2-(1-r)*c.α) / s^2 := by unfold C; field_simp
  change F s⁻¹ = chi c r s
  unfold F
  rw [ha,hb,hc,chi,Near.det_identity]
  have hi := Near.a_pos c hr hs
  have hj := Near.b_pos c hr hs
  field_simp

end Transport.Proofs
end
