/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OvershootLoss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Transport.Proofs

namespace Overshoot
open Clip Master
variable {ε x t : ℝ} {c : Params} {u : Fields} {f : Field}

lemma sharp (hu : Solution c u .stressFree) (hf : smooth f) (pf : PeriodicY c f)
    (hb : Boundary f) (he : Passive c u f) (ht : 0 ≤ t) :
    √(normSq c (pos f) t) ≤ Real.exp (-c.D*π^2*t) * √(normSq c (pos f) 0) := by
  let L (a : ℝ) := (1-a)*((1-a)*normSq c (pos f) t-a)-a
  let R (a : ℝ) := ((1-a)*normSq c (pos f) 0-a) * Real.exp (-(2*c.D*π^2*(1-a))*t)
  have hl : Continuous L := by unfold L; fun_prop
  have hr : Continuous R := by unfold R; fun_prop
  have h : L 0 ≤ R 0 := by
    refine le_of_tendsto_of_tendsto (hl.continuousWithinAt (s := Ioi 0))
      (hr.continuousWithinAt (s := Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with a ha ha' using estimate hu hf pf hb he ⟨ha,ha'⟩ ht
  simp only [L,R,sub_zero,one_mul,mul_one] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (normSq_nonneg _ _ _),mul_pow,Real.sq_sqrt (normSq_nonneg _ _ _),
    ← Real.exp_nat_mul,mul_comm]
  push_cast
  convert! h using 2
  ring_nf

lemma reflected (hu : Solution c u .stressFree) (he : Passive c u (u.pv c)) :
    Passive c u (flat (-c.G) - u.pv c) := by
  have hs : smooth (flat (-c.G)) := contDiffOn_const
  have hq := pv_smooth hu
  have ht0 : dt (flat (-c.G)) = 0 := by funext s x y; simp [flat,dt]
  have hx0 : dx (flat (-c.G)) = 0 := by funext s x y; simp [flat,dx]
  have hy0 : dy (flat (-c.G)) = 0 := by
    funext s x y
    unfold dy flat
    simp
  have hl0 : lap (flat (-c.G)) = 0 := by
    funext s x y
    rw [lap,hx0,hy0]
    simp [dx,dy]
  intro t ht x hx y
  have hh := Ioo_subset_Icc_self hx
  have h := he t ht x hx y
  unfold jac at h ⊢
  rw [dt_sub hs hq ht.le hh,dx_sub hs hq ht.le hh,dy_sub hs hq ht.le hh,
    lap_sub hs hq ht.le hh,ht0,hx0,hy0,hl0]
  simp only [Pi.zero_apply]
  linarith only [h]

end Overshoot

open Overshoot
theorem pv_overshoot (c : Params) (u : Fields) (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (t : ℝ) (ht : 0 ≤ t) :
    √(normSq c (Lifted.above c u) t) ≤
      Real.exp (-c.D*π^2*t)*√(normSq c (Lifted.above c u) 0) ∧
    √(normSq c (Lifted.below c u) t) ≤
      Real.exp (-c.D*π^2*t)*√(normSq c (Lifted.below c u) 0) := by
  have h : Passive c u (u.pv c) := by
    intro s hs x hx y
    simpa only [he,sub_self,zero_mul,add_zero] using pv_equation c u hu s hs x hx y
  have hs : smooth (Master.flat (-c.G)) := contDiffOn_const
  have hp : PeriodicY c (Master.flat (-c.G)) := fun _ _ _ _ _ => rfl
  constructor
  · exact sharp hu (pv_smooth hu) (periodic_pv hu)
      (fun s hs x hx y => (pv_wall hu s hs x hx y).2) h ht
  · exact sharp hu (hs.sub (pv_smooth hu)) (hp.sub (periodic_pv hu))
      (fun s ht' x hx y => sub_nonpos.mpr (pv_wall hu s ht' x hx y).1) (reflected hu h) ht

end Transport.Proofs
end
