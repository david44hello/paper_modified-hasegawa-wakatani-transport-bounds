/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionLoss
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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


namespace Truncation
variable {c : Params} {u : Fields} {t : ℝ} {f g : Field} {F G : ℕ → Field}

open Clip Overshoot
open scoped ContDiff

lemma advect (hu : Solution c u .stressFree) (r : ℕ → ℝ → ℝ)
    (hr : ∀ n, ContDiff ℝ ∞ (r n)) (h : Approx c t (fun n => applyField (r n) (u.pv c)) f) :
    mean c (jac u.φ (u.pv c) * f) t = 0 := by
  have ht := h.time
  have hq := pv_smooth hu
  have hj := hu.potential_smooth.jac hq
  have hl := ((constant c ht hj.cont).mul h).averages
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
  intro n
  let B := applyField (primitive (r n)) (u.pv c)
  have hb : smooth B := smooth_comp (primitive_smooth (hr n)) hq
  have he := jac_cancel hu.potential_smooth hb hu.periodicφ
    (periodic_comp _ (periodic_pv hu)) hu.zeroφ ht
  refine he.symm.trans (mean_congr c ?_)
  intro x hx y
  have hx' := Ioo_subset_Icc_self hx
  have hd := primitive_deriv (hr n).continuous
  simp only [B,Pi.mul_apply,jac,chain_x hd hq ht hx',chain_y hd hq ht hx']
  unfold applyField
  ring

end Truncation

open Truncation

theorem excursion_tests (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    let q := u.pv c
    let a := Lifted.above c u
    let b := Lifted.below c u
    let r := Excursions.residual c u
    mean c (jac u.φ q * a) t = 0 ∧ mean c (jac u.φ q * b) t = 0 ∧
    mean c (jac u.φ q * r) t = 0 ∧
    mean c (a*lap q) t = -Excursions.loss c u Excursions.upperPart t ∧
    mean c (b*lap q) t = Excursions.loss c u Excursions.lowerPart t ∧
    mean c (r*lap q) t = -Excursions.loss c u Excursions.residualPart t := by
  intro q a b r
  have ha : mean c (jac u.φ q * a) t = 0 := advect hu (fun n => Clip.excess (radius n))
    (fun _ => Overshoot.smooth_excess _) (upper hu ht).value
  have hb : mean c (jac u.φ q * b) t = 0 :=
    advect hu (fun n z => Clip.excess (radius n) (-c.G-z))
      (fun _ => (Overshoot.smooth_excess _).comp (contDiff_const.sub contDiff_id))
      (lower hu ht).value
  refine ⟨ha,hb,?_,upper_loss hu ht,lower_loss hu ht,residual_loss hu ht⟩
  have hj : Regular (jac u.φ q) := (hu.potential_smooth.jac (pv_smooth hu)).cont
  change mean c (jac u.φ q * (a-b)) t = 0
  rw [mul_sub,regular_sub (hj.prod (show Regular a from above_reg hu)) (hj.prod (show Regular b from below_reg hu)) c ht,
    ha,hb,sub_zero]

end Transport.Proofs
end
