/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionParts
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

open Excursions

lemma upper_pair (c : Params) (u : Fields) (f : Field) (t : ℝ) :
    mean c (upperPart c u f * f) t = normSq c (upperPart c u f) t := by
  apply mean_congr
  intro x _ y
  simp only [Pi.mul_apply,upperPart]
  split <;> simp

lemma lower_pair (c : Params) (u : Fields) (f : Field) (t : ℝ) :
    mean c (lowerPart c u f * f) t = -normSq c (lowerPart c u f) t := by
  rw [normSq,← mean_neg]
  apply mean_congr
  intro x _ y
  simp only [Pi.mul_apply,Pi.neg_apply,lowerPart]
  split <;> ring

lemma residual_pair (c : Params) (u : Fields) (f : Field) (t : ℝ) :
    mean c (residualPart c u f * f) t = normSq c (residualPart c u f) t := by
  apply mean_congr
  intro x _ y
  simp only [Pi.mul_apply,residualPart,Pi.sub_apply,lowerPart,upperPart]
  split_ifs with h k k
  · linarith only [h,k,c.drop_pos]
  all_goals ring

lemma upper_loss (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    mean c (Lifted.above c u * lap (u.pv c)) t = -loss c u upperPart t := by
  rw [(upper hu ht).parts (pv_smooth hu) (periodic_pv hu),upper_pair,upper_pair]
  rfl

lemma lower_loss (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    mean c (Lifted.below c u * lap (u.pv c)) t = loss c u lowerPart t := by
  rw [(lower hu ht).parts (pv_smooth hu) (periodic_pv hu),lower_pair,lower_pair,
    loss,Pi.add_apply]
  ring

lemma residual_loss (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    mean c (residual c u * lap (u.pv c)) t = -loss c u residualPart t := by
  rw [(residual_graph hu ht).parts (pv_smooth hu) (periodic_pv hu),residual_pair,residual_pair]
  rfl

lemma separated (c : Params) (u : Fields) (f : Field) :
    upperPart c u f * lowerPart c u f = 0 := by
  funext s x y
  simp only [Pi.mul_apply,Pi.zero_apply,upperPart,lowerPart]
  split_ifs with h k k
  · linarith only [h,k,c.drop_pos]
  all_goals ring

end Truncation

open Truncation

theorem excursion_derivatives (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    let q := u.pv c
    let a := Excursions.upperPart c u
    let b := Excursions.lowerPart c u
    let r := Excursions.residualPart c u
    Excursions.ZeroTrace c t (Lifted.above c u) (a (dx q)) (a (dy q)) ∧
    Excursions.ZeroTrace c t (Lifted.below c u) (b (dx q)) (b (dy q)) ∧
    Excursions.ZeroTrace c t (Excursions.residual c u) (r (dx q)) (r (dy q)) ∧
    mean c (a (dx q)*b (dx q) + a (dy q)*b (dy q)) t = 0 ∧
    Excursions.loss c u Excursions.residualPart t =
      Excursions.loss c u Excursions.upperPart t + Excursions.loss c u Excursions.lowerPart t := by
  intro q a b r
  refine ⟨(upper hu ht).trace,(lower hu ht).trace,(residual_graph hu ht).trace,?_,?_⟩
  · unfold a b
    rw [separated,separated,add_zero]
    simp [mean,zonal]
  · have h := residual_loss hu ht
    have hg := (pv_smooth hu).lap.cont
    rw [Excursions.residual,sub_mul,
      regular_sub ((above_reg hu).prod hg) ((below_reg hu).prod hg) c ht,
      upper_loss hu ht,lower_loss hu ht] at h
    linarith only [h]

end Transport.Proofs
end
