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

lemma sharp (hf : smooth f) (hw : WallZero f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    c.κ^2*normSq c (fluct c f) t ≤ projectedGrad c f t := by
  have he : normSq c (fluct c (dy f)) t = normSq c (dy f) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,Master.proj_dy hf pf ht (Ioo_subset_Icc_self hx)]
  rw [projectedGrad,he,Params.κ,Real.sq_sqrt (by positivity),add_mul]
  exact add_le_add (projected_radial_sharp c hf hw ht) (projected_periodic hf pf ht)

lemma Graph.projection {X Y : Field} (h : Graph c t F f X Y) :
    c.κ^2*normSq c (fluct c f) t ≤ normSq c (fluct c X) t + normSq c (fluct c Y) t ∧
    normSq c (fluct c X) t + normSq c (fluct c Y) t ≤ normSq c X t + normSq c Y t := by
  have hp := h.radial.project.squares.add h.circle.project.squares
  constructor
  · refine le_of_tendsto_of_tendsto (h.value.project.squares.const_mul _) hp
      (Eventually.of_forall ?_)
    intro n
    exact sharp (h.tests n).1 (h.tests n).2.2 (h.tests n).2.1 h.value.time
  · exact le_of_tendsto_of_tendsto hp (h.radial.squares.add h.circle.squares)
      (Eventually.of_forall fun n => Master.grad_project (h.tests n).1 c h.value.time)

end Truncation

theorem excursion_projection (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    c.κ^2 * normSq c (fluct c (Excursions.residual c u)) t ≤ Excursions.projectedLoss c u t ∧
    Excursions.projectedLoss c u t ≤ Excursions.loss c u Excursions.residualPart t := by
  exact (Truncation.residual_graph hu ht).projection

end Transport.Proofs
end
