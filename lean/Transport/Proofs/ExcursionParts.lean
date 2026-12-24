/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionGraph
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

open Master Overshoot Excursions

def mirror (c : Params) (u : Fields) := flat (-c.G) - u.pv c

lemma mirror_reg (hu : Solution c u .stressFree) : smooth (mirror c u) :=
  (show smooth (flat (-c.G)) from contDiffOn_const).sub (pv_smooth hu)

lemma mirror_periodic (hu : Solution c u .stressFree) : PeriodicY c (mirror c u) :=
  (show PeriodicY c (flat (-c.G)) from fun _ _ _ _ _ => rfl).sub (periodic_pv hu)

lemma upper (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    Graph c t (cut (u.pv c)) (Lifted.above c u)
      (upperPart c u (dx (u.pv c))) (upperPart c u (dy (u.pv c))) :=
  graph_of_pos (pv_smooth hu) (periodic_pv hu) (fun s hs x hx y => (pv_wall hu s hs x hx y).2)
    ht (fun _ _ _ => rfl) (fun _ _ _ => rfl)

lemma lower (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    Graph c t (cut (mirror c u)) (Lifted.below c u)
      (lowerPart c u (dx (u.pv c))) (lowerPart c u (dy (u.pv c))) := by
  have hs : smooth (flat (-c.G)) := contDiffOn_const
  refine graph_of_pos (mirror_reg hu) (mirror_periodic hu)
    (fun s h x hx y => sub_nonpos.mpr (pv_wall hu s h x hx y).1) ht ?_ ?_
  · intro x hx y
    have hz : dx (flat (-c.G)) = 0 := by funext s r a; simp [flat,dx]
    simp only [lowerPart,mirror,dx_sub hs (pv_smooth hu) ht hx,hz,Pi.zero_apply,
      zero_sub,Pi.sub_apply,sub_pos,flat]
  · intro x hx y
    have hz : dy (flat (-c.G)) = 0 := by funext s r a; unfold dy flat; simp
    simp only [lowerPart,mirror,dy_sub hs (pv_smooth hu) ht hx,hz,Pi.zero_apply,
      zero_sub,Pi.sub_apply,sub_pos,flat]

lemma residual_graph (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    Graph c t (fun n => cut (u.pv c) n - cut (mirror c u) n) (residual c u)
      (residualPart c u (dx (u.pv c))) (residualPart c u (dy (u.pv c))) :=
  (upper hu ht).sub (lower hu ht)

lemma above_reg (hu : Solution c u .stressFree) : Regular (Lifted.above c u) :=
  pos_regular (pv_smooth hu)

lemma below_reg (hu : Solution c u .stressFree) : Regular (Lifted.below c u) :=
  pos_regular (mirror_reg hu)

lemma residual_reg (hu : Solution c u .stressFree) : Regular (residual c u) :=
  (above_reg hu).diff (below_reg hu)

lemma Graph.parts {X Y : Field} (h : Graph c t F f X Y) (hg : smooth g) (pg : PeriodicY c g) :
    mean c (f*lap g) t = -(mean c (X*dx g) t + mean c (Y*dy g) t) := by
  have ht := h.value.time
  have hl := (h.value.mul (constant c ht hg.lap.cont)).averages
  have hx := (h.radial.mul (constant c ht hg.dx.cont)).averages
  have hy := (h.circle.mul (constant c ht hg.dy.cont)).averages
  refine tendsto_nhds_unique hl (((hx.add hy).neg).congr' (Eventually.of_forall ?_))
  intro n
  have hw : WallZero (F n) := (h.tests n).2.2
  exact (green (h.tests n).1 hg (h.tests n).2.1 pg (hw.mul _) ht).symm

end Truncation

end Transport.Proofs
end
