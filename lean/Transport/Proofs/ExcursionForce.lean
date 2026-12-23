/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionRates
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
variable {X Y : Field}

lemma Approx.cs (h : Approx c t F f) (hs : ∀ n, smooth (F n)) (hg : smooth g) :
    |mean c (f*g) t| ≤ √(normSq c f t) * √(normSq c g t) := by
  have hl := (h.mul (constant c h.time hg.cont)).averages
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (normSq_nonneg _ _ _),Real.sq_sqrt (normSq_nonneg _ _ _)]
  exact le_of_tendsto_of_tendsto (hl.pow 2) (h.squares.mul_const _)
    (Eventually.of_forall fun n => mean_cs (hs n) hg c h.time)

lemma Graph.force (h : Graph c t F f X Y) (hg : smooth g) (pg : PeriodicY c g) :
    |mean c (f*lap g) t| ≤ √(normSq c X t + normSq c Y t)*√(gradSq c g t) := by
  rw [h.parts hg pg,abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add
    (h.radial.cs (fun n => (h.tests n).1.dx) hg.dx)
    (h.circle.cs (fun n => (h.tests n).1.dy) hg.dy)).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  have he (a b d e : ℝ) : (a*d+b*e)^2 ≤ (a^2+b^2)*(d^2+e^2) := by
    linarith only [sq_nonneg (a*e-b*d)]
  have hi := he (√(normSq c X t)) (√(normSq c Y t))
    (√(normSq c (dx g) t)) (√(normSq c (dy g) t))
  simp only [Real.sq_sqrt (normSq_nonneg _ _ _)] at hi
  rw [mul_pow,Real.sq_sqrt (add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)),
    Real.sq_sqrt (gradSq_nonneg _ _ _)]
  exact hi

end Truncation

open Truncation

theorem excursion_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    let H := Excursions.loss c u Excursions.residualPart
    let S := mean c (Excursions.residual c u * lap u.n)
    HasDerivAt (Excursions.stored c u) (-c.μ*H t + (c.μ-c.D)*S t) t ∧
    |S t| ≤ √(H t)*√(gradSq c u.n t) := by
  intro H S
  refine ⟨?_,(residual_graph hu ht.le).force hu.density_smooth hu.periodicN⟩
  have h := (rate_upper hu ht).add (rate_lower hu ht)
  have hh : H t = Excursions.loss c u Excursions.upperPart t +
      Excursions.loss c u Excursions.lowerPart t := (excursion_derivatives c u hu t ht.le).2.2.2.2
  have hs : S t = mean c (Lifted.above c u*lap u.n) t - mean c (Lifted.below c u*lap u.n) t := by
    unfold S Excursions.residual
    rw [sub_mul,regular_sub ((above_reg hu).prod hu.density_smooth.lap.cont)
      ((below_reg hu).prod hu.density_smooth.lap.cont) c ht.le]
  convert! h using 1
  · funext s
    simp only [Excursions.stored,Pi.add_apply]
    ring
  · rw [hh,hs]
    ring

end Transport.Proofs
end
