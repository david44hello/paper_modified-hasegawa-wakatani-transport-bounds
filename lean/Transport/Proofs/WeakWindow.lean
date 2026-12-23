/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeakMix
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
open scoped Topology
namespace Transport.Proofs

namespace WeakLift
open Lifted
variable {A t T : ℝ} {c : Params} {u : Fields} {τ d p b : ℝ → ℝ} {f : Field}

lemma avg_eq_on {F H : ℝ → ℝ} (hT : 0 < T) (h : ∀ t ≥ 0, F t = H t) :
    avg F T = avg H T := by
  unfold avg
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hT.le (fun t ht => h t ht.1.le)

lemma avg_add_fn {F H : ℝ → ℝ} (hf : ContinuousOn F (Ici 0))
    (hh : ContinuousOn H (Ici 0)) (hT : 0 < T) :
    avg (F+H) T = avg F T + avg H T := avg_add hf hh hT

lemma grad_window (c : Params) (h : Trace A τ d) (hf : smooth f) (hT : 0 < T) :
    avg (gradient c f (Lifted.slope A d)) T =
      avg (gradSq c f) T - 2*avg (mean c (radialWeight (Lifted.slope A d) (dx f))) T +
        (cost d-A^2) := by
  have hg := grad_cont hf c
  have hx := (slope_cont c h hf.dx).const_mul 2
  have hk : ContinuousOn (fun _ : ℝ => cost d-A^2) (Ici 0) := continuousOn_const
  refine (avg_eq_on (H := (gradSq c f - (fun t => 2*mean c
    (radialWeight (Lifted.slope A d) (dx f)) t)) + (fun _ => cost d-A^2)) hT
      (fun _ ht => gradient_eq c hf h ht)).trans ?_
  rw [avg_add_fn (hg.sub hx) hk hT,avg_sub_fn hg hx hT,avg_mul,avg_const _ hT]

lemma drive_window {wall : Wall} (hu : Solution c u wall) (h : Trace A τ d) (hf : smooth f)
    (hs : ∀ t ≥ 0, A * mean c (f * dy u.φ) t = -c.G*flux c u t)
    (b : ℝ → ℝ) (hT : 0 < T) :
    avg (drift c u f d b) T = -c.G*avg (flux c u) T -
      avg (mean c (radialWeight (Lifted.slope A d) (f*dy u.φ))) T := by
  have hg := (flux_cont hu).const_mul (-c.G)
  have hx := slope_cont c h (hf.mul hu.potential_smooth.dy)
  rw [← avg_mul,← avg_sub hg hx hT]
  apply avg_eq_on hT
  intro t ht
  rw [drift_eq hu h hf ht,hs t ht]

lemma window {wall : Wall} (hu : Solution c u wall) (h : Trace A τ d) (hf : smooth f)
    (hs : ∀ t ≥ 0, A * mean c (f * dy u.φ) t = -c.G*flux c u t)
    (hm : ∀ t > 0, HasDerivAt (mean c (radialWeight (offset A τ) f))
      (momentRate c u f (Lifted.slope A d) t) t)
    (hT : 0 < T) :
    let b := offset A τ
    let g := Lifted.slope A d
    c.D*avg (gradient c f g) T + 2*avg (drift c u f d b) T =
      c.D*avg (gradSq c f) T + c.D*(cost d-A^2) - 2*c.G*avg (flux c u) T +
        2*((mean c (radialWeight b f) T - mean c (radialWeight b f) 0)/T) := by
  have hb : ContinuousOn (mean c (radialWeight (offset A τ) f)) (Ici 0) :=
    regular_mean_cont ((radial_regular (offset_cont h)).prod hf.cont) c
  have hy := (slope_cont c h (hf.mul hu.potential_smooth.dy)).const_mul (-1)
  have hx := (slope_cont c h hf.dx).const_mul c.D
  have hi := integrate_rate hb (hy.sub hx) (fun t ht => by
    simp only [Pi.sub_apply,neg_one_mul]
    exact hm t ht) hT
  rw [avg_sub_fn hy hx hT,avg_mul,avg_mul] at hi
  dsimp only
  rw [grad_window c h hf hT,drive_window hu h hf hs _ hT]
  linarith only [hi]

end WeakLift

end Transport.Proofs
end
