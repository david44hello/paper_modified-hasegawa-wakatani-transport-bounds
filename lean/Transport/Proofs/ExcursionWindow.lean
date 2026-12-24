/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionForce
public import Transport.Proofs.WallProjected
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

lemma loss_nonneg (c : Params) (u : Fields) (t : ℝ) : 0 ≤ loss c u residualPart t :=
  add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)

lemma cost_nonneg (c : Params) (u : Fields) (t : ℝ) : 0 ≤ stored c u t :=
  div_nonneg (add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)) (by norm_num)

lemma loss_cont (hu : Solution c u .stressFree) :
    ContinuousOn (loss c u residualPart) (Ici 0) := by
  refine (regular_mean_cont ((residual_reg hu).prod (pv_smooth hu).lap.cont) c).neg.congr ?_
  intro t ht
  exact (neg_eq_iff_eq_neg.mpr (residual_loss hu ht)).symm

lemma root {μ X A C T : ℝ} (hm : 0 < μ) (ha : 0 ≤ A)
    (h : μ*X^2 ≤ A*X+C/T) : X ≤ A/μ+√(C/(μ*T)) := by
  rw [← sub_le_iff_le_add']
  rcases le_total X (A/μ) with hx|hx
  · exact (sub_nonpos.mpr hx).trans (sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have hb : X*(X-A/μ) ≤ C/(μ*T) := by
    rw [show C/(μ*T) = C/T/μ by ring, le_div_iff₀ hm]
    rw [show X*(X-A/μ)*μ = μ*X^2-A*X by field_simp]
    linarith only [h]
  linarith only [hb,mul_nonneg (div_nonneg ha hm.le) (sub_nonneg.mpr hx)]

end Truncation

open Truncation

theorem excursion_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let H := Excursions.loss c u Excursions.residualPart
    let X := √(avg H T)
    let Y := √(avg (gradSq c u.n) T)
    let C := Excursions.stored c u 0
    ContinuousOn H (Ici 0) ∧ X^2 = avg H T ∧
    c.μ*X^2 ≤ |c.μ-c.D| * avg (fun s => √(H s)*√(gradSq c u.n s)) T + C/T ∧
    c.μ*X^2 ≤ |c.μ-c.D| * Y*X + C/T ∧ X ≤ |c.μ-c.D| * Y/c.μ + √(C/(c.μ*T)) := by
  intro H X Y C
  let S := mean c (Excursions.residual c u * lap u.n)
  let P := gradSq c u.n
  have hh : ContinuousOn H (Ici 0) := loss_cont hu
  have hp : ContinuousOn P (Ici 0) := grad_cont hu.density_smooth c
  have hs : ContinuousOn S (Ici 0) :=
    regular_mean_cont ((residual_reg hu).prod hu.density_smooth.lap.cont) c
  have hc : ContinuousOn (Excursions.stored c u) (Ici 0) :=
    ((regular_norm_cont (above_reg hu) c).add (regular_norm_cont (below_reg hu) c)).div_const 2
  have hx : X^2 = avg H T := Real.sq_sqrt (avg_nonneg (loss_nonneg c u) hT)
  have hr := integrate_rate (H := fun t => -c.μ*H t + (c.μ-c.D)*S t)
    hc ((hh.const_mul (-c.μ)).add (hs.const_mul (c.μ-c.D)))
    (fun t ht => (excursion_rate c u hu t ht).1) hT
  rw [avg_add (hh.const_mul _) (hs.const_mul _) hT,avg_mul,avg_mul,sub_div] at hr
  have h1 : (c.μ-c.D)*avg S T ≤ |c.μ-c.D| * avg (fun s => √(H s)*√(P s)) T := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((avg_abs S hT).trans ?_) (abs_nonneg _)
    exact avg_mono hs.abs (hh.sqrt.mul hp.sqrt) (fun t ht => (excursion_rate c u hu t ht).2) hT
  have h2 : c.μ*X^2 ≤ |c.μ-c.D| * avg (fun s => √(H s)*√(P s)) T + C/T := by
    rw [hx]
    unfold C
    linarith only [h1,hr,div_nonneg (cost_nonneg c u T) hT.le]
  have h3 : c.μ*X^2 ≤ |c.μ-c.D| * Y*X + C/T := by
    have h4 : avg (fun s => √(H s)*√(P s)) T ≤ X*Y :=
      WallEstimate.avg_geom hh hp (loss_nonneg c u) (gradSq_nonneg c u.n) hT
    rw [mul_assoc,mul_comm Y X]
    exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) le_rfl)
  exact ⟨hh,hx,h2,h3,Truncation.root c.visc_pos (mul_nonneg (abs_nonneg _) (sqrt_nonneg _)) h3⟩

end Transport.Proofs
end
