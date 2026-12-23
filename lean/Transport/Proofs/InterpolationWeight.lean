/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InterpolationReserve
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Interpolation
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

variable {r : ℝ}

def weightSum (N : ℕ) (q : ℕ → ℂ) :=
  ∑ i ∈ Finset.range N, realPair (q i) (q i + cosAction (scaleHarmonics 1 B2.p) N q i)

lemma weight_upper (N : ℕ) (q : ℕ → ℂ) :
    weightSum N q ≤ 2 * ∑ i ∈ Finset.range N, ‖q i‖^2 := by
  let a := scaleHarmonics 1 B2.p
  have ha : amplitude a ≤ 1 := by norm_num [a,B2,amplitude,scaleHarmonics]
  have he : ∑ i ∈ Finset.range N, realPair (q i) (cosAction a N q i) ≤
      ∑ i ∈ Finset.range N, ‖q i‖^2 := by
    refine le_trans (b := ∑ i ∈ Finset.range N, ‖cosAction a N q i‖*‖q i‖) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact (le_abs_self _).trans (Tail.pair_bound _ _)
    · refine (Tail.action_product a N q q).trans ?_
      rw [mul_assoc,← sq,Tail.length_sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha
  simp only [weightSum,Tail.pair_sum,Tail.pair_self,Finset.sum_add_distrib]
  rw [two_mul]
  exact add_le_add_right he _

lemma lower_reserve (hc : B2.At c c.G) (m : ℕ) (hm : 1 ≤ m)
    (N : ℕ) (n q : ℕ → ℂ) :
    1/100000 * (∑ i ∈ Finset.range N, ‖q i‖^2) ≤ (profile 0).block (lower c) m N n q := by
  rw [block_entry,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change _ ≤ Tail.entry _ _ _ _ _ _ (cosAction (scaleHarmonics 0 B2.a) N n i)
    (cosAction (scaleHarmonics 0 B2.b) N q i) (cosAction (scaleHarmonics 1 B2.p) N q i)
  rw [slope_zero,slope_zero]
  exact entry_reserve hc i m hm _ _ _

theorem weighted_reserve (hc : B2.At c c.G) (m : ℕ) (hm : 1 ≤ m)
    (N : ℕ) (n q : ℕ → ℂ) (hr : r ∈ Icc (0:ℝ) 1) :
    r*B2.γ * weightSum N q ≤ (profile 0).block (lower c) m N n q := by
  have hg : 0 ≤ (B2.γ:ℝ) := by norm_num [B2]
  have hs : 0 ≤ ∑ i ∈ Finset.range N, ‖q i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (weight_upper N q) (mul_nonneg hr.1 hg)).trans ?_
  rw [← mul_assoc]
  refine le_trans ?_ (lower_reserve hc m hm N n q)
  exact mul_le_mul_of_nonneg_right (by norm_num [B2]; linarith only [hr.2]) hs

end Transport.Proofs.Interpolation
