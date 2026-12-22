/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeightTail
public import Transport.Defs.Charged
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
open Weight

namespace Weighted
open Finset

private lemma account (w : ℕ → ℝ) {i : ℕ} (hi : i < 40) :
    (∑ j ∈ range 56, splitCost eightTerms 40 w i j) =
      (∑ j ∈ range 40, splitCost eightTerms 40 w i j) + crossingFee i := by
  rw [show 56 = 40+16 by rfl,sum_range_add,crossingFee]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [splitCost,ite_eq_right (by omega),ite_eq_right (by omega)]

private lemma pay {w : List ℕ} (h : allRows 8 (8283/10000) w = true)
    {i : ℕ} (hi : i < 40) :
    8283/10000 * (∑ j ∈ range 40, splitCost eightTerms 40 (weights w) i j) <
      8283/10000 * (1-crossingFee i) - envelope (i+1) := by
  have hr := (row_verified h i hi).2
  rw [← eight_eq,account _ hi] at hr
  push_cast at hr
  linarith only [hr]

private lemma strict_sum {w : List ℕ} (h : allRows 8 (8283/10000) w = true)
    (x : ℕ → ℂ) (hx : ∃ i < 40, x i ≠ 0) :
    0 < ∑ i ∈ range 40, ((8283/10000*(1-crossingFee i)-envelope (i+1))*‖x i‖^2 +
      8283/10000 * ∑ j ∈ range 40, cosEntry eightTerms i j * realPair (x i) (x j)) := by
  have hh := row_cost eightTerms 40 (weights w) (fun i hi => (row_verified h i hi).1) 40 x
  have hstrict :
      (∑ i ∈ range 40, 8283/10000 * (∑ j ∈ range 40, splitCost eightTerms 40 (weights w) i j)*‖x i‖^2) <
      ∑ i ∈ range 40, (8283/10000 * (1-crossingFee i) - envelope (i+1))*‖x i‖^2 := by
    apply sum_lt_sum
    · exact fun i hi => mul_le_mul_of_nonneg_right (pay h (Finset.mem_range.mp hi)).le (sq_nonneg _)
    · obtain ⟨i,hi,hn⟩ := hx
      exact ⟨i,Finset.mem_range.mpr hi,
        mul_lt_mul_of_pos_right (pay h hi) (sq_pos_of_pos (norm_pos_iff.mpr hn))⟩
  simp only [mul_assoc (8283/10000:ℝ),← mul_sum] at hstrict
  rw [sum_add_distrib,← mul_sum]
  linarith only [hh,hstrict]

lemma blocks_of_test {w : List ℕ} (h : allRows 8 (8283/10000) w = true)
    (par : ℕ) (hp : par < 2) (v : ℕ → ℂ) (hv : ∃ i < 20, v i ≠ 0) : 0 < charged par v := by
  unfold charged
  dsimp only
  apply strict_sum h
  obtain ⟨i,hi,hv⟩ := hv
  refine ⟨2*i+par,by omega,?_⟩
  rwa [ite_eq_left (show (2*i+par)%2 = par by omega),show (2*i+par)/2 = i by omega]

end Weighted
end Transport.Proofs
end
