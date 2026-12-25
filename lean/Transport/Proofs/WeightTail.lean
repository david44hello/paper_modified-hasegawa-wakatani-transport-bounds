/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RationalRows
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

lemma tail_target {i : ℕ} (hi : 40 ≤ i) : envelope (i+1) ≤ 51/75650 := by
  have h : (41:ℝ) ≤ ↑(i+1) := by exact_mod_cast (show 41 ≤ i+1 by omega)
  rw [envelope,ite_eq_right (by omega)]
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  nlinarith only [h]

lemma mass_eight : amplitude (coefficients 8) = 16/17 := by
  norm_num [amplitude,coefficients]

lemma eight_eq : eightTerms = coefficients 8 := by
  simp only [eightTerms,show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp [coefficients]

lemma bound_of_test {n : ℕ} {w : List ℕ} {f : ℚ} (hn : n ≤ 8) (hf : 0 < (f:ℝ))
    (h : allRows n f w = true)
    (ht : 51/75650 ≤ (f:ℝ)*(1-amplitude (coefficients n))) :
    Dominates (cosine n) f envelope := by
  have hw := fun i hi => (row_verified h i hi).1
  apply multiplier_of_rows n 40 f hf.le _ hw
  intro i N hn'
  rcases lt_or_ge i 40 with hi|hi
  · exact (row_verified h i hi).2.le.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (row_short n hn _ hw i N hi hn') 1) hf.le)
  · exact ((tail_target hi).trans ht).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (row_long n _ hi N) 1) hf.le)

end Weighted
open Weighted

theorem weight_eight_tail (i N : ℕ) (hi : 40 ≤ i) :
    0 < (726987/15130000:ℝ) ∧
    726987/15130000 ≤ 8283/10000*(1 - ∑ j ∈ Finset.range N, |cosEntry Weight.eightTerms i j|) -
      Weight.envelope (i+1) := by
  rw [eight_eq]
  have hr := (row_bound (coefficients 8) N i).trans_eq mass_eight
  exact ⟨by norm_num,by linarith only [hr,tail_target hi]⟩

theorem weight_percentages :
    (1-17/20:ℚ) = 15/100 ∧ (1-8283/10000:ℚ) = 1717/10000 ∧
      (2545/100000:ℚ) < 1-(8283/10000)/(17/20) ∧
      (1-(8283/10000)/(17/20):ℚ) < 2555/100000 := by decide +kernel

end Transport.Proofs
end
