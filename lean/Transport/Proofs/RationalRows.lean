/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RowScaling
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

def rationalEntry (i j : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 =>
    let value := 1/(4*((n:ℚ)+1)^2-1)
    let rest := rationalEntry i j n
    if i-j+(j-i) = 2*(n+1) then rest-value
    else if i+j+2 = 2*(n+1) then rest+value else rest

def rowWeight (w : List ℕ) (i : ℕ) : ℚ := (w[i]?.getD 0 : ℕ)

def rowCharge (n : ℕ) (w : List ℕ) (i j : ℕ) : ℚ :=
  let x := rationalEntry i j n
  if i = j then -x else
    if i < 40 ∧ j < 40 then |x| * (rowWeight w j / rowWeight w i) else |x|

def rowTest (n : ℕ) (f : ℚ) (w : List ℕ) (i : ℕ) : Bool :=
  let loss := ((List.range 56).map (rowCharge n w i)).sum
  let target := if i = 0 then 1 else 51/(5*(1+9*((i:ℚ)+1)^2))
  decide (0 < rowWeight w i ∧ target < f*(1-loss))

def allRows (n : ℕ) (f : ℚ) (w : List ℕ) : Bool :=
  (List.range 40).all (rowTest n f w)

def weights (w : List ℕ) (i : ℕ) := (rowWeight w i:ℝ)

lemma rational_entry_real (i j n : ℕ) :
    (rationalEntry i j n:ℝ) = cosEntry (coefficients n) i j := by
  induction n with
  | zero => simp [coefficients,cosEntry,rationalEntry]
  | succ n ih =>
    rw [rationalEntry,coefficients]
    simp only [cosEntry,List.map_cons,List.sum_cons] at ih ⊢
    split_ifs <;> first | omega | (push_cast; rw [ih]; ring)

lemma row_charge_real (n : ℕ) (w : List ℕ) (i j : ℕ) :
    (rowCharge n w i j:ℝ) = splitCost (coefficients n) 40 (weights w) i j := by
  unfold rowCharge splitCost weights
  split_ifs <;> simp only [Rat.cast_div,Rat.cast_abs,Rat.cast_mul,Rat.cast_neg,rational_entry_real]

private lemma sum_charges (M n : ℕ) (w : List ℕ) (i : ℕ) :
    (((List.range M).map (rowCharge n w i)).sum:ℝ) =
      ∑ j ∈ range M, splitCost (coefficients n) 40 (weights w) i j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      Rat.cast_add,ih,row_charge_real,sum_range_succ]

lemma row_verified {n : ℕ} {f : ℚ} {w : List ℕ} (h : allRows n f w = true)
    (i : ℕ) (hi : i < 40) :
    0 < weights w i ∧ envelope (i+1) <
      (f:ℝ)*(1 - ∑ j ∈ range 56, splitCost (coefficients n) 40 (weights w) i j) := by
  have hr := List.all_eq_true.mp h _ (List.mem_range.mpr hi)
  simp only [rowTest,decide_eq_true_eq] at hr
  refine ⟨Rat.cast_pos.mpr hr.1,?_⟩
  have hh := (fun x y : ℚ => (show x < y → (x:ℝ) < y from Rat.cast_lt.mpr)) _ _ hr.2
  rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,sum_charges] at hh
  unfold envelope
  by_cases h0 : i = 0
  · subst i; simpa using hh
  · rw [ite_eq_right (show i+1 ≠ 1 by omega)]
    rw [ite_eq_right h0] at hh
    push_cast at hh ⊢
    exact hh

lemma coeff_band (n : ℕ) : ∀ e ∈ coefficients n, e.1 ≤ 2*n := by
  induction n with
  | zero => simp [coefficients]
  | succ n ih =>
    simp only [coefficients,List.mem_cons]
    rintro e (rfl|he)
    · exact le_rfl
    · exact (ih _ he).trans (by omega)

lemma row_short (n : ℕ) (hn : n ≤ 8) (w : ℕ → ℝ) (hw : ∀ i < 40, 0 < w i)
    (i N : ℕ) (hi : i < 40) (hiN : i < N) :
    (∑ j ∈ range N, splitCost (coefficients n) 40 w i j) ≤
      ∑ j ∈ range 56, splitCost (coefficients n) 40 w i j := by
  rcases le_total N 56 with h|h
  · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
    intro j _ hj
    have := mt Finset.mem_range.mpr hj
    rw [splitCost,ite_eq_right (show i ≠ j by omega)]
    split
    · rename_i h'
      exact mul_nonneg (abs_nonneg _) (div_nonneg (hw j h'.2).le (hw i hi).le)
    · exact abs_nonneg _
  · apply le_of_eq
    symm
    apply sum_subset (range_mono h)
    intro j _ hj
    have := mt Finset.mem_range.mpr hj
    have he := cosine_band (coefficients n) (2*n) i j (coeff_band n) (.inl (by omega))
    simp [splitCost,he]

lemma row_long (n : ℕ) (w : ℕ → ℝ) {i : ℕ} (hi : 40 ≤ i) (N : ℕ) :
    (∑ j ∈ range N, splitCost (coefficients n) 40 w i j) ≤ amplitude (coefficients n) := by
  refine le_trans ?_ (row_bound _ N i)
  apply sum_le_sum
  intro j _
  rw [splitCost,ite_eq_right (show ¬ (i < 40 ∧ j < 40) by omega)]
  split
  · exact neg_le_abs _
  · exact le_rfl

end Weighted
end Transport.Proofs
end
