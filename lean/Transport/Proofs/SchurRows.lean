/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SchurPositive
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Transport.Proofs.Schur

/-- Rows store the diagonal and at most d subsequent complex coefficients.
The last row consists solely of its diagonal. -/
def triangle (n d : ℕ) (a : ℕ → ℕ) (b : ℕ → ℕ → Pair) : Triangle :=
  (List.range n).map fun i => (a i,
    (List.range (min (n-(i+1)) d)).map fun j => b i (i+1+j))

def upper (n : ℕ) (A : ℕ → ℝ) (B : ℕ → ℕ → ℂ) (v : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range n, (A i * ‖v i‖^2 +
    2 * ∑ j ∈ range n, if i < j then realPair (v i) (B i j * v j) else 0)

def filled (d : ℕ) (b : ℕ → ℕ → Pair) (i j : ℕ) : ℂ :=
  if j ≤ i+d then decode (b i j) else 0

lemma linear_sum (n : ℕ) (b : ℕ → Pair) (v : ℕ → ℂ) :
    linear ((List.range n).map b) v = ∑ i ∈ range n, decode (b i)*v i := by
  induction n generalizing b v with
  | zero => simp [linear]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,linear,ih,sum_range_succ',add_comm]
    rfl

lemma form_sum (n : ℕ) (row : ℕ → ℕ × List Pair) (v : ℕ → ℂ) :
    form ((List.range n).map row) v =
    ∑ i ∈ range n, (((row i).1:ℝ)*‖v i‖^2 +
      2*realPair (v i) (linear (row i).2 (fun j => v (i+1+j)))) := by
  induction n generalizing row v with
  | zero => simp [form]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,form,ih,sum_range_succ',add_comm]
    simp only [Function.comp_apply,shift,Nat.succ_eq_add_one]
    simp only [Nat.add_right_comm _ 1, Nat.zero_add]
    rfl

lemma pair_linear_sum (n : ℕ) (a : ℂ) (b : ℕ → Pair) (v : ℕ → ℂ) :
    realPair a (linear ((List.range n).map b) v) =
      ∑ i ∈ range n, realPair a (decode (b i)*v i) := by
  rw [linear_sum]
  induction n with
  | zero => simp [realPair]
  | succ n ih => rw [sum_range_succ,sum_range_succ,Tail.pair_sum,ih]

lemma row_pairs {n i : ℕ} (hi : i < n) (d : ℕ) (b : ℕ → ℕ → Pair) (v : ℕ → ℂ) :
    (∑ j ∈ range (min (n-(i+1)) d), realPair (v i) (decode (b i (i+1+j))*v (i+1+j))) =
    ∑ j ∈ range n, if i < j then realPair (v i) (filled d b i j * v j) else 0 := by
  conv_rhs => rw [← Nat.add_sub_of_le (Nat.succ_le_of_lt hi),sum_range_add]
  rw [sum_eq_zero (s := range (i+1)) (by
    intro j hj
    have := mem_range.mp hj
    rw [ite_eq_right (show ¬ i < j by omega)]),zero_add]
  refine Eq.trans ?_ (sum_subset (range_mono (min_le_left (n-(i+1)) d)) (f := fun j =>
    if i < i+1+j then realPair (v i) (filled d b i (i+1+j) * v (i+1+j)) else 0) ?_)
  · apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [ite_eq_left (by omega),filled,ite_eq_left (by omega)]
  · intro j hj hn
    have := mem_range.mp hj
    have := mt mem_range.mpr hn
    simp [filled,show ¬ i+1+j ≤ i+d by omega,realPair]

theorem triangle_form (n d : ℕ) (a : ℕ → ℕ) (b : ℕ → ℕ → Pair) (v : ℕ → ℂ) :
    form (triangle n d a b) v = upper n (fun i => (a i:ℝ)) (filled d b) v := by
  rw [triangle,form_sum,upper]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [pair_linear_sum,row_pairs (mem_range.mp hi)]

end Transport.Proofs.Schur
end
