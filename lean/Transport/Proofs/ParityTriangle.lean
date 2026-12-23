/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ParityPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Transport.Proofs.Parity

lemma cross_pair (P : Profile) (c : Params) (k : ℝ) (L : ℕ)
    (n q : ℕ → ℂ) (par a b : ℕ) (hi : 2*a+par < L) (hab : a < b) :
    let i := 2*a+par
    let j := 2*b+par
    let B := off P c k L par
    cross P k n q i j = 2 * (
      (realPair (n i) (B (2*a) (2*b)*n j) + realPair (n i) (B (2*a) (2*b+1)*q j)) +
      (realPair (q i) (B (2*a+1) (2*b)*n j) + realPair (q i) (B (2*a+1) (2*b+1)*q j))) := by
  have h0 (t : ℕ) : (2*t)%2 = 0 := by omega
  have h1 (t : ℕ) : (2*t+1)%2 = 1 := by omega
  have hne : 2*a+par ≠ 2*b+par := by omega
  simp only [cross,interaction,off,radial_even,radial_odd,h0,h1,hi,hne,↓reduceIte,
    one_ne_zero,zero_ne_one,false_and,and_false,and_self,pair_entry,speed,
    mul_add Complex.I,Tail.pair_sum]
  let i := 2*a+par
  let j := 2*b+par
  rw [entry_symm P.a j i,entry_symm P.b j i,entry_symm P.p j i,
    pair_swap (q j) (q i),quarter_reverse (n i) (n j),quarter_reverse (q i) (n j),
    quarter_reverse (n i) (q j),quarter_reverse (q i) (q j)]
  simp only [div_eq_mul_inv]
  ring

def upperPair (B : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (i j : ℕ) :=
  if i < j then realPair (v i) (B i j*v j) else 0

def four (B : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (a b : ℕ) :=
  2*((realPair (v (2*a)) (B (2*a) (2*b)*v (2*b)) +
      realPair (v (2*a)) (B (2*a) (2*b+1)*v (2*b+1))) +
     (realPair (v (2*a+1)) (B (2*a+1) (2*b)*v (2*b)) +
      realPair (v (2*a+1)) (B (2*a+1) (2*b+1)*v (2*b+1))))

def pairedRow (N : ℕ) (A : ℕ → ℝ) (B : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (a : ℕ) :=
  A (2*a)*‖v (2*a)‖^2 + A (2*a+1)*‖v (2*a+1)‖^2 +
    2*realPair (v (2*a)) (B (2*a) (2*a+1)*v (2*a+1)) +
    ∑ b ∈ range N, if a < b then four B v a b else 0

lemma four_group (B : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (a b : ℕ) :
    2*((upperPair B v (2*a) (2*b) + upperPair B v (2*a) (2*b+1)) +
       (upperPair B v (2*a+1) (2*b) + upperPair B v (2*a+1) (2*b+1))) =
    (if b = a then 2*realPair (v (2*a)) (B (2*a) (2*a+1)*v (2*a+1)) else 0) +
    (if a < b then four B v a b else 0) := by
  rcases lt_trichotomy a b with h|h|h
  · simp only [upperPair,ite_eq_left (show 2*a < 2*b by omega),
      ite_eq_left (show 2*a < 2*b+1 by omega),ite_eq_left (show 2*a+1 < 2*b by omega),
      ite_eq_left (show 2*a+1 < 2*b+1 by omega),ite_eq_right h.ne',ite_eq_left h,zero_add,four]
  · subst b
    simp [upperPair]
  · simp only [upperPair,ite_eq_right (show ¬2*a < 2*b by omega),
      ite_eq_right (show ¬2*a < 2*b+1 by omega),ite_eq_right (show ¬2*a+1 < 2*b by omega),
      ite_eq_right (show ¬2*a+1 < 2*b+1 by omega),ite_eq_right h.ne,ite_eq_right h.not_gt,
      zero_add,mul_zero]

lemma upper_rows (N : ℕ) (A : ℕ → ℝ) (B : ℕ → ℕ → ℂ) (v : ℕ → ℂ) :
    Schur.upper (2*N) A B v = ∑ a ∈ range N, pairedRow N A B v a := by
  rw [Schur.upper,paired_sum]
  refine sum_congr rfl fun a ha => ?_
  change A (2*a)*‖v (2*a)‖^2 + 2*(∑ j ∈ range (2*N), upperPair B v (2*a) j) +
    (A (2*a+1)*‖v (2*a+1)‖^2 + 2*(∑ j ∈ range (2*N), upperPair B v (2*a+1) j)) = _
  rw [paired_sum,paired_sum,add_add_add_comm,← mul_add,← sum_add_distrib,mul_sum]
  simp_rw [four_group]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left ha,pairedRow]
  simp only [add_assoc]

end Transport.Proofs.Parity
