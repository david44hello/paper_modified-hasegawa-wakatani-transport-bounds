/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ParityTriangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Transport.Proofs.Parity

variable {N L d par : ℕ} {P : Profile}

lemma select_parity (hN : N%2 = 0) (hp : par < 2) (F : ℕ → ℝ)
    (h : ∀ j, j%2 ≠ par → F j = 0) :
    (∑ j ∈ range N, F j) = ∑ b ∈ range (N/2), F (2*b+par) := by
  rw [parity_sum N F hN]
  rcases (show par = 0 ∨ par = 1 by omega) with rfl|rfl
  · rw [sum_eq_zero (s := range (N/2)) (f := fun i => F (2*i+1))
      (fun _ _ => h _ (by omega)),add_zero]
    simp only [Nat.add_zero]
  · rw [sum_eq_zero (s := range (N/2)) (f := fun i => F (2*i))
      (fun _ _ => h _ (by omega)),zero_add]

lemma density_at (par : ℕ) (n q : ℕ → ℂ) (a : ℕ) :
    component par n q (2*a) = n (2*a+par) := by
  rw [component,ite_eq_left (by omega),radial_even]

lemma pv_at (par : ℕ) (n q : ℕ → ℂ) (a : ℕ) :
    component par n q (2*a+1) = q (2*a+par) := by
  rw [component,ite_eq_right (by omega),radial_odd]

lemma row_eq (hP : evenHarmonics P) (hN : N%2 = 0) (hp : par < 2) (c : Params)
    (k : ℝ) (L : ℕ) (m : ℝ) (n q : ℕ → ℂ) (a : ℕ) :
    cutRow P c k N L m n q (2*a+par) =
      pairedRow (N/2) (diag P c k L m par) (off P c k L par) (component par n q) a := by
  unfold pairedRow cutRow
  simp only [density_at,pv_at]
  by_cases hi : 2*a+par < L
  · rw [ite_eq_left hi,row,self_pair P c k L m n q par a hi]
    congr 1
    rw [select_parity hN hp _ (by
      intro j hj
      have hne : (2*a+par)%2 ≠ j%2 := by omega
      simp [cross_zero hP hne k n q])]
    refine sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · rw [ite_eq_left hab,ite_eq_left (show 2*a+par < 2*b+par by omega)]
      simp only [four,density_at,pv_at]
      exact cross_pair P c k L n q par a b hi hab
    · simp [hab,show ¬2*a+par < 2*b+par by omega]
  · have h0 (w : ℕ) : off P c k L par (2*a) w = 0 := by simp [off,hi]
    have h1 (w : ℕ) : off P c k L par (2*a+1) w = 0 := by simp [off,hi]
    simp [hi,diag,h0,h1,four,realPair,mul_add]

lemma sum_rows (hP : evenHarmonics P) (hN : N%2 = 0) (hp : par < 2) (c : Params)
    (k : ℝ) (L : ℕ) (m : ℝ) (n q : ℕ → ℂ) :
    (∑ a ∈ range (N/2), cutRow P c k N L m n q (2*a+par)) =
      Schur.upper N (diag P c k L m par) (off P c k L par) (component par n q) := by
  simp_rw [row_eq hP hN hp]
  rw [← upper_rows,show 2*(N/2) = N by omega]

theorem decomposition (hP : evenHarmonics P) (hL : L%2 = 0) (hd : d%2 = 0)
    (c : Params) (k m : ℝ) (n q : ℕ → ℂ) :
    P.augmented c k L d m n q =
      Schur.upper (L+d) (diag P c k L m 0) (off P c k L 0) (component 0 n q) +
      Schur.upper (L+d) (diag P c k L m 1) (off P c k L 1) (component 1 n q) := by
  have hN : (L+d)%2 = 0 := by omega
  rw [augmented_rows,parity_sum _ _ hN,
    ← sum_rows hP hN (by decide : 0 < 2),← sum_rows hP hN (by decide : 1 < 2)]
  simp only [Nat.add_zero]

theorem augmented_nonneg (hP : evenHarmonics P) (hL : L%2 = 0) (hd : d%2 = 0)
    (c : Params) (k m : ℝ)
    (h0 : ∀ v, 0 ≤ Schur.upper (L+d) (diag P c k L m 0) (off P c k L 0) v)
    (h1 : ∀ v, 0 ≤ Schur.upper (L+d) (diag P c k L m 1) (off P c k L 1) v)
    (n q : ℕ → ℂ) : 0 ≤ P.augmented c k L d m n q := by
  rw [decomposition hP hL hd]
  exact add_nonneg (h0 _) (h1 _)

end Transport.Proofs.Parity
