/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SchurRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Finset
namespace Transport.Proofs.Schur

private lemma pair_error {δ s : ℝ} {a b : ℂ} (hd : 0 ≤ δ)
    (h : ‖a - (s:ℂ)*b‖ ≤ δ) (x y : ℂ) :
    2*realPair x (a*y) ≤ s*(2*realPair x (b*y)) + δ*(‖x‖^2 + ‖y‖^2) := by
  have he : realPair x ((a - (s:ℂ)*b)*y) = realPair x (a*y) - s*realPair x (b*y) := by
    simp [realPair]
    ring
  have hb := (le_abs_self _).trans (Tail.pair_bound x ((a - (s:ℂ)*b)*y))
  rw [he,norm_mul] at hb
  have hm := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (norm_nonneg y)) (norm_nonneg x))
  linarith only [hm,mul_nonneg hd (sq_nonneg (‖x‖ - ‖y‖))]

private lemma budget (n : ℕ) (δ : ℝ) (v : ℕ → ℂ) :
    (∑ i ∈ range n, ∑ j ∈ range n, δ*(‖v i‖^2 + ‖v j‖^2)) =
      ∑ i ∈ range n, 2*n*δ*‖v i‖^2 := by
  simp only [mul_add,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  ring

/-- Bound the full form after paying both incident vertices for each
off-diagonal approximation. All entries are compared after scaling. -/
theorem compare (n d : ℕ) (a : ℕ → ℕ) (b : ℕ → ℕ → Pair)
    (A : ℕ → ℝ) (B : ℕ → ℕ → ℂ) {s δ : ℝ} (hd : 0 ≤ δ)
    (ha : ∀ i < n, (a i:ℝ) + 2*n*δ ≤ s*A i)
    (hb : ∀ i < n, ∀ j < n, i < j → ‖filled d b i j - (s:ℂ)*B i j‖ ≤ δ)
    (v : ℕ → ℂ) :
    form (triangle n d a b) v ≤ s*upper n A B v := by
  have hdiag := sum_le_sum (s := range n) fun i hi =>
    mul_le_mul_of_nonneg_right (ha i (mem_range.mp hi)) (sq_nonneg ‖v i‖)
  simp only [add_mul,sum_add_distrib,mul_assoc s] at hdiag
  have hoff : (∑ i ∈ range n, ∑ j ∈ range n,
      2*(if i < j then realPair (v i) (filled d b i j*v j) else 0)) ≤
      ∑ i ∈ range n, ∑ j ∈ range n,
        (s*(2*(if i < j then realPair (v i) (B i j*v j) else 0)) + δ*(‖v i‖^2 + ‖v j‖^2)) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    split
    · exact pair_error hd (hb i (mem_range.mp hi) j (mem_range.mp hj) ‹_›) (v i) (v j)
    · simp only [mul_zero,zero_add]
      positivity
  rw [← budget] at hdiag
  simp only [sum_add_distrib,← mul_sum] at hoff hdiag
  rw [triangle_form]
  simp only [upper,sum_add_distrib,← mul_sum]
  linarith only [hoff,hdiag]

theorem certified (n d : ℕ) (a : ℕ → ℕ) (b : ℕ → ℕ → Pair)
    (A : ℕ → ℝ) (B : ℕ → ℕ → ℂ) {s δ : ℝ} (hs : 0 < s) (hd : 0 ≤ δ)
    (ha : ∀ i < n, (a i:ℝ) + 2*n*δ ≤ s*A i)
    (hb : ∀ i < n, ∀ j < n, i < j → ‖filled d b i j - (s:ℂ)*B i j‖ ≤ δ)
    (h : check n (triangle n d a b) = true) (v : ℕ → ℂ) :
    0 ≤ upper n A B v :=
  nonneg_of_mul_nonneg_right ((check_nonneg n _ h v).trans (compare n d a b A B hd ha hb v)) hs

end Transport.Proofs.Schur
end
