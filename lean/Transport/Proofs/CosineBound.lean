/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Bandwidth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Finset
namespace Transport.Proofs.Tail

def length₂ (N : ℕ) (x : ℕ → ℂ) := √(∑ i ∈ range N, ‖x i‖^2)

lemma length_sq (N : ℕ) (x : ℕ → ℂ) :
    length₂ N x ^ 2 = ∑ i ∈ range N, ‖x i‖^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma length_nonneg (N : ℕ) (x : ℕ → ℂ) : 0 ≤ length₂ N x :=
  Real.sqrt_nonneg _

lemma length_product (N : ℕ) (x y : ℕ → ℂ) :
    ∑ i ∈ range N, ‖x i‖*‖y i‖ ≤ length₂ N x * length₂ N y := by
  simpa only [Real.sqrt_sq (norm_nonneg _), length₂] using
    Real.sum_sqrt_mul_sqrt_le (range N) (fun i => sq_nonneg ‖x i‖) (fun i => sq_nonneg ‖y i‖)

lemma amp_nonneg (a : Harmonics) : 0 ≤ amplitude a := by
  simpa using row_bound a 0 0

private lemma row_action (a : Harmonics) (N i : ℕ) (x : ℕ → ℂ) :
    ‖cosAction a N x i‖^2 ≤
      amplitude a * ∑ j ∈ range N, |cosEntry a i j| * ‖x j‖^2 := by
  let w := fun j => |cosEntry a i j|
  have hw (j) : 0 ≤ w j := abs_nonneg _
  have hc : ‖cosAction a N x i‖ ≤
      √(∑ j ∈ range N, w j) * √(∑ j ∈ range N, w j*‖x j‖^2) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le (range N) hw
      (fun j => mul_nonneg (hw j) (sq_nonneg ‖x j‖)))
    apply sum_le_sum
    intro j _
    rw [Real.sqrt_mul (hw j),← mul_assoc,Real.mul_self_sqrt (hw j),
      Real.sqrt_sq (norm_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans ?_
  have hnonneg := sum_nonneg (s := range N)
    (fun j _ => mul_nonneg (hw j) (sq_nonneg ‖x j‖))
  rw [mul_pow,Real.sq_sqrt (sum_nonneg (fun j _ => hw j)),Real.sq_sqrt hnonneg]
  exact mul_le_mul_of_nonneg_right (row_bound a N i) hnonneg

/-- The two cuts at the ends of the sine basis need no end correction. -/
theorem action_bound (a : Harmonics) (N : ℕ) (x : ℕ → ℂ) :
    length₂ N (cosAction a N x) ≤ amplitude a * length₂ N x := by
  apply le_of_sq_le_sq _ (mul_nonneg (amp_nonneg a) (length_nonneg N x))
  rw [length_sq,mul_pow,length_sq, sq, mul_assoc]
  refine (sum_le_sum (fun i _ => row_action a N i x)).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (amp_nonneg a)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col_bound a N j) (sq_nonneg _)

lemma action_product (a : Harmonics) (N : ℕ) (x y : ℕ → ℂ) :
    ∑ i ∈ range N, ‖cosAction a N x i‖*‖y i‖ ≤ amplitude a * length₂ N x * length₂ N y :=
  (length_product N _ _).trans
    (mul_le_mul_of_nonneg_right (action_bound a N x) (length_nonneg N y))

end Transport.Proofs.Tail
end
