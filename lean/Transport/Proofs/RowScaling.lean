/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeightedPolynomial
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

/-- Use the relative scale inside the first J indices, and split every
crossing or tail pair evenly. Keep the sign on the diagonal. -/
def splitCost (a : Harmonics) (J : ℕ) (w : ℕ → ℝ) (i j : ℕ) :=
  if i = j then -cosEntry a i j
  else if i < J ∧ j < J then |cosEntry a i j| * (w j / w i)
  else |cosEntry a i j|

private lemma scaled_young {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x y : ℝ) :
    2*x*y ≤ q/p*x^2 + p/q*y^2 := by
  field_simp
  linarith only [sq_nonneg (q*x - p*y)]

private lemma pair_cost (a : Harmonics) (J : ℕ) (w : ℕ → ℝ) (hw : ∀ i < J, 0 < w i)
    (i j : ℕ) (x y : ℂ) (he : i = j → x = y) :
    -2*(cosEntry a i j * realPair x y) ≤
      splitCost a J w i j*‖x‖^2 + splitCost a J w j i*‖y‖^2 := by
  by_cases hi : i = j
  · rw [he hi,hi,Tail.pair_self]
    simp only [splitCost,↓reduceIte]
    exact le_of_eq (by ring)
  have ht := (neg_le_abs (cosEntry a i j*realPair x y))
  rw [abs_mul] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_left (Tail.pair_bound x y) (abs_nonneg _))
  rw [splitCost,splitCost,ite_eq_right hi,ite_eq_right (Ne.symm hi),entry_symm a j i]
  by_cases h : i < J ∧ j < J
  · rw [ite_eq_left h,ite_eq_left (And.symm h)]
    linarith only [hu,mul_le_mul_of_nonneg_left (scaled_young (hw i h.1) (hw j h.2) ‖x‖ ‖y‖)
      (abs_nonneg (cosEntry a i j))]
  · rw [ite_eq_right h,ite_eq_right (mt And.symm h)]
    linarith only [hu,mul_nonneg (abs_nonneg (cosEntry a i j)) (sq_nonneg (‖x‖-‖y‖))]

lemma row_cost (a : Harmonics) (J : ℕ) (w : ℕ → ℝ) (hw : ∀ i < J, 0 < w i)
    (N : ℕ) (v : ℕ → ℂ) :
    -(∑ i ∈ range N, ∑ j ∈ range N, cosEntry a i j * realPair (v i) (v j)) ≤
      ∑ i ∈ range N, (∑ j ∈ range N, splitCost a J w i j)*‖v i‖^2 := by
  have h := sum_le_sum (s := range N) fun i _ =>
    sum_le_sum (s := range N) fun j _ => pair_cost a J w hw i j (v i) (v j) (congrArg v)
  simp only [sum_add_distrib,← mul_sum] at h
  have he : (∑ i ∈ range N, ∑ j ∈ range N, splitCost a J w j i*‖v j‖^2) =
      ∑ i ∈ range N, ∑ j ∈ range N, splitCost a J w i j*‖v i‖^2 := sum_comm
  rw [he] at h
  simp only [sum_mul]
  linarith only [h]

lemma multiplier_of_rows (n J : ℕ) (f : ℝ) (hf : 0 ≤ f) (w : ℕ → ℝ)
    (hw : ∀ i < J, 0 < w i)
    (hc : ∀ i N, i < N → envelope (i+1) ≤
      f*(1 - ∑ j ∈ range N, splitCost (coefficients n) J w i j)) :
    Dominates (cosine n) f envelope := by
  intro N v
  simp_rw [cosine_eq]
  rw [cosine_poly _ (coefficients_pos n)]
  have hr := mul_le_mul_of_nonneg_left (row_cost (coefficients n) J w hw N v) hf
  have hs := sum_le_sum (s := range N) fun i hi =>
    mul_le_mul_of_nonneg_right (hc i N (mem_range.mp hi)) (sq_nonneg ‖v i‖)
  simp only [mul_sub,mul_one,sub_mul,mul_assoc f,sum_sub_distrib,← mul_sum] at hs
  linarith only [hs,hr]

end Weighted
end Transport.Proofs
end
