/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Modes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

public section
noncomputable section
open Real Finset
namespace Transport.Proofs

private def edge (x t : ℝ) := (t / √(x^2 + t^2))^3

private lemma edge_range (x t : ℝ) (ht : 0 ≤ t) :
    0 ≤ edge x t ∧ edge x t ≤ 1 := by
  have h : t ≤ √(x^2 + t^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  unfold edge
  exact ⟨by positivity, pow_le_one₀ (by positivity) (div_le_one_of_le₀ h (by positivity))⟩

/-- The two denominator estimates in the centered difference. -/
private lemma edge_denom {C : ℝ} (hC : 1 ≤ C) :
    (C+1/4)^2 * √(C-1/4) ≤ (11/8)*C^2*√C := by
  have hp : 0 < C := by linarith
  have hsq := Real.sq_sqrt hp.le
  have hsm := Real.sq_sqrt (show 0 ≤ C-1/4 by linarith)
  have h : C * √(C-1/4) ≤ (C-1/8) * √C := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (by positivity))
    rw [mul_pow, mul_pow, hsm, hsq]
    nlinarith
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (C+1/4)^2 * (C * √(C-1/4)) := by ring
    _ ≤ (C+1/4)^2 * ((C-1/8) * √C) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ((C+1/4)^2 * (C-1/8)) * √C := by ring
    _ ≤ (11/8*C^3) * √C := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]
    _ = _ := by ring

private lemma edge_quad {a b A B n C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hn : 1 ≤ n) (hC : 1 ≤ C)
    (hsum : a+b = 2*n) (hprod : a*b = n^2-1/4)
    (hsq : A^2+B^2 = 2*(C+1/4)) :
    (11/4)*n^2 / (C+1/4) ≤ (a/A)^2 + a/A*(b/B) + (b/B)^2 := by
  have hc : 0 < C+1/4 := by linarith
  have hp : A*B ≤ C+1/4 := by nlinarith [sq_nonneg (A-B)]
  have hs : 2*n^2 / (C+1/4) ≤ (a/A)^2+(b/B)^2 := by
    have h : (a/A*A+b/B*B)^2 ≤ ((a/A)^2+(b/B)^2)*(A^2+B^2) := by
      nlinarith [sq_nonneg (a/A*B-b/B*A)]
    rw [div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne', hsum, hsq] at h
    apply (div_le_iff₀ hc).mpr
    linarith
  have ht : (3/4)*n^2/(C+1/4) ≤ a/A*(b/B) := by
    rw [div_mul_div_comm]
    exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hp
  linarith [show (11/4)*n^2 / (C+1/4) =
    2*n^2 / (C+1/4) + (3/4)*n^2/(C+1/4) by ring]

private lemma edge_diff {x a b A B n C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hn : 1 ≤ n) (hC : 1 ≤ C)
    (hsq : A^2+B^2 = 2*(C+1/4))
    (hw : a*B^2+b*A^2 = 2*n*(C-1/4)) (hsum : a+b = 2*n)
    (hid : a^2*B^2-b^2*A^2 = 2*n*x^2) :
    x^2 / ((C+1/4)*√(C-1/4)) ≤ a/A-b/B := by
  have hn' : 0 < 2*n := by linarith
  have hm : 0 < C-1/4 := by linarith
  have hd : 0 < (C+1/4)*√(C-1/4) := mul_pos (by linarith) (by positivity)
  have hp : A*B ≤ C+1/4 := by nlinarith [sq_nonneg (A-B)]
  have hs : a*B+b*A ≤ (2*n)*√(C-1/4) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm.le]
    calc
      _ ≤ (a+b)*(a*B^2+b*A^2) := by
        nlinarith only [mul_nonneg (mul_pos ha hb).le (sq_nonneg (A-B))]
      _ = _ := by rw [hsum, hw]; ring
  have hrat : a/A-b/B = (2*n*x^2)/(A*B*(a*B+b*A)) := by
    rw [← hid]
    field_simp
    ring
  rw [hrat, ← mul_div_mul_left (x^2) _ hn'.ne']
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    _ ≤ (C+1/4)*((2*n)*√(C-1/4)) := mul_le_mul hp hs (by positivity) (by linarith)
    _ = _ := by ring

private lemma edge_step (x n : ℝ) (hn : 1 ≤ n) :
    2 * n^2 * x^2 / ((x^2+n^2)^2 * √(x^2+n^2)) ≤
      edge x (n+1/2) - edge x (n-1/2) := by
  let a := n+1/2
  let b := n-1/2
  let C := x^2+n^2
  let A := √(x^2+a^2)
  let B := √(x^2+b^2)
  have ha : 0 < a := by unfold a; linarith
  have hb : 0 < b := by unfold b; linarith
  have hC : 1 ≤ C := by unfold C; nlinarith [sq_nonneg x]
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hA2 : A^2 = x^2+a^2 := Real.sq_sqrt (by positivity)
  have hB2 : B^2 = x^2+b^2 := Real.sq_sqrt (by positivity)
  have hsum : a+b = 2*n := by unfold a b; ring
  have hsq : A^2+B^2 = 2*(C+1/4) := by rw [hA2, hB2]; unfold a b C; ring
  have hd := edge_diff (x := x) ha hb hA hB hn hC hsq
    (by rw [hA2,hB2]; unfold a b C; ring) hsum (by rw [hA2,hB2]; unfold a b; ring)
  have hq := edge_quad ha hb hA hB hn hC hsum (by unfold a b; ring) hsq
  have hc : 0 < C := by linarith
  have hcm : 0 < C-1/4 := by linarith
  have hcp : 0 < C+1/4 := by linarith
  change 2 * n^2 * x^2 / (C^2 * √C) ≤ (a/A)^3 - (b/B)^3
  calc
    _ = ((11/4)*n^2*x^2) / ((11/8)*C^2*√C) := by field_simp; ring
    _ ≤ ((11/4)*n^2*x^2) / ((C+1/4)^2*√(C-1/4)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (edge_denom hC)
    _ = ((11/4)*n^2/(C+1/4)) * (x^2/((C+1/4)*√(C-1/4))) := by
      rw [div_mul_div_comm]; ring
    _ ≤ ((a/A)^2+a/A*(b/B)+(b/B)^2) * (a/A-b/B) :=
      mul_le_mul hq hd (by positivity) (by positivity)
    _ = _ := by ring

private lemma strain_step (k : ℝ) (i : ℕ) :
    2*π * strainTerm k i ≤
      edge (k/π) (↑(i+1)+1/2) - edge (k/π) ((i:ℝ)+1/2) := by
  let n : ℝ := ↑(i+1)
  have hn : 1 ≤ n := by simp [n]
  have hp := Real.pi_pos
  have hr : (i:ℝ)+1/2 = n-1/2 := by simp [n]; ring
  rw [hr]
  apply le_trans _ (edge_step (k/π) n hn)
  have hs : (k/π)^2+n^2 = spectrum (i+1) k / π^2 := by
    unfold spectrum n
    field_simp
    ring
  rw [hs, Real.sqrt_div (by unfold spectrum; positivity), Real.sqrt_sq hp.le]
  unfold strainTerm n
  field_simp
  exact le_of_eq (by ring)

/-- A centered difference of the cube of the normalized radial coordinate
dominates twice the scaled summand. The endpoint values are in the unit interval. -/
theorem strain_elementary (k : ℝ) (_hk : 0 < k) :
    Summable (strainTerm k) ∧ strainSum k ≤ 1/(2*π) := by
  have hn : ∀ i, 0 ≤ strainTerm k i := by intro i; unfold strainTerm spectrum; positivity
  have hb (N : ℕ) : ∑ i ∈ range N, strainTerm k i ≤ 1/(2*π) := by
    rw [le_div_iff₀ (by positivity), mul_comm, Finset.mul_sum]
    let f (i : ℕ) := edge (k/π) ((i:ℝ)+1/2)
    calc
      _ ≤ ∑ i ∈ range N, (f (i+1)-f i) := sum_le_sum fun i _ => strain_step k i
      _ = f N - f 0 := sum_range_sub f N
      _ ≤ 1 := sub_le_self _ (edge_range _ _ (by positivity)).1 |>.trans
        (edge_range _ _ (by positivity)).2
  exact ⟨summable_of_sum_range_le hn hb, Real.tsum_le_of_sum_range_le hn hb⟩

end Transport.Proofs
