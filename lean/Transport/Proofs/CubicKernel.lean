/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.CotKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs.StrainKernel

def second (i : ℕ) (y : ℝ) := (freq i)^2 / ((freq i)^2+y^2)^2
def third (i : ℕ) (y : ℝ) := (freq i)^2 / ((freq i)^2+y^2)^3

lemma freq_ge (i : ℕ) : 1 ≤ freq i := by
  exact one_le_mul_of_one_le_of_one_le (by simp : (1:ℝ) ≤ ↑(i+1))
    (by linarith [Real.pi_gt_three])

lemma freq_pos (i : ℕ) : 0 < freq i := lt_of_lt_of_le zero_lt_one (freq_ge i)

lemma freq_sum : Summable (fun i => 1 / (freq i)^2) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide))
  refine (hs.div_const (π^2)).congr fun i => ?_
  unfold freq
  rw [mul_pow, div_mul_eq_div_div]

lemma first_summable (y : ℝ) : Summable (fun i => first i y) := by
  refine (freq_sum.mul_left |y|).of_norm_bounded fun i => ?_
  have h := freq_pos i
  rw [first, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < (freq i)^2 + y^2 by positivity),
    mul_one_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (le_add_of_nonneg_right (sq_nonneg y))

lemma second_le (i : ℕ) (y : ℝ) : second i y ≤ 1/(freq i)^2 := by
  have h := freq_pos i
  unfold second
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← sq]
  exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg y)) _

lemma second_summable (y : ℝ) : Summable (fun i => second i y) :=
  Summable.of_nonneg_of_le (fun _ => by unfold second; positivity)
    (fun i => second_le i y) freq_sum

lemma third_le (i : ℕ) (y : ℝ) : third i y ≤ second i y := by
  have hi : 1 ≤ (freq i)^2+y^2 := (one_le_pow₀ (freq_ge i)).trans
    (le_add_of_nonneg_right (sq_nonneg _))
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_right₀ hi (by decide : 2 ≤ (3:ℕ)))

lemma third_summable (y : ℝ) : Summable (fun i => third i y) :=
  Summable.of_nonneg_of_le (fun _ => by unfold third; positivity)
    (fun i => third_le i y) (second_summable y)

lemma coth_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt coth (1 - (coth y)^2) y := by
  have h : 1 - exp (-(2*y)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have hd := ((hasDerivAt_id' y).const_mul 2).neg.exp
  convert! (hd.add_const 1).div (hd.const_sub 1) h using 1
  unfold coth
  simp only [Pi.neg_apply]
  field_simp
  ring

private lemma first_deriv (i : ℕ) (y : ℝ) :
    HasDerivAt (first i) (2 * second i y - 1 / ((freq i)^2+y^2)) y := by
  have h := freq_pos i
  convert! (hasDerivAt_id' y).div (((hasDerivAt_id' y).pow 2).const_add ((freq i)^2))
    (by dsimp; positivity) using 1
  unfold second
  norm_num
  field_simp
  ring

private lemma second_deriv (i : ℕ) (y : ℝ) :
    HasDerivAt (second i) (-4 * y * third i y) y := by
  have h := freq_pos i
  convert! (hasDerivAt_const y ((freq i)^2)).div
    ((((hasDerivAt_id' y).pow 2).const_add ((freq i)^2)).pow 2)
    (by dsimp; positivity) using 1
  unfold third
  norm_num
  field_simp
  ring

private lemma bound_first (i : ℕ) (y : ℝ) :
    ‖2 * second i y - 1 / ((freq i)^2+y^2)‖ ≤ 3 * (1 / (freq i)^2) := by
  have h := freq_pos i
  have ha : 0 ≤ second i y := by unfold second; positivity
  have hb : 1/((freq i)^2+y^2) ≤ 1/(freq i)^2 :=
    one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith [second_le i y]

private lemma bound_second (i : ℕ) (y : ℝ) :
    ‖-4 * y * third i y‖ ≤ 4 * (1 / (freq i)^2) := by
  have ha := freq_ge i
  have hp := freq_pos i
  have hb : |y| ≤ (freq i)^2+y^2 := by
    nlinarith [sq_abs y, sq_nonneg (|y|-1)]
  have hn : 0 ≤ third i y := by unfold third; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
    abs_of_nonneg hn, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ((freq i)^2+y^2)*third i y := mul_le_mul_of_nonneg_right hb hn
    _ = second i y := by unfold second third; field_simp
    _ ≤ _ := second_le i y

private lemma second_sum {y : ℝ} (hy : 0 < y) :
    (∑' i, second i y) = (coth y/y + (1-coth y^2))/4 := by
  have hs := hasDerivAt_tsum (freq_sum.mul_left 3) first_deriv bound_first (first_summable y) y
  have hd := ((coth_deriv hy).sub
    ((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id' y) hy.ne')).div_const 2
  have eq := hs.unique (hd.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact first_sum hz))
  have hi (i : ℕ) : 1 / ((freq i)^2+y^2) = first i y / y := by
    have hp := freq_pos i
    unfold first
    field_simp
  simp_rw [hi] at eq
  rw [((second_summable y).mul_left 2).tsum_sub ((first_summable y).div_const y),
    tsum_mul_left, tsum_div_const, first_sum hy] at eq
  norm_num at eq
  field_simp at eq ⊢
  apply mul_left_cancel₀ hy.ne'
  linarith

def correction (y : ℝ) :=
  coth y + y*(coth y^2-1) - 2*y^2*(coth y^2-1)*coth y

/-- The exact rational kernel obtained by two differentiations. -/
lemma third_sum {y : ℝ} (hy : 0 < y) :
    (∑' i, third i y) = correction y / (16*y^3) := by
  have hs := hasDerivAt_tsum (freq_sum.mul_left 4) second_deriv bound_second (second_summable y) y
  have hc := coth_deriv hy
  have hd := ((hc.div (hasDerivAt_id' y) hy.ne').add
    ((hc.pow 2).const_sub 1)).div_const 4
  have eq := hs.unique (hd.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact second_sum hz))
  rw [tsum_mul_left] at eq
  norm_num at eq
  unfold correction
  field_simp at eq ⊢
  linarith

end Transport.Proofs.StrainKernel
