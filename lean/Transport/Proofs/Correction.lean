/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.CubicKernel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs.StrainKernel

private lemma coth_lower {y : ℝ} (hy : 0 < y) : 1 < y*coth y := by
  have hs := (first_summable y).tsum_pos
    (fun i => by unfold first; positivity) 0 (by unfold first; positivity)
  rw [first_sum hy] at hs
  exact (div_lt_iff₀' hy).mp (by linarith : 1/y < coth y)

private lemma coth_diff {y : ℝ} (hy : 0 < y) :
    coth y ^ 2 - 1 = 4*exp (-(2*y))/(1-exp (-(2*y)))^2 := by
  have h : 0 < 1-exp (-(2*y)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold coth
  field_simp
  ring

theorem correction_lt {y : ℝ} (hy : 0 < y) : correction y < 1 := by
  have h : 0 < 1-exp (-(2*y)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hd : 0 < coth y^2-1 := by rw [coth_diff hy]; positivity
  have h1 : coth y-1 ≤ y*(coth y^2-1) := by
    calc
      _ = (1-exp (-(2*y)))/2*(coth y^2-1) := by
        rw [coth_diff hy]; unfold coth; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(2*y))]) hd.le
  have h2 := mul_lt_mul_of_pos_left (coth_lower hy) (mul_pos hy hd)
  unfold correction
  nlinarith only [h1,h2]

theorem correction_limit : Tendsto correction atTop (𝓝 1) := by
  have h2 : Tendsto (fun y : ℝ => 2*y) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have he : Tendsto (fun y : ℝ => exp (-(2*y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  have hc : Tendsto coth atTop (𝓝 1) := by
    unfold coth
    simpa only [zero_add, sub_zero, div_one] using!
      ((he.add_const 1).div (he.const_sub 1) (by norm_num))
  have hd (n : ℕ) : Tendsto (fun y => y^n*(coth y^2-1)) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h2
    have hl := ((ht.const_mul (4/(2:ℝ)^n)).div ((he.const_sub 1).pow 2) (by norm_num))
    rw [mul_zero, zero_div] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [coth_diff hy]
    simp only [Pi.div_apply, Function.comp_apply, mul_pow]
    field_simp
  have h1 := hd 1
  simp only [pow_one] at h1
  have ht := (hc.add h1).sub (((hd 2).const_mul 2).mul hc)
  unfold correction
  simpa only [add_zero, mul_zero, zero_mul, sub_zero, mul_assoc] using! ht

end Transport.Proofs.StrainKernel
