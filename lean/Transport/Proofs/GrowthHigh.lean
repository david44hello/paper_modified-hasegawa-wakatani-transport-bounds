/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GrowthDrive
public import Transport.Defs.Growth
public import Transport.Defs.Neutral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup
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
open MeasureTheory

open Numerical Growth


namespace WallGrowth

lemma high_ratio (c : Params) (hne : c.μ ≠ c.D) (ha : 0 < c.α) :
    Tendsto (fun g => (atDrop c g).generalBound / g^((2:ℝ)/3))
      atTop (𝓝 (twoThirdsCoefficient c)) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).add
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).const_mul
      (squareRootCoefficient c))).add_const (twoThirdsCoefficient c)
  rw [mul_zero,add_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),correction_eventual hne ha] with g hg hc
  have he : (atDrop c g).generalBound =
      1 + squareRootCoefficient c*√g + twoThirdsCoefficient c*g^((2:ℝ)/3) := by
    rw [← drop_wall c hg,← hc,Growth.correction]
    ring
  rw [he,Real.rpow_neg hg.le,show -((1:ℝ)/6)=1/2-2/3 by norm_num,
    Real.rpow_sub hg,Real.sqrt_eq_rpow,add_div,add_div,
    mul_div_cancel_right₀ _ (by positivity)]
  ring

lemma cap_larger (c : Params) (hne : c.μ ≠ c.D) (ha : 0 < c.α) :
    ∀ᶠ g : ℝ in atTop, (atDrop c g).generalBound < (atDrop c g).linearBound := by
  let z := 2*π^2*√(c.D*c.μ)
  have hz : 0 < z := by
    have := c.diff_pos
    have := c.visc_pos
    unfold z
    positivity
  let b := twoThirdsCoefficient c + 1
  have hb : twoThirdsCoefficient c < b := lt_add_one _
  have hu := (high_ratio c hne ha).eventually (gt_mem_nhds hb)
  have hl := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).atTop_div_const hz).eventually
    (eventually_gt_atTop b)
  filter_upwards [eventually_gt_atTop (0:ℝ),hu,hl] with g hg h1 h2
  have h : (atDrop c g).generalBound / g^((2:ℝ)/3) < g^((1:ℝ)/3)/z := lt_trans h1 h2
  apply lt_of_lt_of_le _ (le_max_right _ _)
  rw [drop_eq c hg]
  apply ((div_lt_iff₀ (by positivity)).mp h).trans_eq
  rw [div_mul_eq_mul_div,← Real.rpow_add hg,show (1:ℝ)/3+2/3 = 1 by norm_num,Real.rpow_one]
  rfl

end WallGrowth
open WallGrowth

theorem unequal_growth (c : Params) (hne : c.μ ≠ c.D) (ha : 0 < c.α) :
    0 < Growth.twoThirdsCoefficient c ∧
    (∀ᶠ g : ℝ in atTop, Growth.correction (Growth.atDrop c g) =
      Growth.twoThirdsCoefficient c*g^((2:ℝ)/3)) ∧
    Tendsto (fun g => (Growth.atDrop c g).generalBound / g^((2:ℝ)/3))
      atTop (𝓝 (Growth.twoThirdsCoefficient c)) ∧
    (∀ᶠ g : ℝ in atTop, (Growth.atDrop c g).generalBound < (Growth.atDrop c g).linearBound) := by
  exact ⟨power_pos hne ha,correction_eventual hne ha,high_ratio c hne ha,cap_larger c hne ha⟩

end Transport.Proofs
end
