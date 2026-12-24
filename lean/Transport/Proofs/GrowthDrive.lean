/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GrowthBranches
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

lemma sqrt_top : Tendsto (fun g : ℝ => √g) atTop atTop := by
  simp_rw [Real.sqrt_eq_rpow]
  exact tendsto_rpow_atTop (by norm_num)

lemma drop_eq (c : Params) {g : ℝ} (hg : 0 < g) : (atDrop c g).G = g := by
  simp [atDrop,hg]

lemma drop_wall (c : Params) {g : ℝ} (hg : 0 < g) :
    wall (atDrop c g) = squareRootCoefficient c * √g := by
  rw [wall,drop_eq c hg,Real.sqrt_div hg.le,squareRootCoefficient]
  change wallConstant * c.R ^ ((1:ℝ)/8) * (√g/√c.D) = _
  ring

lemma root_pos {c : Params} (ha : 0 < c.α) : 0 < squareRootCoefficient c := by
  have hr : 0 < c.R := div_pos ha c.visc_pos
  have := c.diff_pos
  have := wall_pos
  unfold squareRootCoefficient
  positivity

lemma drop_limit {c : Params} (ha : 0 < c.α) :
    Tendsto (fun g => wall (atDrop c g)) atTop atTop := by
  apply (sqrt_top.const_mul_atTop (root_pos ha)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g hg using (drop_wall c hg).symm

lemma mismatch_pos {c : Params} (hne : c.μ ≠ c.D) : 0 < c.d := by
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (mul_pos hk c.visc_pos)

lemma power_pos {c : Params} (hne : c.μ ≠ c.D) (ha : 0 < c.α) :
    0 < twoThirdsCoefficient c := by
  have hr : 0 < c.R := div_pos ha c.visc_pos
  have := c.diff_pos
  have := mismatch_pos hne
  unfold twoThirdsCoefficient mismatchConstant
  positivity

lemma correction_eventual {c : Params} (hne : c.μ ≠ c.D) (ha : 0 < c.α) :
    ∀ᶠ g : ℝ in atTop, correction (atDrop c g) = twoThirdsCoefficient c*g^((2:ℝ)/3) := by
  have h := (sqrt_top.comp (drop_limit ha)).atTop_mul_const (mismatch_pos hne)
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually (eventually_ge_atTop 4)] with g hg hu
  rw [(correction_branches (atDrop c g) ha).2 hu,drop_eq c hg]
  rfl

lemma ratio_wall (c : Params) :
    Tendsto (fun R => wall (Neutral.atRatio c R)) atTop atTop := by
  have hr := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)
  have hp : 0 < √(c.G/c.D) := Real.sqrt_pos.mpr (div_pos c.drop_pos c.diff_pos)
  apply ((hr.const_mul_atTop wall_pos).atTop_mul_const hp).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have he : (Neutral.atRatio c R).R = R := by
    simp only [Params.R,Neutral.atRatio,max_eq_left hR.le,mul_div_cancel_right₀ _ c.visc_pos.ne']
  rw [wall,he]
  rfl

lemma wall_lower (c : Params) : wall c ≤ c.generalBound := by
  have hD := c.diff_pos
  have hG := c.drop_pos
  have hr : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  have := mismatch_nonneg c
  have := wall_pos
  unfold wall Params.generalBound
  apply le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  apply le_add_of_nonneg_right
  unfold layerConstant mismatchConstant
  exact le_min (by positivity) (by positivity)

end WallGrowth
open WallGrowth

theorem equal_growth (c : Params) (he : c.μ = c.D) (ha : 0 < c.α) :
    Growth.squareRootCoefficient c = wallConstant * (c.α/c.D) ^ ((1:ℝ)/8) / √c.D ∧
    0 < Growth.squareRootCoefficient c ∧
    (∀ᶠ g : ℝ in atTop, (Growth.atDrop c g).equalBound = Growth.squareRootCoefficient c*√g) ∧
    Tendsto (fun g => (Growth.atDrop c g).equalBound / √g)
      atTop (𝓝 (Growth.squareRootCoefficient c)) := by
  have hb : ∀ᶠ g : ℝ in atTop,
      (atDrop c g).equalBound = squareRootCoefficient c*√g := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (drop_limit ha).eventually (eventually_ge_atTop 1)] with g hg hw
    exact (max_eq_right hw).trans (drop_wall c hg)
  refine ⟨by rw [squareRootCoefficient,Params.R,he],root_pos ha,hb,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hb] with g hg h
  rw [h,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hg).ne']

theorem large_ratio_cap (c : Params) :
    Tendsto (fun R => (Neutral.atRatio c R).generalBound) atTop atTop ∧
    ∀ᶠ R : ℝ in atTop, (Neutral.atRatio c R).linearBound <
      (Neutral.atRatio c R).generalBound := by
  have h : Tendsto (fun R => (Neutral.atRatio c R).generalBound) atTop atTop :=
    tendsto_atTop_mono (fun R => wall_lower (Neutral.atRatio c R)) (ratio_wall c)
  exact ⟨h,h.eventually (eventually_gt_atTop c.linearBound)⟩

end Transport.Proofs
end
