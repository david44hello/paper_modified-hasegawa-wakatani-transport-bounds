/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExampleGeneral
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

lemma power_nonneg (c : Params) : 0 ≤ powerTerm c := by
  have := b_nonneg c
  have := c.drop_pos
  have := c.diff_pos
  unfold powerTerm
  positivity

lemma wall_positive {c : Params} (ha : 0 < c.α) : 0 < wall c := scale_pos ha

lemma linear_eq {c : Params} (ha : 0 < c.α) :
    linearTerm c = wall c * √(wall c) * c.d := by
  have hp := wall_positive ha
  have := mismatch_nonneg c
  have := c.drop_pos
  have := c.diff_pos
  have hl : 0 ≤ linearTerm c := by unfold linearTerm; positivity
  apply (sq_eq_sq₀ hl (by positivity)).mp
  rw [linear_square c ha,mul_pow,mul_pow,Real.sq_sqrt hp.le]
  change wall c^3 * c.d^2 = _
  ring

lemma power_eq {c : Params} (ha : 0 < c.α) :
    powerTerm c = twoThirdsCoefficient c * c.G^((2:ℝ)/3) := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hr : 0 < c.R := div_pos ha c.visc_pos
  have hm := mismatch_nonneg c
  unfold twoThirdsCoefficient mismatchConstant
  apply (pow_left_inj₀ (power_nonneg c) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [power_cube,scale_four,mul_pow _ (c.G ^ ((2:ℝ)/3)),div_pow _ (c.D ^ ((2:ℝ)/3)),
    mul_pow _ (c.d ^ ((2:ℝ)/3)),mul_pow _ (c.R ^ ((1:ℝ)/6)),
    ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 32/(1215*π)),
    ← Real.rpow_mul_natCast hr.le,← Real.rpow_mul_natCast hm,
    ← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hg.le]
  norm_num only [Nat.cast_ofNat,show (1:ℝ)/3*3=1 by norm_num,
    show (2:ℝ)/3*3=2 by norm_num,show (1:ℝ)/6*3=1/2 by norm_num,
    Real.rpow_one,Real.rpow_ofNat,← Real.sqrt_eq_rpow]
  field_simp
  ring

lemma linear_cube {c : Params} (ha : 0 < c.α) :
    linearTerm c ^ 3 = (√(wall c)*c.d)*(wall c^4*c.d^2) := by
  rw [pow_succ,linear_square c ha,linear_eq ha]
  change wall c^3 * c.d^2 * _ = _
  ring

end WallGrowth
open WallGrowth

theorem correction_branches (c : Params) (ha : 0 < c.α) :
    let U := Growth.wall c
    (√U*c.d ≤ 4 → Growth.correction c = U*√U*c.d) ∧
    (4 ≤ √U*c.d → Growth.correction c = Growth.twoThirdsCoefficient c*c.G^((2:ℝ)/3)) := by
  have hm : Growth.correction c = min (powerTerm c) (linearTerm c) := by
    rw [Growth.correction,general_split c ha]
    change 1 + wall c + _ - (1+wall c) = _
    ring
  have hn : 0 ≤ linearTerm c := by rw [linear_eq ha]; have := wall_positive ha; have := mismatch_nonneg c; positivity
  have he : powerTerm c ^ 3 = 4 * (wall c^4*c.d^2) := by
    rw [power_cube,mul_assoc]
    rfl
  have hc := pow_le_pow_iff_left₀ hn (power_nonneg c) (by decide : (3:ℕ) ≠ 0)
  have hd := pow_le_pow_iff_left₀ (power_nonneg c) hn (by decide : (3:ℕ) ≠ 0)
  rw [he,linear_cube ha] at hc hd
  intro U
  rw [hm]
  constructor
  · intro h
    exact (min_eq_right (hc.mp (mul_le_mul_of_nonneg_right h (by positivity)))).trans (linear_eq ha)
  · intro h
    exact (min_eq_left (hd.mp (mul_le_mul_of_nonneg_right h (by positivity)))).trans (power_eq ha)

end Transport.Proofs
end
