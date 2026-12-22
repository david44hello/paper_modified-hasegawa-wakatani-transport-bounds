/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeLimit
public import Transport.Proofs.NeutralObstruction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

lemma pi_lower : 98696044010/10000000000 < π^2 := by nlinarith only [pi_gt_d20]
lemma pi_upper : π^2 < 98696044011/10000000000 := by nlinarith only [pi_lt_d20,pi_pos]

lemma linear_decimal :
    (5+π^2)*√(5+π^2)/2 ∈ Ioo (2866943446/100000000:ℝ) (2866943447/100000000) := by
  have hs : ((5+π^2)*√(5+π^2)/2)^2 = (5+π^2)^3/4 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [hs]
    linarith only [pow_le_pow_left₀ (by norm_num) (add_le_add_right pi_lower.le 5) 3]
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [hs]
    linarith only [pow_le_pow_left₀ (by positivity) (add_le_add_right pi_upper.le 5) 3]

lemma crossing_interval : crossing ∈ Ioo (25631/10000:ℝ) (25636/10000) := by
  have hlo : 127599/100000 ≤ (π^2+4)/(π^2+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pi_upper]
  have hhi : (π^2+4)/(π^2+1) ≤ 127601/100000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pi_lower]
  unfold crossing scalarRatio
  constructor
  · linarith only [pow_le_pow_left₀ (by positivity) hhi 3]
  · linarith only [pow_le_pow_left₀ (by norm_num) hlo 3]

lemma scalar_decimal : scalarLimit ∈ Ioo (95945/100000:ℝ) (95955/100000) := by
  obtain ⟨hl,hu⟩ := crossing_interval
  have h : 0 ≤ 4*crossing-crossing^2 := by nlinarith
  have he : scalarLimit^2 = 1-(crossing-2)^2/4 := by
    rw [scalarLimit, div_pow, Real.sq_sqrt h]
    ring
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 scalar_constants.2.2.2.1.le
    rw [he]
    nlinarith
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [he]
    nlinarith

end Comparison
open Comparison Stability

theorem dome_decimals :
    (5+π^2)*√(5+π^2)/2 ∈ Ioo (2866943446/100000000:ℝ) (2866943447/100000000) ∧
    2*(1+π^2)^3 ∈ Ioo (2568445/1000:ℝ) (2568455/1000) ∧
    Neutral.matching (π^2+Neutral.stationary) ∈ Ioo (4673295/10000000:ℝ) (4673305/10000000) ∧
    Neutral.scalarLimit ∈ Ioo (95945/100000:ℝ) (95955/100000) := by
  refine ⟨linear_decimal, ⟨?_,?_⟩, ?_, scalar_decimal⟩
  · linarith only [pow_le_pow_left₀ (by norm_num) (add_le_add_right pi_lower.le 1) 3]
  · linarith only [pow_le_pow_left₀ (by positivity) (add_le_add_right pi_upper.le 1) 3]
  · rw [dome_stationary.2.2.1]
    rw [mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith only [pi_lower, pi_upper]

end Transport.Proofs
end
