/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.WeightedBounds
public import Transport.Proofs.ProfileIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open Weight

namespace Weighted
open Finset MeasureTheory

lemma weight_cont (n : ℕ) : Continuous (cosine n) := by
  unfold cosine
  fun_prop

lemma recurrence (n : ℕ) (x : ℝ) :
    cosine (n+1) x = cosine n x -
      2/(4*((n:ℝ)+1)^2-1) * Master.tone (2*((n:ℤ)+1)) x := by
  unfold cosine Master.tone
  rw [sum_range_succ]
  push_cast
  ring

lemma unit_integral (n : ℕ) : (∫ x in (0:ℝ)..1, cosine n x) = 1 := by
  induction n with
  | zero => simp [cosine]
  | succ n ih =>
    have hc : Continuous (fun x => 2/(4*((n:ℝ)+1)^2-1) * Master.tone (2*((n:ℤ)+1)) x) :=
      continuous_const.mul (Master.tone_cont _)
    simp_rw [recurrence n]
    rw [intervalIntegral.integral_sub
      ((weight_cont n).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,Master.tone_integral,ite_eq_right (by omega)]
    simp [ih]

lemma weights_at_zero (n : ℕ) : cosine n 0 = 1/(2*(n:ℝ)+1) := by
  induction n with
  | zero => simp [cosine]
  | succ n ih =>
    rw [recurrence,ih]
    have hp : 0 < 4*((n:ℝ)+1)^2-1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [Master.tone,mul_zero,cos_zero,mul_one,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

lemma min_zero (n : ℕ) (x : ℝ) : cosine n 0 ≤ cosine n x := by
  induction n with
  | zero => simp [cosine]
  | succ n ih =>
    rw [recurrence,recurrence]
    refine sub_le_sub ih (mul_le_mul_of_nonneg_left ?_ ?_)
    · simp only [Master.tone,mul_zero,cos_zero]
      exact Real.cos_le_one _
    · exact div_nonneg (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

end Weighted
open Weighted MeasureTheory

theorem weight_minima (n : ℕ) :
    Weight.Admissible (Weight.cosine n) ∧
      IsLeast (Weight.cosine n '' Icc (0:ℝ) 1) (1/(2*(n:ℝ)+1)) := by
  have he := weight_cont n
  rw [← weights_at_zero]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨⟨he.continuousOn.integrableOn_Icc,⟨B,?_⟩,unit_integral n⟩,
    ⟨⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩,?_⟩⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    exact ⟨lt_of_lt_of_le (by rw [weights_at_zero]; positivity) (min_zero n x),
      (le_abs_self _).trans (hB x hx)⟩
  · rintro _ ⟨x,_,rfl⟩
    exact min_zero n x

end Transport.Proofs
end
