/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ReducedDifference
public import Transport.Proofs.StrictB5
public import Transport.Defs.Reduced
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
open Real Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


open Reduced Finset

namespace Elimination

def params : Params where
  G := 2
  μ := 1/1000
  D := 1/1000
  α := 1/10
  Ly := 2*π
  drop_pos := by norm_num
  visc_pos := by norm_num
  diff_pos := by norm_num
  coupling_nonneg := by norm_num
  period_pos := by positivity

lemma at_two : B5.At params 2 := by norm_num [Fixture.At,params,B5]

lemma at_drive : B5.At params B5.G := by norm_num [Fixture.At,params,B5]

lemma augmented_compare (k : ℝ) (hk : 0 < k) (hu : k ≤ 36) (q : ℕ → ℂ) :
    let n := minimizing k 96 q - q
    let P := B5.profile 1
    P.augmented params k 64 16 (Tail.margin P params k 64) n q ≤ augmented k q := by
  intro n P
  have hb : P.Band 16 := by
    norm_num [P,B5,Profile.Band,Fixture.profile,scaleHarmonics]
  have hd := high_difference params at_two k hk hu n q
  have he := (reduced_minimum params at_two k 96 n q).2.1
  change P.block params k 96 n q = H k 96 q at he
  change H k 96 (high 64 q) +
    Tail.margin P params k 64 * modeMass 80 (high 64 n) (high 64 q) ≤
    P.block params k 96 (high 64 n) (high 64 q) + radial k * Reduced.mass 96 (high 64 q) at hd
  rw [Profile.augmented,Tail.block_delta P params k hb (by decide : 64+16 ≤ 96),
    he,← reduced_band k 96 le_rfl q]
  change H k 96 q - P.block params k 96 (high 64 n) (high 64 q) +
    Tail.margin P params k 64 * modeMass 80 (high 64 n) (high 64 q) ≤ _
  linarith only [hd]

lemma high_only {q : ℕ → ℂ} (hx : ∀ i < 64, q i = 0) (k : ℝ) :
    augmented k q = radial k * Reduced.mass 96 q := by
  have hz : high 64 q = q := by
    funext i
    by_cases hi : i < 64
    · simp [high,hi,hx i hi]
    · exact ite_eq_right hi
  rw [← reduced_band k 96 le_rfl q,hz,sub_self,zero_add]

end Elimination
open Elimination

/-- Strict finite reduced test in its augmented form, equivalent by
square completion to the lower Schur test at radial cutoff 64. -/
theorem reduced_finite (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 36) (q : ℕ → ℂ)
    (hq : ∃ i < 96, q i ≠ 0) : 0 < Reduced.augmented k q := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hu' : (k:ℝ) ≤ 36 := by exact_mod_cast hu
  by_cases hx : ∃ i < 64, q i ≠ 0
  · obtain ⟨i,hi,hn⟩ := hx
    exact lt_of_lt_of_le
      (RationalTest.strict_B5 params at_drive k hk hu _ q ⟨i,hi,Or.inr hn⟩)
      (augmented_compare k hk' hu' q)
  push Not at hx
  rw [high_only hx]
  apply mul_pos (lt_trans (by norm_num) (radial_data k hk' hu').1)
  obtain ⟨i,hi,hn⟩ := hq
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_range.mpr hi,sq_pos_of_pos (norm_pos_iff.mpr hn)⟩

end Transport.Proofs
end
