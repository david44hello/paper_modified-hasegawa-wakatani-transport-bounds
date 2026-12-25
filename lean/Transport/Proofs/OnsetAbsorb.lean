/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetNeighbors
public import Transport.Proofs.OnsetSplit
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
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

/-- A two-step edge uses the outgoing allowance at the lower endpoint
and the incoming allowance at the upper endpoint. -/
lemma two_step_sum (D E X Y : ℕ → ℝ) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (hd : ∀ i, X i + Y i ≤ D i) (he : ∀ i, -E i ≤ X i + Y (i+2)) (N : ℕ) :
    0 ≤ (∑ i ∈ Finset.range N, D i) + ∑ i ∈ Finset.range (N-2), E i := by
  have ha := Finset.sum_le_sum (s := Finset.range N) (fun i _ => hd i)
  have hb := Finset.sum_le_sum (s := Finset.range (N-2)) (fun i _ => he i)
  rw [Finset.sum_add_distrib] at ha
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib] at hb
  have hc : ∑ i ∈ Finset.range (N-2), X i ≤ ∑ i ∈ Finset.range N, X i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) (fun i _ _ => hx i)
  have hu : ∑ i ∈ Finset.range (N-2), Y (i+2) ≤ ∑ i ∈ Finset.range N, Y i := by
    by_cases hn : 2 ≤ N
    · conv_rhs => rw [← Nat.add_sub_of_le hn,Finset.sum_range_add]
      have ht := Finset.sum_nonneg (s := Finset.range 2) (fun i _ => hy i)
      simpa only [Nat.add_comm 2] using
        (le_add_of_nonneg_left ht : (∑ i ∈ Finset.range (N-2), Y (2+i)) ≤ _)
    · rw [Nat.sub_eq_zero_of_le (by omega : N ≤ 2),Finset.range_zero,Finset.sum_empty]
      exact Finset.sum_nonneg (fun i _ => hy i)
  linarith only [ha,hb,hc,hu]

lemma share_nonneg (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1)
    (k : ℝ) (n φ : ℕ → ℂ) (i : ℕ) : 0 ≤ halfShare c r δ k n φ i := by
  have hs := spectral_pos (by omega : 1 ≤ i+1) k
  have ha := a_pos c hr hs
  have hb := b_pos c hr hs
  have hk := (kappa_range c hr hd).1
  unfold halfShare energyAt
  positivity

variable (H : Setup c r δ K₀ h η)

include H in
lemma Setup.finite (hm : 1 ≤ m) (n φ : ℕ → ℂ) (N : ℕ) :
    0 ≤ (profile c r h η).block c (wave c m) N n (Onset.pv (wave c m) n φ) := by
  let k := wave c m
  let Z := halfShare c r δ k n φ
  let W := firstCost c r δ η k*(‖n 0‖^2+‖φ 0‖^2)
  let X (i : ℕ) := if i = 0 ∧ k ≤ K₀ then W else Z i
  let Y (i : ℕ) := if i = 0 ∧ k ≤ K₀ then 0 else Z i
  have hk : 0 < k := wave_pos c hm
  have hz : ∀ i, 0 ≤ Z i := share_nonneg c H.hr H.gap.1 k n φ
  have hw : 0 ≤ W := by
    have hc := third_pos c H.hr
    have hκ := H.fraction.1
    unfold W firstCost
    positivity
  apply nonneg_of_mul_nonneg_right _ H.step.1
  rw [onset_split c r h η _ H.step.1]
  refine two_step_sum _ _ X Y (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) N
  · unfold X
    split <;> first | exact hw | exact hz i
  · unfold Y
    split <;> first | exact le_rfl | exact hz i
  · unfold X Y
    split
    · next hi =>
      obtain ⟨rfl,hk'⟩ := hi
      rw [add_zero]
      exact H.critical_floor hm hk' n φ
    · next hi =>
      have hn : i ≠ 0 ∨ K₀ < wave c m := or_iff_not_imp_left.mpr (fun h0 =>
        lt_of_not_ge fun hk' => hi ⟨not_not.mp h0,hk'⟩)
      unfold Z halfShare k
      linarith only [H.noncritical_floor hm i hn n φ]
  · unfold X Y
    rw [ite_eq_right (by simp : ¬(i+2 = 0 ∧ k ≤ K₀))]
    split
    · next hi =>
      obtain ⟨rfl,_⟩ := hi
      exact H.special_edge hk n φ
    · exact H.ordinary_edge hk n φ i

end Near
end Transport.Proofs
