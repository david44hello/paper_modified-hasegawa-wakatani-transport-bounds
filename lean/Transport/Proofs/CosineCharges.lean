/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.WeightCertificates
public import Transport.Proofs.CosineWeights
public import Transport.Proofs.WeightEnvelope
public import Transport.Proofs.WeightTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
open Weight Weighted Finset

namespace Weighted

lemma charged_edge (a b : ℂ) :
    2/3*realPair a b ≤ 5/36*‖a‖^2 + 4/5*‖b‖^2 := by
  simp only [realPair,Complex.sq_norm,Complex.normSq_apply]
  linarith only [sq_nonneg (5*a.re-12*b.re),sq_nonneg (5*a.im-12*b.im)]

lemma odd_entry (j : ℕ) (hj : 5 ≤ j) :
    107/113 ≤ 1-20/17*envelope j := by
  have hj' : (5:ℝ) ≤ j := by exact_mod_cast hj
  have h : 51/(5*(1+9*(j:ℝ)^2)) ≤ 51/(5*(1+9*(5:ℝ)^2)) := by gcongr
  rw [envelope,ite_eq_right (by omega)]
  linarith only [h]

end Weighted

theorem one_cosine_start (a b d : ℂ) :
    1-20/17*Weight.envelope 3-5/36 = 1055/1476 ∧
    (17/24:ℝ) < 1055/1476 ∧ (4/3:ℝ)-20/17 = 8/51 ∧
    2/3*realPair b d ≤ 5/36*‖b‖^2 + 4/5*‖d‖^2 ∧
    ((a ≠ 0 ∨ b ≠ 0) → 2/3*realPair a b < 8/51*‖a‖^2 + 1055/1476*‖b‖^2) := by
  refine ⟨by norm_num [envelope],by norm_num,by norm_num,charged_edge b d,?_⟩
  intro h
  have hp : 2/3*realPair a b ≤ 8/51*‖a‖^2 + 17/24*‖b‖^2 := by
    simp only [realPair,Complex.sq_norm,Complex.normSq_apply]
    linarith only [sq_nonneg (8*a.re-17*b.re),sq_nonneg (8*a.im-17*b.im)]
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_not.mpr hb)
    have hn := norm_pos_iff.mpr ha
    subst b
    simp [realPair]
    positivity
  linarith only [hp,sq_pos_of_pos (norm_pos_iff.mpr hb)]

theorem one_cosine_tail (N : ℕ) (v : ℕ → ℂ) :
    (169/180:ℝ) < 107/113 ∧
    (∀ j : ℕ, 5 ≤ j → 107/113 ≤ 1-20/17*Weight.envelope j) ∧
    4/5*‖v 0‖^2 ≤
      (∑ i ∈ Finset.range (N+1), (1-20/17*Weight.envelope (2*i+5))*‖v i‖^2) -
      ∑ i ∈ Finset.range N, 2/3*realPair (v i) (v (i+1)) := by
  refine ⟨by norm_num,odd_entry,?_⟩
  have hh (i : ℕ) : 169/180 * ‖v i‖^2 ≤
      (1-20/17*envelope (2*i+5))*‖v i‖^2 :=
    mul_le_mul_of_nonneg_right ((by norm_num : (169:ℝ)/180 ≤ 107/113).trans
      (odd_entry _ (by omega))) (sq_nonneg _)
  have hs : (∑ i ∈ range N, 2/3*realPair (v i) (v (i+1))) ≤
      ∑ i ∈ range N, (5/36*‖v i‖^2 + 4/5*‖v (i+1)‖^2) :=
    sum_le_sum fun i _ => charged_edge _ _
  have ht : (∑ i ∈ range (N+1), 169/180*‖v i‖^2) ≤
      ∑ i ∈ range (N+1), (1-20/17*envelope (2*i+5))*‖v i‖^2 :=
    sum_le_sum fun i _ => hh i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hs
  simp only [← mul_sum]
  rw [← mul_sum] at ht
  have h1 := sum_range_succ (fun i => ‖v i‖^2) N
  have h2 := sum_range_succ' (fun i => ‖v i‖^2) N
  linarith only [hs,ht,h1,h2,sq_nonneg ‖v N‖]

theorem one_cosine_even (N : ℕ) (v : ℕ → ℂ) (he : ∀ i < N, i%2 = 0 → v i = 0) :
    (12/37:ℝ) < 1/3 ∧
    (1/3-12/37)*(∑ i ∈ Finset.range N, ‖v i‖^2) ≤
      (∫ x in (0:ℝ)..1, Weight.cosine 1 x * ‖Weight.polynomial N v x‖^2) -
        ∑ i ∈ Finset.range N, 20/17*Weight.envelope (i+1)*‖v i‖^2 := by
  refine ⟨by norm_num,?_⟩
  have hh : (∑ i ∈ range N, 20/17*envelope (i+1)*‖v i‖^2) ≤
      12/37*(∑ i ∈ range N, ‖v i‖^2) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    by_cases hz : i%2 = 0
    · rw [he i (mem_range.mp hi) hz,norm_zero]; norm_num
    have hj : (2:ℝ) ≤ ↑(i+1) := by exact_mod_cast (show 2 ≤ i+1 by omega)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [envelope,ite_eq_right (by omega)]
    have h : 51/(5*(1+9*(↑(i+1):ℝ)^2)) ≤ 51/(5*(1+9*(2:ℝ)^2)) := by gcongr
    linarith only [h]
  have hm : 1/3*(∑ i ∈ range N, ‖v i‖^2) ≤
      ∫ x in (0:ℝ)..1, cosine 1 x * ‖polynomial N v x‖^2 := by
    rw [← norm_poly,← intervalIntegral.integral_const_mul]
    have hp : Continuous (fun x => ‖polynomial N v x‖^2) := (polynomial_cont N v).norm.pow _
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hp.const_mul _).intervalIntegrable _ _) (((weight_cont 1).mul hp).intervalIntegrable _ _)
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := (weight_minima 1).2.2 (show cosine 1 x ∈ cosine 1 '' Icc 0 1 from ⟨x,hx,rfl⟩)
    norm_num at h
    exact h
  linarith only [hh,hm]

end Transport.Proofs
end
