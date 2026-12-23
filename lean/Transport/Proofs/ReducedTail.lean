/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ReducedNorm
public import Transport.Proofs.ReducedForm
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

lemma adjoint_bound (k t : ℝ) (hk : 0 < k) (ht : 0 ≤ t)
    (J N : ℕ) (q : ℕ → ℂ)
    (hs : ∀ i : ℕ, J ≤ i+16 → i < N → k/spectrum (i+1) k ≤ t) :
    Tail.length₂ N (adjoint k N (high J q)) ≤
      (1/40 + b*t)*Tail.length₂ N (high J q) := by
  let x := high J q
  refine (length_bound (by norm_num : (0:ℝ) ≤ 1/40) ht N x (mulSlope N x)
    (adjoint k N x) ?_).trans ?_
  · intro i hi
    by_cases he : i+16 < J
    · rw [(reduced_support k J N q).2 i he,norm_zero]
      positivity
    · have hr : 0 < k/spectrum (i+1) k := div_pos hk (sp _ _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div,norm_neg,Complex.norm_ofNat,norm_mul,norm_mul,Complex.norm_I,
        one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,one_div,div_eq_mul_inv, mul_comm ‖x i‖]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hs i (by omega) hi) (norm_nonneg _))
  · rw [add_mul,mul_comm b,mul_assoc t]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (slope_norm N x) ht)

end Elimination
open Elimination

/-- Shifted support and the loss from completing the square on a tail. -/
theorem reduced_tail (k sq sz t : ℝ) (hk : 0 < k) (hz : 0 < sz) (ht : 0 ≤ t)
    (J N : ℕ) (q : ℕ → ℂ)
    (hq : ∀ i : ℕ, J ≤ i → i < N → sq ≤ spectrum (i+1) k)
    (hs : ∀ i : ℕ, J ≤ i+16 → i < N →
      sz ≤ spectrum (i+1) k ∧ k/spectrum (i+1) k ≤ t) :
    let x := high J q
    Reduced.mass N (Reduced.adjoint k N x) ≤
      (1/40 + Reduced.b*t)^2 * Reduced.mass N x ∧
    Reduced.margin sq sz t * Reduced.mass N x ≤ Reduced.H k N x := by
  intro x
  have he : Reduced.mass N (adjoint k N x) ≤ (1/40 + b*t)^2 * Reduced.mass N x := by
    rw [mass_sq,mass_sq,← mul_pow]
    exact pow_le_pow_left₀ (Tail.length_nonneg _ _)
      (adjoint_bound k t hk ht J N q (fun i hi hn => (hs i hi hn).2)) 2
  refine ⟨he,?_⟩
  have hd : Dq sq * Reduced.mass N x ≤ diagonal k N x := by
    rw [diagonal,Reduced.mass,mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases h : i < J
    · simp [x,high,h]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold Dq
      linarith only [hq i (by omega) (mem_range.mp hi)]
  have hp : 0 < (sz/1000 + 1/10)/2 := by positivity
  have hl : loss k N N x ≤ (1/40 + b*t)^2 * Reduced.mass N x / ((sz/1000 + 1/10)/2) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right he hp.le)
    rw [loss,Reduced.mass,sum_div]
    apply sum_le_sum
    intro i hi
    by_cases h : i+16 < J
    · rw [(reduced_support k J N q).2 i h,norm_zero]
      simp
    · apply div_le_div_of_nonneg_left (sq_nonneg _) hp
      unfold C
      linarith only [(hs i (by omega) (mem_range.mp hi)).1,one_div_pos.mpr (sp k i)]
  rw [H,Reduced.margin,sub_mul,div_mul_eq_mul_div]
  exact sub_le_sub hd hl

end Transport.Proofs
end
