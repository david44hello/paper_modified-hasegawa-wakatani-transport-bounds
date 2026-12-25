/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.BlockCut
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
open Tail

lemma mass_sq (N : ℕ) (q : ℕ → ℂ) : Reduced.mass N q = length₂ N q ^ 2 :=
  (length_sq N q).symm

lemma length_bound {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (N : ℕ) (x y z : ℕ → ℂ)
    (h : ∀ i < N, ‖z i‖ ≤ a*‖x i‖+d*‖y i‖) :
    length₂ N z ≤ a*length₂ N x + d*length₂ N y := by
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg ha (length_nonneg _ _))
    (mul_nonneg hd (length_nonneg _ _)))
  rw [length_sq]
  refine le_trans (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _)
    (h i (mem_range.mp hi)) 2)) ?_
  have he (i) : (a*‖x i‖+d*‖y i‖)^2 =
      a^2*‖x i‖^2 + d^2*‖y i‖^2 + 2*a*d*(‖x i‖*‖y i‖) := by ring
  simp only [he,sum_add_distrib,← mul_sum,← length_sq]
  linarith only [mul_le_mul_of_nonneg_left (length_product N x y)
    (show 0 ≤ 2*a*d by positivity)]

lemma slope_norm (N : ℕ) (q : ℕ → ℂ) :
    length₂ N (mulSlope N q) ≤ Reduced.b * length₂ N q := by
  let a := (Archive.reduced.profile 1).b
  refine (length_bound (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 1)
    N q (cosAction a N q) (mulSlope N q) ?_).trans ?_
  · intro i _
    simpa only [mulSlope,a,norm_mul,Complex.norm_ofNat,one_mul] using
      norm_add_le (2*q i) (cosAction a N q i)
  · rw [one_mul,Reduced.b,add_mul]
    exact add_le_add le_rfl (action_bound a N q)

lemma band : ∀ e ∈ (Archive.reduced.profile 1).b, e.1 ≤ 16 := by
  norm_num [Archive.reduced,Fixture.profile,scaleHarmonics]

lemma coeff : Reduced.b = 18009408/1000000 := by
  norm_num [Reduced.b,amplitude,Archive.reduced,Fixture.profile,scaleHarmonics]

end Elimination
open Elimination

/-- Norm bound on the full PV slope, and the support of the adjoint. -/
theorem reduced_support (k : ℝ) (J N : ℕ) (q : ℕ → ℂ) :
    Reduced.mass N (Reduced.mulSlope N q) ≤ Reduced.b^2 * Reduced.mass N q ∧
    ∀ i : ℕ, i+16 < J → Reduced.adjoint k N (high J q) i = 0 := by
  constructor
  · rw [mass_sq,mass_sq,← mul_pow]
    exact pow_le_pow_left₀ (Tail.length_nonneg _ _) (slope_norm N q) 2
  · intro i hi
    have hx : high J q i = 0 := ite_eq_left (by omega)
    have hzero : cosAction (Archive.reduced.profile 1).b N (high J q) i = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases hj : j < J
      · simp [high,hj]
      · rw [cosine_band _ 16 i j band (.inl (by omega)),Complex.ofReal_zero,zero_mul]
    simp [adjoint,mulSlope,hx,hzero]

end Transport.Proofs
end
