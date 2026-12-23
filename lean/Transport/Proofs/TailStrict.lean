/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridStrict
import Transport.Proofs.Arithmetic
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


open Finset

namespace Tail

lemma nonzero_mass (J : ℕ) (n q : ℕ → ℂ) (h : ∃ i < J, n i ≠ 0 ∨ q i ≠ 0) :
    0 < modeMass J n q := by
  obtain ⟨i,hi,hx⟩ := h
  refine sum_pos' (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ⟨i,mem_range.mpr hi,?_⟩
  rcases hx with hx|hx
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hx))

lemma strict_reduce (P : Profile) (c : Params) (hP : P.Valid) (k : ℝ) (hk : 0 < k)
    (J d L : ℕ) (hb : P.Band d) (hL : L+d ≤ J) (hp : passes P c k L)
    (m : ℝ) (hm : 0 < m) (hD : 0 < margin P c k J)
    (h : charge P (ratio k (J-d)) ^ 2 ≤ (margin P c k L - m)*margin P c k J)
    (n q : ℕ → ℂ) (hz : ∃ i < J, n i ≠ 0 ∨ q i ≠ 0)
    (hmatrix : (∃ i < L, n i ≠ 0 ∨ q i ≠ 0) → 0 < P.augmented c k L d m n q) :
    0 < P.augmented c k J d (margin P c k J) n q := by
  by_cases hx : ∃ i < L, n i ≠ 0 ∨ q i ≠ 0
  · exact (hmatrix hx).trans_le (reduce P c hP k hk J d L hb hL hp m hm.le hD h n q)
  push Not at hx
  have hn : high L n = n := by
    funext i
    by_cases hi : i < L
    · exact (ite_eq_left hi).trans (hx i hi).1.symm
    · exact ite_eq_right hi
  have hq : high L q = q := by
    funext i
    by_cases hi : i < L
    · exact (ite_eq_left hi).trans (hx i hi).2.symm
    · exact ite_eq_right hi
  have he := high_mass_bound P c hP k hk L J hp n q
  rw [hn,hq] at he
  have hc := across P c hP k hk J d hb n q
  have hx' := nonzero_mass J n q hz
  have hy := mass_pos (J+d) (high J n) (high J q)
  have ha := tail_absorption (margin P c k L-m) (-charge P (ratio k (J-d)))
    (margin P c k J*modeMass (J+d) (high J n) (high J q)) (√(modeMass J n q))
    (√(modeMass (J+d) (high J n) (high J q))) _ hD
    (by rw [neg_sq]; exact (div_le_iff₀ hD).mpr h) (by rw [Real.sq_sqrt hy])
  rw [Real.sq_sqrt hx'.le] at ha
  unfold Profile.augmented
  linarith only [ha,he,hc,mul_pos hm hx']

end Tail

end Transport.Proofs
end
