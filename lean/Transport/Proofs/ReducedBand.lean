/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ReducedBounds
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

open Elimination

namespace Elimination

lemma short_adjoint (k : ℝ) {N i : ℕ} (hN : 96 ≤ N) (hi : i < 80) (q : ℕ → ℂ) :
    adjoint k 96 q i = adjoint k N q i := by
  have h : cosAction (Archive.reduced.profile 1).b 96 q i =
      cosAction (Archive.reduced.profile 1).b N q i := by
    apply sum_subset (range_mono hN)
    intro j _ hj
    have hj' := mt mem_range.mpr hj
    rw [cosine_band _ 16 i j band (.inl (by omega)),Complex.ofReal_zero,zero_mul]
  rw [adjoint,adjoint,mulSlope,mulSlope,h]

lemma far_adjoint (k : ℝ) (N i : ℕ) (hi : 80 ≤ i) (q : ℕ → ℂ) :
    adjoint k N q i = adjoint k N (high 64 q) i := by
  have h : cosAction (Archive.reduced.profile 1).b N q i =
      cosAction (Archive.reduced.profile 1).b N (high 64 q) i := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j < 64
    · rw [cosine_band _ 16 i j band (.inr (by omega)),Complex.ofReal_zero,zero_mul,zero_mul]
    · rw [high,ite_eq_right hj]
  have hx : high 64 q i = q i := ite_eq_right (by omega)
  rw [adjoint,adjoint,mulSlope,mulSlope,h,hx]

lemma loss_cut (k : ℝ) (N : ℕ) (hN : 96 ≤ N) (q : ℕ → ℂ) :
    loss k N N q - loss k N N (high 64 q) =
    loss k 96 80 q - loss k 96 80 (high 64 q) := by
  simp only [loss,← sum_sub_distrib]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (show 80 ≤ N by omega))
    (f := fun i => ‖adjoint k N q i‖^2 / C (spectrum (i+1) k) -
      ‖adjoint k N (high 64 q) i‖^2 / C (spectrum (i+1) k)) ?_)
  · apply sum_congr rfl
    intro i hi
    rw [short_adjoint k hN (mem_range.mp hi), short_adjoint k hN (mem_range.mp hi)]
  · intro i _ hi
    rw [far_adjoint k N i (le_of_not_gt (mt mem_range.mpr hi)),sub_self]

end Elimination

/-- Exact compression of the difference of reduced forms. Only 80
intermediate modes and 96 PV modes are needed at every longer cutoff. -/
theorem reduced_band (k : ℝ) (N : ℕ) (hN : 96 ≤ N) (q : ℕ → ℂ) :
    Reduced.H k N q - Reduced.H k N (high 64 q) +
      Reduced.radial k * Reduced.mass 96 (high 64 q) = Reduced.augmented k q := by
  have hd : diagonal k N q - diagonal k N (high 64 q) = diagonal k 64 q := by
    rw [diagonal,diagonal,← sum_sub_distrib,diagonal]
    symm
    refine Eq.trans ?_ (sum_subset (range_mono (show 64 ≤ N by omega))
      (f := fun i => Dq (spectrum (i+1) k)*‖q i‖^2 -
        Dq (spectrum (i+1) k)*‖high 64 q i‖^2) ?_)
    · exact sum_congr rfl fun i hi => by simp [high,mem_range.mp hi]
    · exact fun i _ hi => by rw [high,ite_eq_right (mt mem_range.mpr hi),sub_self]
  unfold H augmented
  linarith only [hd,loss_cut k N hN q]

end Transport.Proofs
end
