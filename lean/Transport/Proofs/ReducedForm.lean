/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ParityPairs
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

lemma sp (k : ℝ) (i : ℕ) : 0 < spectrum (i+1) k := by
  unfold spectrum
  positivity

lemma cp (k : ℝ) (i : ℕ) : 0 < C (spectrum (i+1) k) := by
  have hs := sp k i
  unfold C
  positivity

private lemma reduced_entry (c : Params) (hc : B5.At c 2) (k s : ℝ) (hs : 0 < s) (n q u v : ℂ) :
    Tail.entry (Archive.reduced.profile 1) c k s n q u v 0 =
      Dq s * ‖q‖^2 + (C s*‖n+q‖^2 +
        2*realPair (-q/40 - Complex.I * (↑(k/s) : ℂ) * (2*q + v)) (n+q)) := by
  have hD : c.D = 1/1000 := by norm_num [hc.2.1,B5]
  have ha : c.α = 1/10 := by norm_num [hc.2.2.1,B5]
  rw [Tail.entry_exact,mul_assoc c.α s (‖_‖^2),Parity.norm_potential _ hs]
  norm_num [Profile.commonLoss,Fixture.profile,Archive.reduced,hD,ha,hc.2.2.2.2,
    C,Dq,div_eq_mul_inv,realPair,Complex.sq_norm,Complex.normSq_apply]
  field_simp
  ring

lemma complete (s : ℝ) (hs : 0 < s) (z r : ℂ) :
    s*‖z‖^2 + 2*realPair r z =
      -(‖r‖^2 / s) + s*‖z - (-r / (s:ℂ))‖^2 := by
  simp only [realPair,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.neg_re,Complex.neg_im]
  field_simp
  ring

end Elimination
open Elimination

/-- B5, exact substitution of vorticity z = n+q and the adjoint mixed term. -/
theorem reduced_form (c : Params) (hc : B5.At c 2) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    (Archive.reduced.profile 1).block c k N n q =
    Reduced.diagonal k N q + ∑ i ∈ Finset.range N,
      (Reduced.C (spectrum (i+1) k)*‖n i+q i‖^2 +
        2*realPair (Reduced.adjoint k N q i) (n i+q i)) := by
  rw [Tail.block_sum,diagonal,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hp : cosAction (Archive.reduced.profile 1).p N q i = 0 := by
    simp [cosAction,cosEntry,Archive.reduced,Fixture.profile,scaleHarmonics]
  rw [Tail.atIndex,hp]
  exact reduced_entry c hc k _ (sp k i) _ _ _ _

/-- Exact elimination of the vorticity, including attainment at the minimizer. -/
theorem reduced_minimum (c : Params) (hc : B5.At c 2) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    let P := Archive.reduced.profile 1
    let z := Reduced.minimizing k N q
    P.block c k N n q = Reduced.H k N q +
      ∑ i ∈ Finset.range N, Reduced.C (spectrum (i+1) k)*‖n i+q i-z i‖^2 ∧
    P.block c k N (z-q) q = Reduced.H k N q ∧
    Reduced.H k N q ≤ P.block c k N n q := by
  intro P z
  have he (u : ℕ → ℂ) : P.block c k N u q = H k N q +
      ∑ i ∈ range N, C (spectrum (i+1) k)*‖u i+q i-z i‖^2 := by
    rw [reduced_form c hc,H,loss,sub_add_eq_add_sub,add_sub_assoc,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [complete _ (cp k i),add_comm,sub_eq_add_neg]
    rfl
  refine ⟨he n,?_,?_⟩
  · rw [he]
    simp
  · rw [he]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (cp k i).le (sq_nonneg _))

end Transport.Proofs
end
