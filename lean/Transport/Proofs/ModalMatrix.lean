/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.ModalMatrix
public import Transport.Proofs.ModalCommutator
import Mathlib.Tactic.Abel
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


open ModalMatrix
namespace Blocks
open Finset
variable {i j : ℕ} {P : Profile} {c : Params} {k : ℝ}

open Parity
variable (P : Profile) (c : Params) (k : ℝ) (n φ : ℕ → ℂ)

lemma interaction_pv (i j : ℕ) :
    interaction P k n (Onset.pv k n φ) i j =
      P.γ*(cosEntry P.p i j * realPair (Onset.pv k n φ j) (Onset.pv k n φ i)) -
      2*k*(P.aE*cosEntry P.a i j * realPair (n j) (Complex.I*φ i) +
        P.aQ*cosEntry P.b i j * realPair (Onset.pv k n φ j) (Complex.I*φ i)) := by
  have hs : 0 < spectrum (i+1) k := by unfold spectrum; positivity
  rw [interaction,Near.pv_sum]
  have hh (v : ℂ) : realPair v (Complex.I * (-(spectrum (i+1) k:ℂ)*φ i)) =
      -spectrum (i+1) k * realPair v (Complex.I*φ i) := by
    simp [realPair]; ring
  rw [hh,hh]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma diagonal_expansion (i : ℕ) :
    (term P c k n φ i i).re = self P c k n (Onset.pv k n φ) i := by
  have hs : 0 < spectrum (i+1) k := by unfold spectrum; positivity
  have he : -(-(spectrum (i+1) k:ℂ)*φ i)/(spectrum (i+1) k:ℂ) = φ i := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hs.ne')]
    ring
  rw [self,interaction_pv]
  simp only [bare,Tail.entry,Near.pv_sum,he,mul_zero,add_zero,Tail.pair_self]
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp [term,NN,NP,PP,ModalMatrix.comm,M,ModalMatrix.delta,S,Onset.pv,realPair,
    -Complex.ofReal_pow]
  ring

set_option maxHeartbeats 800000 in
lemma cross_expansion (i j : ℕ) (h : i < j) :
    (term P c k n φ i j).re + (term P c k n φ j i).re =
      cross P k n (Onset.pv k n φ) i j := by
  rw [cross,interaction_pv,interaction_pv]
  simp only [term,NN,NP,PP,ModalMatrix.comm,M,ModalMatrix.delta,h.ne,h.ne',
    ↓reduceIte,mul_zero,zero_add,entry_symm P.a j i,entry_symm P.b j i,entry_symm P.p j i]
  simp [S,Onset.pv,realPair]
  ring

end Blocks
open Blocks

theorem modal_matrix (c : Params) (P : Profile) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    ModalMatrix.form P c k N n φ = ↑(P.block c k N n (Onset.pv k n φ)) := by
  rw [form_real,Parity.ordered_sum,Parity.block_ordered]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Parity.row,diagonal_expansion]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [ite_eq_left h,ite_eq_left h,cross_expansion P c k n φ i j h]
  · rw [ite_eq_right h,ite_eq_right h]

theorem modal_positive (c : Params) (P : Profile) (k : ℝ) (N : ℕ) :
    (∀ n q, ModalMatrix.form P c k N n (ModalMatrix.potential k n q) =
      ↑(P.block c k N n q)) ∧
    ((∀ n φ, 0 ≤ (ModalMatrix.form P c k N n φ).re) ↔
      ∀ n q, 0 ≤ P.block c k N n q) := by
  have he (n q) : form P c k N n (potential k n q) = ↑(P.block c k N n q) := by
    rw [modal_matrix,inverse_right]
  refine ⟨he,?_,?_⟩
  · intro h n q
    have hv := h n (potential k n q)
    rwa [he,Complex.ofReal_re] at hv
  · intro h n φ
    rw [modal_matrix,Complex.ofReal_re]
    exact h _ _

end Transport.Proofs
end
