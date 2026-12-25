/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetAlgebra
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

open Parity

lemma scaled_self (c : Params) (r k : ℝ) (hh : 0 < h) (η : ℝ)
    (n φ : ℕ → ℂ) (i : ℕ) :
    h*self (profile c r h η) c k n (Onset.pv k n φ) i =
      Onset.diagonal c r h η k n φ i := by
  have hd : stencil i i = -(if i=0 then 1 else 0) := by
    unfold stencil
    split_ifs <;> first | omega | ring
  have hz (x : ℂ) : realPair x (Complex.I*x) = 0 := by simp [realPair]; ring
  rw [self,mul_add,bare_formula c r k hh,interaction_formula c r k hh,hd,hz,Onset.diagonal]
  split <;> ring

lemma scaled_cross (c : Params) (r k : ℝ) (hh : 0 < h) (η : ℝ)
    (n φ : ℕ → ℂ) (i j : ℕ) (hij : i < j) :
    h*cross (profile c r h η) k n (Onset.pv k n φ) i j =
      if j = i+2 then edge r η k n φ i else 0 := by
  have h1 : stencil i j = if j=i+2 then 1 else 0 := by
    unfold stencil
    split_ifs <;> first | omega | ring
  have h2 : stencil j i = stencil i j := by
    unfold stencil
    rw [add_comm (j-i) (i-j),add_comm j i]
  rw [cross,mul_add,interaction_formula c r k hh,interaction_formula c r k hh,h2,h1]
  split
  · next h =>
    subst j
    have he : realPair (φ (i+2)) (Complex.I*φ i) = -realPair (φ i) (Complex.I*φ (i+2)) := by
      simp [realPair]
      ring
    rw [he,edge]
    ring
  · ring

lemma scaled_row (c : Params) (r k : ℝ) (hh : 0 < h) (η : ℝ)
    (n φ : ℕ → ℂ) (N i : ℕ) :
    h*row (profile c r h η) c k N n (Onset.pv k n φ) i =
      Onset.diagonal c r h η k n φ i + (if i+2 < N then edge r η k n φ i else 0) := by
  rw [row,mul_add,scaled_self c r k hh,Finset.mul_sum]
  congr 1
  calc
    _ = ∑ j ∈ Finset.range N, if j = i+2 then edge r η k n φ i else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · rw [ite_eq_left hij,scaled_cross c r k hh η n φ i j hij]
      · rw [ite_eq_right hij,mul_zero,ite_eq_right (by omega : j ≠ i+2)]
    _ = _ := by simp only [Finset.sum_ite_eq',Finset.mem_range]

end Near
open Near

theorem onset_split (c : Params) (r h η k : ℝ) (hh : 0 < h) (N : ℕ) (n φ : ℕ → ℂ) :
    h * (Onset.profile c r h η).block c k N n (Onset.pv k n φ) =
      (∑ i ∈ Finset.range N, Onset.diagonal c r h η k n φ i) +
      ∑ i ∈ Finset.range (N-2), Onset.edge r η k n φ i := by
  rw [Parity.block_ordered,Finset.mul_sum]
  simp_rw [scaled_row c r k hh]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  have he : (Finset.range N).filter (fun i => i+2 < N) = Finset.range (N-2) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he]

end Transport.Proofs
