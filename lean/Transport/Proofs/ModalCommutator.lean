/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.ModalMatrix
public import Transport.Proofs.ModalEntries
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

/-- Sum an identity after pairing both orientations of each entry.
The diagonal is doubled on both sides. -/
lemma sum_symmetric (N : ℕ) (X Y : ℕ → ℕ → ℂ)
    (h : ∀ i j, X i j + X j i = Y i j + Y j i) :
    (∑ i ∈ range N, ∑ j ∈ range N, X i j) = ∑ i ∈ range N, ∑ j ∈ range N, Y i j := by
  have hh : (∑ i ∈ range N, ∑ j ∈ range N, (X i j + X j i)) =
      ∑ i ∈ range N, ∑ j ∈ range N, (Y i j + Y j i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
  simp only [Finset.sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => X j i),sum_comm (f := fun i j => Y j i),
    ← two_mul,← two_mul] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hh

lemma form_real (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    form P c k N n φ =
      ↑(∑ i ∈ range N, ∑ j ∈ range N, (term P c k n φ i j).re) := by
  rw [form]
  simp only [Complex.ofReal_sum]
  apply sum_symmetric
  intro i j
  rw [(modal_hermitian c P k n φ i j).2.2]
  apply Complex.ext <;> simp

end Blocks
open Blocks

theorem modal_commutator (b : ℝ) (a : Harmonics) (k w : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    let M := ModalMatrix.M b a
    let q := Onset.pv k n φ
    let d := ModalMatrix.comm b a k w
    (↑(2*w*(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (star (q i)*(M i j:ℂ)*(-Complex.I*(k:ℂ)*φ j)).re)) : ℂ) =
      ↑(2*w*(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Complex.I*(k:ℂ)*star (n i)*(M i j:ℂ)*φ j).re)) +
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, star (φ i)*d i j*φ j := by
  intro A q d
  simp only [Finset.mul_sum,Complex.ofReal_sum,← Finset.sum_add_distrib]
  apply sum_symmetric
  intro i j
  dsimp only [q,d,A,Onset.pv,ModalMatrix.comm,S]
  rw [symmetric b a j i]
  apply Complex.ext <;> simp <;> ring

theorem modal_commutator_sign (b : ℝ) (a : Harmonics) (k w : ℝ)
    (h : ModalMatrix.M b a 0 1 = 1) :
    let φ := fun i : ℕ => if i = 0 then (1:ℂ) else if i = 1 then Complex.I else 0
    let d := ModalMatrix.comm b a k w
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, star (φ i)*d i j*φ j) =
      ↑(2*k*w*(spectrum 2 k-spectrum 1 k)) := by
  intro φ d
  have h' : M b a 1 0 = 1 := (symmetric b a 1 0).trans h
  simp [Finset.sum_range_succ,φ,d,ModalMatrix.comm,h,h',S]
  ring_nf
  rw [Complex.I_sq]
  ring

end Transport.Proofs
end
