/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ParityEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Transport.Proofs.Parity

variable {P : Profile} {d i j : ℕ}

/-- Odd differences and odd reflected sums cannot meet even frequencies. -/
lemma opposite (a : Harmonics) (ha : ∀ e ∈ a, e.1 % 2 = 0) (h : i%2 ≠ j%2) :
    cosEntry a i j = 0 := by
  induction a with
  | nil => simp [cosEntry]
  | cons e a ih =>
    have he := ha e List.mem_cons_self
    have h₁ : i-j+(j-i) ≠ e.1 := by omega
    have h₂ : i+j+2 ≠ e.1 := by omega
    have htail := ih (fun e he => ha e (List.mem_cons_of_mem _ he))
    simp only [cosEntry,List.map_cons,List.sum_cons,ite_eq_right h₁,ite_eq_right h₂,sub_zero,mul_zero,
      zero_add]
    exact htail

theorem off_band (hP : P.Band d) (c : Params) (k : ℝ) (L par : ℕ) {t u : ℕ}
    (h : t+(d+1) < u) : off P c k L par t u = 0 := by
  have hgap : radial par t + d < radial par u := by unfold radial; omega
  have hne : radial par t ≠ radial par u := by omega
  obtain ⟨ha,hb,hp⟩ := hP
  have hz (x : ℕ) : speed P c x (radial par t) (radial par u) = 0 := by
    simp [speed,hne,cosine_band P.a d _ _ ha (.inl hgap),cosine_band P.b d _ _ hb (.inl hgap)]
  simp [off,hne,hz,cosine_band P.p d _ _ hp (.inl hgap),Complex.ext_iff]

lemma paired_sum (n : ℕ) (F : ℕ → ℝ) :
    (∑ t ∈ range (2*n), F t) = ∑ i ∈ range n, (F (2*i) + F (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2 = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,add_assoc]

lemma parity_sum (N : ℕ) (F : ℕ → ℝ) (h : N%2 = 0) :
    (∑ i ∈ range N, F i) = (∑ i ∈ range (N/2), F (2*i)) +
      ∑ i ∈ range (N/2), F (2*i+1) := by
  rw [← sum_add_distrib,← paired_sum,show 2*(N/2) = N by omega]

lemma ordered_sum (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ range N, ∑ j ∈ range N, F i j) =
      ∑ i ∈ range N, (F i i + ∑ j ∈ range N, if i < j then F i j + F j i else 0) := by
  have he (i j : ℕ) : F i j = (if j=i then F i j else 0) +
      (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne',h.not_gt]
    · simp [h]
    · simp [h,h.ne,h.not_gt]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [he]
  simp only [sum_add_distrib,sum_ite_eq']
  rw [sum_comm (f := fun i j => if j < i then F i j else 0),add_assoc]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    simp [hi]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h]

end Transport.Proofs.Parity
