/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Finset Real
namespace Transport.Proofs

theorem cosine_band (a : Harmonics) (d i j : ℕ) (ha : ∀ e ∈ a, e.1 ≤ d)
    (h : i+d < j ∨ j+d < i) : cosEntry a i j = 0 := by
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

theorem entry_symm (a : Harmonics) (i j : ℕ) : cosEntry a i j = cosEntry a j i := by
  unfold cosEntry
  rw [add_comm (i-j) (j-i),add_comm i j]

private lemma one_partner (N m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (∑ j ∈ range N, if j = m then r else 0) ≤ r := by
  rw [Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact hr

private lemma single_row (N i m : ℕ) (r : ℝ) :
    ∑ j ∈ range N, |r/2 * ((if i-j+(j-i) = m then (1:ℝ) else 0) -
      (if i+j+2 = m then (1:ℝ) else 0))| ≤ |r| := by
  let k := if m ≤ i then i-m else m-i-2
  have hn : 0 ≤ |r|/2 := by positivity
  calc
    _ ≤ ∑ j ∈ range N, ((if j = i+m then |r|/2 else 0) +
        (if j = k then |r|/2 else 0)) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      unfold k
      split_ifs <;> first | omega | norm_num
      exact hn
    _ ≤ |r|/2 + |r|/2 := by
      rw [sum_add_distrib]
      exact add_le_add (one_partner N (i+m) _ hn) (one_partner N k _ hn)
    _ = _ := by ring

theorem row_bound (a : Harmonics) (N i : ℕ) :
    ∑ j ∈ range N, |cosEntry a i j| ≤ amplitude a := by
  induction a with
  | nil => simp [cosEntry,amplitude]
  | cons e a ih =>
    have h (j : ℕ) : cosEntry (e::a) i j =
        e.2/2 * ((if i-j+(j-i) = e.1 then (1:ℝ) else 0) -
          (if i+j+2 = e.1 then (1:ℝ) else 0)) + cosEntry a i j := by
      simp [cosEntry]
    simp_rw [h]
    apply (sum_le_sum (fun j _ => abs_add_le _ (cosEntry a i j))).trans
    rw [sum_add_distrib]
    exact add_le_add (single_row N i e.1 e.2) ih

theorem col_bound (a : Harmonics) (N j : ℕ) :
    ∑ i ∈ range N, |cosEntry a i j| ≤ amplitude a := by
  simp_rw [entry_symm a _ j]
  exact row_bound a N j

end Transport.Proofs
end
