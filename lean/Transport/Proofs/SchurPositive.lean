/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SchurForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
namespace Transport.Proofs.Schur

/-- After charging a pair, reserve the error allowance at its second
coordinate. The induction parameter counts the rows still to update. -/
lemma step_bound {p c : ℕ} (hp : 0 < p) (xs : List Pair) (rows : Triangle)
    (h : valid p c xs rows = true) (hc : 2*xs.length ≤ c) (v : ℕ → ℂ) :
    (p:ℝ)*form (next p c xs rows) v + ‖linear xs v‖^2 +
      (p:ℝ)*((c:ℝ)-2*xs.length)*mass xs.length v ≤ (p:ℝ)*form rows v := by
  induction xs generalizing rows v with
  | nil => simp [linear,mass,next]
  | cons x xs ih =>
    cases rows with
    | nil => simp [valid] at h
    | cons row rows =>
      obtain ⟨d,zs⟩ := row
      simp only [valid,Bool.and_eq_true,Nat.ble_eq] at h
      rw [List.length_cons] at hc
      have hd := mul_le_mul_of_nonneg_right
        (diagonal_bound (x := x) hp (show 0 < c by omega) h.1.1) (sq_nonneg ‖v 0‖)
      have ho := charge_row hp x (v 0) xs zs h.1.2 (shift v)
      have ht := ih rows h.2 (by omega) (shift v)
      simp only [form,next,linear,Tail.sq_sum,norm_mul,mul_pow,List.length_cons,mass,
        Nat.cast_add,Nat.cast_one]
      linarith only [hd,ho,ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg ‖v 0‖)]

private lemma complete (p : ℕ) (a b : ℂ) :
    0 ≤ (p:ℝ)*((p:ℝ)*‖a‖^2 + 2*realPair a b) + ‖b‖^2 := by
  have hid : (p:ℝ)*((p:ℝ)*‖a‖^2 + 2*realPair a b) + ‖b‖^2 = ‖(p:ℂ)*a+b‖^2 := by
    simp [Tail.sq_sum,realPair]
    ring
  rw [hid]
  exact sq_nonneg _

theorem check_nonneg (n : ℕ) (rows : Triangle) (h : check n rows = true) (v : ℕ → ℂ) :
    0 ≤ form rows v := by
  induction n generalizing rows v with
  | zero =>
    cases rows with
    | nil => simp [form]
    | cons => simp [check] at h
  | succ n ih =>
    cases rows with
    | nil => simp [check] at h
    | cons row rows =>
      obtain ⟨p,b⟩ := row
      simp only [check,Bool.and_eq_true,Nat.ble_eq] at h
      have hp : 0 < p := h.1.1
      have hp' : 0 < (p:ℝ) := by positivity
      have htail := mul_nonneg hp'.le (ih _ h.2 (shift v))
      have hs := step_bound hp b rows h.1.2 le_rfl (shift v)
      simp only [Nat.cast_mul,Nat.cast_ofNat,sub_self,mul_zero,zero_mul,add_zero] at hs
      apply nonneg_of_mul_nonneg_right _ hp'
      rw [form]
      linarith only [htail,hs,complete p (v 0) (linear b (shift v))]

end Transport.Proofs.Schur
end
