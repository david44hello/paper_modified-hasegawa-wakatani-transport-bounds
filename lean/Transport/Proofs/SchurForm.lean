/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SchurRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace Transport.Proofs.Schur

def shift (v : ℕ → ℂ) (i : ℕ) := v (i+1)

def linear : List Pair → (ℕ → ℂ) → ℂ
  | [], _ => 0
  | x::xs, v => decode x * v 0 + linear xs (shift v)

def mass : ℕ → (ℕ → ℂ) → ℝ
  | 0, _ => 0
  | n+1, v => ‖v 0‖^2 + mass n (shift v)

def form : Triangle → (ℕ → ℂ) → ℝ
  | [], _ => 0
  | (p,b)::rows, v =>
    (p:ℝ)*‖v 0‖^2 + 2*realPair (v 0) (linear b (shift v)) + form rows (shift v)

private lemma charge_pair {p : ℕ} {x y z : Pair} (hp : 0 < p)
    (hr : 0 < (corr p x y z).1) (hi : 0 < (corr p x y z).2) (a b : ℂ) :
    (p:ℝ)*realPair a (decode (corr p x y z)*b) + realPair (decode x*a) (decode y*b) ≤
    (p:ℝ)*realPair a (decode z*b) + (p:ℝ)*(‖a‖^2+‖b‖^2) := by
  have hb : realPair a (err p x y z*b) ≤ (p:ℝ)*(‖a‖^2+‖b‖^2) := by
    refine (le_abs_self _).trans ((Tail.pair_bound _ _).trans ?_)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (error_bound hp hr hi)
      (norm_nonneg b)) (norm_nonneg a)).trans ?_
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg (‖a‖-‖b‖))]
  have hid : realPair a (err p x y z*b) =
      (p:ℝ)*realPair a (decode (corr p x y z)*b) +
      realPair (decode x*a) (decode y*b) - (p:ℝ)*realPair a (decode z*b) := by
    simp only [err,realPair,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.natCast_re,Complex.natCast_im]
    ring
  linarith only [hb,hid]

lemma charge_row {p : ℕ} (hp : 0 < p) (x : Pair) (a : ℂ) (ys zs : List Pair)
    (h : safe ys (sweep p x ys zs) = true) (v : ℕ → ℂ) :
    (p:ℝ)*realPair a (linear (sweep p x ys zs) v) + realPair (decode x*a) (linear ys v) ≤
    (p:ℝ)*realPair a (linear zs v) + (p:ℝ)*((ys.length:ℝ)*‖a‖^2 + mass ys.length v) := by
  induction ys generalizing zs v with
  | nil => simp [linear,sweep,mass,realPair]
  | cons y ys ih =>
    cases zs with
    | nil => simp [sweep,safe] at h
    | cons z zs =>
      simp only [sweep,safe,Bool.and_eq_true,Nat.ble_eq] at h
      have hh := charge_pair (x := x) (y := y) (z := z) hp h.1.1 h.1.2 a (v 0)
      have ht := ih zs h.2 (shift v)
      simp only [sweep,linear,Tail.pair_sum,List.length_cons,Nat.cast_add,Nat.cast_one,mass]
      linarith only [hh,ht]

end Transport.Proofs.Schur
end
