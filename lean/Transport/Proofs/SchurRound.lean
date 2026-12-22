/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Schur
public import Transport.Proofs.TailEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace Transport.Proofs.Schur

def decode (x : Pair) : ℂ := ⟨(x.1:ℝ)-offset, (x.2:ℝ)-offset⟩

/-- A strictly positive result rules out truncation in natural subtraction. -/
private lemma division {p a b : ℕ} (hp : 0 < p) (h : 0 < (a-b)/p) :
    (p:ℝ) * (((a-b)/p:ℕ):ℝ) ≤ (a:ℝ)-b ∧
    (a:ℝ)-b ≤ (p:ℝ) * ((((a-b)/p:ℕ):ℝ)+1) := by
  have hba : b ≤ a := le_of_not_gt fun hlt => by
    rw [Nat.sub_eq_zero_of_le hlt.le,Nat.zero_div] at h
    exact (lt_irrefl _ h)
  rw [← Nat.cast_sub hba]
  have hlo := Nat.div_mul_le_self (a-b) p
  rw [Nat.mul_comm] at hlo
  exact ⟨by exact_mod_cast hlo,by exact_mod_cast (Nat.lt_mul_div_succ (a-b) hp).le⟩

private lemma re_bound {p x y a b z : ℕ} (hp : 0 < p) (h : 0 < re p x y a b z) :
    (p:ℝ) * re p x y a b z ≤ (z:ℝ)*p -
      (((x:ℝ)-offset)*((a:ℝ)-offset) + ((y:ℝ)-offset)*((b:ℝ)-offset)) ∧
    (z:ℝ)*p - (((x:ℝ)-offset)*((a:ℝ)-offset) + ((y:ℝ)-offset)*((b:ℝ)-offset)) ≤
      (p:ℝ) * ((re p x y a b z:ℝ)+1) := by
  let A := z*p + offset*((x+y)+(a+b))
  let B := x*a + y*b + 2*(offset*offset)
  have he : (z:ℝ)*p - (((x:ℝ)-offset)*((a:ℝ)-offset) + ((y:ℝ)-offset)*((b:ℝ)-offset)) =
      (A:ℝ)-B := by unfold A B; push_cast; ring
  rw [he]
  exact division (a := A) (b := B) hp h

private lemma im_bound {p x y a b z : ℕ} (hp : 0 < p) (h : 0 < im p x y a b z) :
    (p:ℝ) * im p x y a b z ≤ (z:ℝ)*p -
      (((x:ℝ)-offset)*((b:ℝ)-offset) - ((y:ℝ)-offset)*((a:ℝ)-offset)) ∧
    (z:ℝ)*p - (((x:ℝ)-offset)*((b:ℝ)-offset) - ((y:ℝ)-offset)*((a:ℝ)-offset)) ≤
      (p:ℝ) * ((im p x y a b z:ℝ)+1) := by
  let A := z*p + offset*(x+b) + y*a
  let B := x*b + offset*(y+a)
  have he : (z:ℝ)*p - (((x:ℝ)-offset)*((b:ℝ)-offset) - ((y:ℝ)-offset)*((a:ℝ)-offset)) =
      (A:ℝ)-B := by unfold A B; push_cast; ring
  rw [he]
  exact division (a := A) (b := B) hp h

lemma diagonal_bound {p c d : ℕ} {x : Pair} (hp : 0 < p) (hc : 0 < c)
    (hd : c ≤ re p x.1 x.2 x.1 x.2 d) :
    (p:ℝ) * ((re p x.1 x.2 x.1 x.2 d - c : ℕ):ℝ) + ‖decode x‖^2 + (p:ℝ)*c ≤ (p:ℝ)*d := by
  have h := (re_bound hp (hc.trans_le hd)).1
  rw [Nat.cast_sub hd,Complex.sq_norm,Complex.normSq_apply]
  simp only [decode]
  linarith only [h]

def err (p : ℕ) (x y z : Pair) : ℂ :=
  (p:ℂ)*decode (corr p x y z) - (p:ℂ)*decode z + conj (decode x)*decode y

lemma error_bound {p : ℕ} {x y z : Pair} (hp : 0 < p) (hr : 0 < (corr p x y z).1)
    (hi : 0 < (corr p x y z).2) : ‖err p x y z‖ ≤ 2*(p:ℝ) := by
  obtain ⟨hl,hu⟩ := re_bound (x := x.1) (y := x.2) (a := y.1) (b := y.2) (z := z.1) hp hr
  obtain ⟨hm,hn⟩ := im_bound (x := x.1) (y := x.2) (a := y.1) (b := y.2) (z := z.2) hp hi
  have hr' : |(err p x y z).re| ≤ (p:ℝ) := by
    simp [err,decode,corr,abs_le]
    constructor <;> linarith
  have hi' : |(err p x y z).im| ≤ (p:ℝ) := by
    simp [err,decode,corr,abs_le]
    constructor <;> linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [sq_le_sq.mpr (hr'.trans (le_abs_self _)),
    sq_le_sq.mpr (hi'.trans (le_abs_self _)),sq_nonneg (p:ℝ)]

end Transport.Proofs.Schur
end
