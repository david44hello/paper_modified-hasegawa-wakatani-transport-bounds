/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridEntries
public import Transport.Proofs.GridBatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
namespace Transport.Proofs.Grid
open RationalTest

private lemma offset_cancel {z : ℤ} (h : 0 ≤ (Schur.offset:ℤ)+z) :
    (((Schur.offset:ℤ)+z).toNat:ℝ) - Schur.offset = z := by
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h,Int.cast_add,Int.cast_natCast,add_sub_cancel_left]

lemma complex_error {z : ℤ × ℤ} {w : ℂ} (hr : Near z.1 w.re 10405) (hi : Near z.2 w.im 32896)
    (h : 0 ≤ (Schur.offset:ℤ)+z.1 ∧ 0 ≤ (Schur.offset:ℤ)+z.2) :
    ‖Schur.decode (stored z) - (S:ℂ)*w‖ ≤ (50000:ℝ) := by
  have hre : |(Schur.decode (stored z) - (S:ℂ)*w).re| ≤ 10405 := by
    simpa only [Schur.decode,stored,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,offset_cancel h.1] using (show |(z.1:ℝ) - S*w.re| ≤ 10405 from hr)
  have him : |(Schur.decode (stored z) - (S:ℂ)*w).im| ≤ 32896 := by
    simpa only [Schur.decode,stored,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,offset_cancel h.2] using (show |(z.2:ℝ) - S*w.im| ≤ 32896 from hi)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [sq_le_sq.mpr (hre.trans (le_abs_self _)),sq_le_sq.mpr (him.trans (le_abs_self _))]

private lemma pay_fee {a : ℤ} {x : ℝ} (h : Near a x 17805) (ha : fee ≤ a)
    {n : ℕ} (hn : n ≤ 80) : ((a-fee).toNat:ℝ) + 2*(n:ℝ)*50000 ≤ S*x := by
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr ha),Int.cast_sub]
  have h₁ : (n:ℝ) ≤ 80 := by exact_mod_cast hn
  have h₂ := (abs_le.mp h).2
  norm_num [fee]
  linarith only [h₁,h₂]

lemma parity_positive {p : Plan} {P : Profile} {c : Params} (h : Coefficients p.f P c)
    (hb : P.Band p.d) {k par : ℕ} (hk : k ≤ 64) (hpar : par < 2)
    (hn : p.cut k + p.d ≤ 80) (hp : parityTest p k par = true) (v : ℕ → ℂ) :
    0 ≤ Schur.upper (p.cut k+p.d) (Parity.diag P c k (p.cut k) (p.floor k) par)
      (Parity.off P c k (p.cut k) par) v := by
  let n := p.cut k + p.d
  let a := diagonal p.f k (p.cut k) (p.value k) par
  let b := above p.f k (p.cut k) par
  have hr : (List.range n).all (okRow a b n (p.d+1)) = true := (Bool.and_eq_true_iff.mp hp).1
  have hr' (i : ℕ) (hi : i < n) := List.all_eq_true.mp hr i (List.mem_range.mpr hi)
  refine Schur.certified n (p.d+1) (fun i => (a i - fee).toNat) (fun i j => stored (b i j))
    _ _ positive (show (0:ℝ) ≤ 50000 by norm_num) ?_ ?_ (Bool.and_eq_true_iff.mp hp).2 v
  · intro i hi
    have ha : fee ≤ a i := of_decide_eq_true (Bool.and_eq_true_iff.mp (hr' i hi)).1
    exact pay_fee (diagonal_near h k hpar (hi.trans_le hn)) ha hn
  · intro i hi j hj hij
    by_cases hband : j ≤ i+(p.d+1)
    · rw [Schur.filled,ite_eq_left hband]
      have hh := (Bool.and_eq_true_iff.mp (hr' i hi)).2
      have hmem : j-(i+1) ∈ List.range (min (n-(i+1)) (p.d+1)) :=
        List.mem_range.mpr (by omega)
      have hb' := List.all_eq_true.mp hh _ hmem
      dsimp only at hb'
      rw [Nat.add_sub_of_le hij] at hb'
      exact complex_error (above_real h hpar (hi.trans_le hn))
        (above_imag h hk hpar (hi.trans_le hn) (hj.trans_le hn)) (of_decide_eq_true hb')
    · rw [Schur.filled,ite_eq_right hband,Parity.off_band hb _ _ _ _ (lt_of_not_ge hband)]
      norm_num

theorem finite (p : Plan) (c : Params) (hc : p.f.At c p.f.G)
    (hf : (p.f.profile 1).Valid) (hb : (p.f.profile 1).Band p.d)
    (he : Parity.evenHarmonics (p.f.profile 1)) (hd : p.d % 2 = 0)
    (h : p.Checked) (hr : Ready p.f) (hw : Success p) :
    (p.f.profile 1).FiniteTests c p.J 64 p.d := by
  apply p.finite h c hc hf hb
  intro k hk hu hL
  have hw' := hw k hk hu
  rw [waveTest,ite_eq_right hL] at hw'
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hw'
  have hp := (Bool.and_eq_true_iff.mp (Plan.checked_mode h k hk hu)).2
  obtain ⟨hl,hn⟩ := of_decide_eq_true hp
  have hc' := coefficients _ c hc hr
  exact Parity.augmented_nonneg he hl hd c k (p.floor k)
    (parity_positive hc' hb hu (by decide) hn h₀) (parity_positive hc' hb hu (by decide) hn h₁)

end Transport.Proofs.Grid
end
