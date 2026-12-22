/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridPositive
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


namespace Grid
open RationalTest Finset

private lemma pay_extra {a : ℤ} {x : ℝ} (h : Near a x 17805) (ha : fee ≤ a)
    {n : ℕ} (hn : n ≤ 80) : ((a-fee).toNat:ℝ) + 2*(n:ℝ)*50000 ≤ S*(x-1/S) := by
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr ha),Int.cast_sub]
  have h₁ : (n:ℝ) ≤ 80 := by exact_mod_cast hn
  have h₂ := (abs_le.mp h).2
  norm_num [fee]
  rw [mul_sub,mul_inv_cancel₀ positive.ne']
  linarith only [h₁,h₂]

lemma parity_reserve {p : Plan} {P : Profile} {c : Params} (h : Coefficients p.f P c)
    (hb : P.Band p.d) {k par : ℕ} (hk : k ≤ 64) (hpar : par < 2)
    (hn : p.cut k + p.d ≤ 80) (hp : parityTest p k par = true) (v : ℕ → ℂ) :
    0 ≤ Schur.upper (p.cut k+p.d) (fun i => Parity.diag P c k (p.cut k) (p.floor k) par i - 1/S)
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
    exact pay_extra (diagonal_near h k hpar (hi.trans_le hn)) ha hn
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

lemma restore (n : ℕ) (A : ℕ → ℝ) (B : ℕ → ℕ → ℂ) (v : ℕ → ℂ)
    (h : 0 ≤ Schur.upper n (fun i => A i - 1/S) B v)
    (hv : ∃ i < n, v i ≠ 0) : 0 < Schur.upper n A B v := by
  obtain ⟨i,hi,hx⟩ := hv
  have hp := positive
  have hsum : 0 < ∑ j ∈ range n, (1/S)*‖v j‖^2 :=
    sum_pos' (fun _ _ => by positivity)
      ⟨i,mem_range.mpr hi,mul_pos (one_div_pos.mpr hp) (sq_pos_of_pos (norm_pos_iff.mpr hx))⟩
  unfold Schur.upper at h ⊢
  simp only [sub_mul,sum_add_distrib,sum_sub_distrib] at h ⊢
  linarith only [h,hsum]

theorem strict_cut (p : Plan) (c : Params) (hc : p.f.At c p.f.G)
    (hb : (p.f.profile 1).Band p.d) (he : Parity.evenHarmonics (p.f.profile 1))
    (hd : p.d % 2 = 0) (k : ℕ) (hu : k ≤ 64)
    (hr : Ready p.f) (hw : waveTest p k = true) (ha : p.atMode k = true)
    (n q : ℕ → ℂ) (hz : ∃ i < p.cut k, n i ≠ 0 ∨ q i ≠ 0) :
    0 < (p.f.profile 1).augmented c k (p.cut k) p.d (p.floor k) n q := by
  obtain ⟨i,hi,hx⟩ := hz
  rw [waveTest,ite_eq_right (by omega)] at hw
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨hl,hn⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ha).2
  have h := coefficients _ c hc hr
  have hne (r : ℕ) (hpar : i%2 = r) :
      ∃ j < p.cut k + p.d, Parity.component r n q j ≠ 0 := by
    have e : 2*(i/2)+r = i := by omega
    have ec : p.cut k % 2 = 0 := hl
    rcases hx with hx|hx
    · exact ⟨2*(i/2),by omega,by rw [Parity.density_at,e]; exact hx⟩
    · exact ⟨2*(i/2)+1,by omega,by rw [Parity.pv_at,e]; exact hx⟩
  rw [Parity.decomposition he hl hd]
  by_cases hpar : i%2 = 0
  · exact add_pos_of_pos_of_nonneg
      (restore _ _ _ _ (parity_reserve h hb hu (by decide) hn h₀ _) (hne 0 hpar))
      (parity_positive h hb hu (by decide) hn h₁ _)
  · exact add_pos_of_nonneg_of_pos (parity_positive h hb hu (by decide) hn h₀ _)
      (restore _ _ _ _ (parity_reserve h hb hu (by decide) hn h₁ _) (hne 1 (by omega)))

end Grid

end Transport.Proofs
end
