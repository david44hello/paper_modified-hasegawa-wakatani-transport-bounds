/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InteractionBound
import Transport.Proofs.Arithmetic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Real
namespace Transport.Proofs.Tail

lemma mass_pad {J N : ℕ} (h : J ≤ N) (n q : ℕ → ℂ) :
    modeMass N (pad J n) (pad J q) = modeMass J n q := by
  unfold modeMass
  rw [← sum_subset (range_mono h) (f := fun i => ‖pad J n i‖^2+‖pad J q i‖^2)
    (fun i _ hi => by simp [pad,mt mem_range.mpr hi])]
  exact sum_congr rfl fun i hi => by simp [pad,mem_range.mp hi]

lemma mass_pos (N : ℕ) (n q : ℕ → ℂ) : 0 ≤ modeMass N n q :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

def ratio (k : ℝ) (L : ℕ) := k / spectrum (L+1) k
def passes (P : Profile) (c : Params) (k : ℝ) (L : ℕ) :=
  P.TailTest c (spectrum (L+1) k) (ratio k L)
def margin (P : Profile) (c : Params) (k : ℝ) (L : ℕ) :=
  P.tailMargin c (spectrum (L+1) k) (ratio k L)

lemma ratio_mono {k : ℝ} (hk : 0 < k) {L i : ℕ} (hi : L ≤ i) :
    ratio k i ≤ ratio k L := by
  unfold ratio spectrum
  apply div_le_div_of_nonneg_left hk.le (by positivity)
  gcongr

lemma across (P : Profile) (c : Params) (hP : P.Valid) (k : ℝ) (hk : 0 < k) (J d : ℕ)
    (hb : P.Band d) (n q : ℕ → ℂ) :
    P.block c k J n q -
      2 * charge P (ratio k (J-d)) * √(modeMass J n q) *
        √(modeMass (J+d) (high J n) (high J q)) ≤
      P.block c k (J+d) n q - P.block c k (J+d) (high J n) (high J q) := by
  have hr : 0 ≤ ratio k (J-d) := by unfold ratio spectrum; positivity
  have hl := interaction_bound P k hP hk hr (J+d) (pad J n) (pad J q) (high J n) (high J q)
    (fun i _ => (lt_or_ge i (J-d)).imp (early_left P k hb _ n q i) (ratio_mono hk))
  have hm := interaction_bound P k hP hk hr (J+d) (high J n) (high J q) (pad J n) (pad J q)
    (fun i _ => (lt_or_ge i (J-d)).imp (early_right P k d J _ n q i) (ratio_mono hk))
  have h : J ≤ J+d := by omega
  rw [mass_pad h] at hl hm
  rw [split_block P c k h n q]
  linarith only [hl,hm]

lemma high_mass_bound (P : Profile) (c : Params) (hP : P.Valid) (k : ℝ) (hk : 0 < k)
    (L J : ℕ) (hp : passes P c k L) (n q : ℕ → ℂ) :
    margin P c k L * modeMass J (high L n) (high L q) ≤
      P.block c k J (high L n) (high L q) := by
  exact (tail_coercivity P c hP k (spectrum (L+1) k) (ratio k L) hk (by unfold spectrum; positivity)
    (by unfold ratio spectrum; positivity) hp L J n q
    (fun i hi _ => ⟨by unfold spectrum; gcongr,ratio_mono hk hi⟩)).2

private lemma absorb {D E H m X Y : ℝ} (hD : 0 < D) (h : H^2 ≤ (E-m)*D)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    m*X ≤ E*X - 2*H*√X*√Y + D*Y := by
  have hn := tail_absorption (E-m) (-H) (D*Y) (√X) (√Y) D hD
    (by rw [neg_sq]; exact (div_le_iff₀ hD).mpr h) (by rw [Real.sq_sqrt hy])
  rw [Real.sq_sqrt hx] at hn
  linarith only [hn]

lemma reduce (P : Profile) (c : Params) (hP : P.Valid) (k : ℝ) (hk : 0 < k)
    (J d L : ℕ) (hb : P.Band d) (hL : L+d ≤ J) (hp : passes P c k L)
    (m : ℝ) (hm : 0 ≤ m) (hD : 0 < margin P c k J)
    (h : charge P (ratio k (J-d)) ^ 2 ≤ (margin P c k L - m)*margin P c k J)
    (n q : ℕ → ℂ) :
    P.augmented c k L d m n q ≤ P.augmented c k J d (margin P c k J) n q := by
  have hlj : L ≤ J := by omega
  have hh (x) : high J (high L x) = high J x := by
    funext i
    by_cases hi : i < J
    · simp [high,hi]
    · simp [high,hi,show ¬ i < L by omega]
  have hc := across P c hP k hk J d hb (high L n) (high L q)
  rw [hh,hh] at hc
  have he := high_mass_bound P c hP k hk L J hp n q
  have ha := absorb hD h (mass_pos J (high L n) (high L q))
    (mass_pos (J+d) (high J n) (high J q))
  have hmass := mul_le_mul_of_nonneg_left (mass_mono hL (high L n) (high L q)) hm
  unfold Profile.augmented
  rw [block_delta P c k hb (show L+d ≤ J+d by omega)]
  linarith only [hc,he,ha,hmass]

end Transport.Proofs.Tail
end
