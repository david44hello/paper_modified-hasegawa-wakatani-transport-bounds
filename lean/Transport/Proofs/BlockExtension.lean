/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.BlockCut
public import Transport.Proofs.TailCoercive
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Finset Real
namespace Transport.Proofs
open Tail

lemma mass_mono {M N : ℕ} (h : M ≤ N) (x y : ℕ → ℂ) :
    modeMass M x y ≤ modeMass N x y :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma long_block (P : Profile) (c : Params) (hP : P.Valid)
    (k : ℝ) (hk : 0 < k) (J d : ℕ) (hband : P.Band d) (hcheck : P.LowTest c k J d)
    (N : ℕ) (h : J+d ≤ N) (n q : ℕ → ℂ) : 0 ≤ P.block c k N n q := by
  let s := spectrum (J+1) k
  have hs : 0 < s := by unfold s spectrum; positivity
  obtain ⟨ht,hl⟩ := hcheck
  have hspec (i : ℕ) (hi : J ≤ i) (_ : i < N) :
      s ≤ spectrum (i+1) k ∧ k / spectrum (i+1) k ≤ k/s := by
    have hm : s ≤ spectrum (i+1) k := by
      unfold s spectrum
      gcongr
    exact ⟨hm,div_le_div_of_nonneg_left hk.le hs hm⟩
  obtain ⟨hp,hb⟩ := tail_coercivity P c hP k s (k/s) hk hs (by positivity) ht J N n q hspec
  have hm := mul_le_mul_of_nonneg_left (mass_mono h (high J n) (high J q)) hp.le
  have ha := hl n q
  rw [Profile.augmented,block_delta P c k hband h] at ha
  change 0 ≤ P.block c k N n q - P.block c k N (high J n) (high J q) +
    P.tailMargin c s (k/s)*modeMass (J+d) (high J n) (high J q) at ha
  linarith only [ha,hm,hb]

theorem radial_extension (P : Profile) (c : Params) (hP : P.Valid)
    (k : ℝ) (hk : 0 < k) (J d : ℕ) (hband : P.Band d) (hcheck : P.LowTest c k J d)
    (N : ℕ) (n q : ℕ → ℂ) : 0 ≤ P.block c k N n q := by
  rcases le_total (J+d) N with h | h
  · exact long_block P c hP k hk J d hband hcheck N h n q
  · rw [← block_pad P c k h n q]
    exact long_block P c hP k hk J d hband hcheck _ le_rfl _ _

lemma wave_integer (c : Params) (hL : c.Ly = 2*π) (m : ℕ) : wave c m = m := by
  rw [wave,hL,mul_comm (2*π),mul_div_cancel_right₀ _ (by positivity)]

private lemma all_high (x : ℕ → ℂ) : high 0 x = x := by funext i; simp [high]

private lemma outer_spectrum (K m : ℕ) (hm : K < m) (i : ℕ) :
    spectrum 1 (↑(K+1)) ≤ spectrum (i+1) m ∧
    (m:ℝ) / spectrum (i+1) m ≤ 1/(↑(K+1)) := by
  have hkm : (↑(K+1) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  have hmp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hkm
  constructor
  · unfold spectrum
    gcongr
    omega
  · rw [div_le_div_iff₀ (by unfold spectrum; positivity) (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_left hkm hmp.le).trans ?_
    rw [← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem poloidal_extension (P : Profile) (c : Params) (hP : P.Valid) (hL : c.Ly = 2*π)
    (J K d : ℕ) (hcheck : P.FiniteTests c J K d) : P.BlocksPositive c := by
  obtain ⟨hband,ht,hl⟩ := hcheck
  intro m hm N n q
  rw [wave_integer c hL]
  have hk : 0 < (m:ℝ) := by exact_mod_cast hm
  by_cases h : m ≤ K
  · exact radial_extension P c hP m hk J d hband (hl m hm h) N n q
  · obtain ⟨hp,hb⟩ := tail_coercivity P c hP m (spectrum 1 (↑(K+1))) (1/(↑(K+1)))
      hk (by unfold spectrum; positivity) (by positivity) ht 0 N n q
      (fun i _ _ => outer_spectrum K m (lt_of_not_ge h) i)
    rw [all_high,all_high] at hb
    exact (mul_nonneg hp.le (sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hb

end Transport.Proofs
end
