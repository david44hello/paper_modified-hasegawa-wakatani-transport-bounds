/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.WeightedBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open Weight

namespace Weighted

lemma pi_limits : 9 < π^2 ∧ π^2 < 10 := by
  exact ⟨by nlinarith [Real.pi_gt_d2],by nlinarith [Real.pi_lt_d2,Real.pi_pos]⟩

lemma H_ge (c : Params) {s : ℝ} (hs : 0 ≤ s) : c.α ≤ H c s := by
  have hd := c.diff_pos
  exact le_add_of_nonneg_right (by positivity)

lemma H_mono (c : Params) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) : H c s ≤ H c t := by
  have hD := c.diff_pos
  have ht' := hs.trans ht
  unfold H
  gcongr 1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg hD.le (sub_nonneg.mpr ht))
    (show 0 ≤ t+s+t*s by positivity)]

lemma upper_d (c : Params) (ha : 0 < c.α) (x k : ℝ) (hx : 0 ≤ x) :
    k^2 / ((1+(x+k^2))^2*H c (x+k^2)) ≤ 1/(4*(1+x)*H c (x+k^2)) := by
  have hp := ha.trans_le (H_ge c (show 0 ≤ x+k^2 by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg hp.le (sq_nonneg (1+x-k^2))]

lemma upper_first (c : Params) (ha : 0 < c.α) (k : ℝ) :
    d c 1 k ≤ 1/(4*(1+π^2)*c.α) := by
  simp only [d,spectrum,Nat.cast_one,one_mul]
  refine (upper_d c ha _ _ (sq_nonneg _)).trans ?_
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left (H_ge c (by positivity)) (by positivity)

lemma four (c : Params) (ha : 0 < c.α) {k : ℝ} (hk : 4 ≤ k) :
    d c 1 k ≤ d c 1 4 := by
  have hs : π^2+4^2 ≤ π^2+k^2 := by gcongr
  have hh := H_mono c (by positivity) hs
  have hp := ha.trans_le (H_ge c (show 0 ≤ π^2+4^2 by positivity))
  have he : k/(1+(π^2+k^2)) ≤ 4/(1+(π^2+4^2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 4*k-(1+π^2) by
      linarith only [hk,pi_limits.2])]
  have hk' : 0 ≤ k := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  simp only [div_pow] at hsq
  simp only [d,spectrum,Nat.cast_one,one_mul]
  simpa only [div_div] using div_le_div₀ (by positivity) hsq hp hh

lemma max_mem {s : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : max x y ∈ s := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma first3 (c : Params) : d c 1 3 ≤ B c :=
  le_trans (le_max_left _ _) (le_max_right _ _)

end Weighted
open Weighted

theorem weight_maximum (c : Params) (ha : 0 < c.α) :
    0 < Weight.B c ∧
    IsGreatest ((fun k : ℕ => Weight.d c 1 k) '' Ici 1) (Weight.B c) ∧
    Weight.B c ≤ 1/(4*(1+π^2)*c.α) := by
  refine ⟨lt_of_lt_of_le ?_ (first3 c),⟨?_,?_⟩,?_⟩
  · have hs : 0 ≤ spectrum 1 3 := by unfold spectrum; positivity
    have hp := ha.trans_le (H_ge c hs)
    unfold d
    dsimp only
    positivity
  · have h (m : ℕ) (hm : 1 ≤ m) : d c 1 m ∈ (fun k : ℕ => d c 1 k) '' Ici 1 :=
      ⟨m,hm,rfl⟩
    simpa only [Nat.cast_one,Nat.cast_ofNat,B] using max_mem
      (max_mem (h 1 le_rfl) (h 2 (by decide))) (max_mem (h 3 (by decide)) (h 4 (by decide)))
  · rintro _ ⟨k,hk,rfl⟩
    have h1 : 1 ≤ k := hk
    change d c 1 k ≤ B c
    by_cases h : 4 ≤ k
    · exact (four c ha (by exact_mod_cast h)).trans ((le_max_right _ _).trans (le_max_right _ _))
    interval_cases k
    · rw [Nat.cast_one]; exact (le_max_left _ _).trans (le_max_left _ _)
    · rw [Nat.cast_ofNat]; exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [Nat.cast_ofNat]; exact first3 c
  · exact max_le (max_le (upper_first c ha _) (upper_first c ha _))
      (max_le (upper_first c ha _) (upper_first c ha _))

private lemma higher_bound (j : ℕ) (hj : 2 ≤ j) :
    (10+π^2)^2 / (36*(1+((j:ℝ)*π)^2)) ≤ Weight.envelope j := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨hl,hu⟩ := pi_limits
  have he : (10+π^2)^2 ≤ (51/50)*36*(1+π^2) := by
    linarith only [hl,hu,mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hu.le)]
  have hf : (1+π^2)*(1+9*(j:ℝ)^2) ≤ 10*(1+((j:ℝ)*π)^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl.le)
      (show 0 ≤ (j:ℝ)^2-1 by nlinarith only [hj'])]
  rw [Weight.envelope,ite_eq_right (show j ≠ 1 by omega)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he
    (show (0:ℝ) ≤ 1+9*(j:ℝ)^2 by positivity),hf]

theorem weight_envelope (c : Params) (ha : 0 < c.α)
    (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Weight.d c j k / Weight.B c ≤ Weight.envelope j := by
  obtain ⟨hp,⟨_,hmax⟩,_⟩ := weight_maximum c ha
  rcases hj.eq_or_lt with he|h
  · subst j
    rw [Weight.envelope,ite_eq_left rfl,div_le_one hp]
    exact hmax ⟨k,hk,rfl⟩
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let x := ((j:ℝ)*π)^2
  have hx : 0 ≤ x := sq_nonneg _
  have h₁ : π^2+3^2 ≤ x+(k:ℝ)^2 := by
    have h' : (2*π)^2 ≤ x := by unfold x; gcongr
    nlinarith only [h',hk',pi_limits.1]
  have h₂ := H_mono c (by positivity) h₁
  have h₃ := ha.trans_le (H_ge c (show 0 ≤ π^2+3^2 by positivity))
  have h₄ : 0 < (10+π^2)^2 / (36*(1+x)) := by positivity
  refine le_trans ?_ (higher_bound j h)
  rw [div_le_iff₀ hp]
  refine (upper_d c ha x k hx).trans ?_
  calc
    _ ≤ 1/(4*(1+x)*H c (π^2+3^2)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = ((10+π^2)^2 / (36*(1+x))) * d c 1 3 := by
      simp only [d,spectrum,Nat.cast_one,one_mul]
      rw [show 1+(π^2+3^2) = 10+π^2 by ring]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (first3 c) h₄.le

end Transport.Proofs
end
