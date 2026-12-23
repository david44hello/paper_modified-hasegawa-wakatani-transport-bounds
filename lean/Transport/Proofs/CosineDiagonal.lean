/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.WeightCertificates
public import Transport.Proofs.CosineWeights
public import Transport.Proofs.WeightEnvelope
public import Transport.Proofs.WeightTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory
open Weight Weighted Finset

namespace Weighted
lemma H_lt (c : Params) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) : H c s < H c t := by
  have hD := c.diff_pos
  have ht' := hs.trans_lt ht
  unfold H
  apply add_lt_add_right
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos hD (sub_pos.mpr ht)) (show 0 < t+s+t*s by positivity)]

lemma fraction_strict (j : ℕ) (hj : 2 ≤ j) :
    (10+π^2)^2/(36*(1+π^2)) < 51/50 ∧
      (1+π^2)/(1+((j:ℝ)*π)^2) < 10/(1+9*(j:ℝ)^2) := by
  obtain ⟨h1,h2⟩ := pi_limits
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h1,h2,mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos (sub_pos.mpr h1)
      (show 0 < (j:ℝ)^2-1 by nlinarith only [hj'])]

end Weighted

theorem weight_decreasing (c : Params) (ha : 0 < c.α) (k l : ℝ) (hk : 4 ≤ k) (hl : k < l) :
    l^2/(1+π^2+l^2)^2 < k^2/(1+π^2+k^2)^2 ∧
    Weight.H c (π^2+k^2) < Weight.H c (π^2+l^2) ∧
    Weight.d c 1 l < Weight.d c 1 k := by
  have hk0 : 0 < k := by linarith
  have hl0 := hk0.trans hl
  have h : l/(1+π^2+l^2) < k/(1+π^2+k^2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos (sub_pos.mpr hl) (show 0 < k*l-(1+π^2) by
      nlinarith only [hk,hl,pi_limits.2])]
  have h1 := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [div_pow,div_pow] at h1
  have h2 : Weight.H c (π^2+k^2) < Weight.H c (π^2+l^2) :=
    H_lt c (by positivity) (by gcongr)
  refine ⟨h1,h2,?_⟩
  have hh := ha.trans_le (H_ge c (show 0 ≤ π^2+k^2 by positivity))
  simp only [Weight.d,spectrum,Nat.cast_one,one_mul,← add_assoc,← div_div]
  exact (div_lt_div_of_pos_right h1 (hh.trans h2)).trans_le
    (div_le_div_of_nonneg_left (by positivity) hh h2.le)

theorem higher_radial (c : Params) (ha : 0 < c.α) (j : ℕ) (hj : 2 ≤ j) (k : ℝ) (_hk : 1 ≤ k) :
    Weight.H c (spectrum 1 3)/Weight.H c (spectrum j k) < 1 ∧
    (10+π^2)^2/(36*(1+π^2)) = 1+(π^2-8)^2/(36*(1+π^2)) ∧
    (10+π^2)^2/(36*(1+π^2)) < 51/50 ∧
    (1+π^2)/(1+((j:ℝ)*π)^2) < 10/(1+9*(j:ℝ)^2) ∧
    Weight.d c j k / Weight.B c ≤ (10+π^2)^2/(36*(1+((j:ℝ)*π)^2)) ∧
    Weight.d c j k / Weight.B c < Weight.envelope j := by
  let x := ((j:ℝ)*π)^2
  have hx : 0 ≤ x := sq_nonneg _
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have h1 : π^2+3^2 < x+k^2 := by
    have h' : (2*π)^2 ≤ x := by unfold x; gcongr
    nlinarith only [h',sq_nonneg k,pi_limits.1]
  have h2 := H_lt c (by positivity) h1
  have h3 := ha.trans_le (H_ge c (show 0 ≤ π^2+3^2 by positivity))
  have h4 : 0 < (10+π^2)^2/(36*(1+x)) := by positivity
  have h5 : Weight.d c j k/Weight.B c ≤ (10+π^2)^2/(36*(1+x)) := by
    rw [div_le_iff₀ (weight_maximum c ha).1]
    refine (upper_d c ha x k hx).trans ?_
    calc
      _ ≤ 1/(4*(1+x)*H c (π^2+3^2)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left h2.le (by positivity))
      _ = (10+π^2)^2/(36*(1+x)) * d c 1 3 := by
        simp only [d,spectrum,Nat.cast_one,one_mul]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (first3 c) h4.le
  obtain ⟨h6,h7⟩ := fraction_strict j hj
  refine ⟨?_,by field_simp; ring,h6,h7,h5,h5.trans_lt ?_⟩
  · simp only [spectrum,Nat.cast_one,one_mul]
    exact (div_lt_one (h3.trans h2)).mpr h2
  · rw [Weight.envelope,ite_eq_right (by omega)]
    have hc : (10+π^2)^2/(36*(1+x)) =
        (10+π^2)^2/(36*(1+π^2))*((1+π^2)/(1+x)) := by field_simp
    rw [hc]
    exact (mul_lt_mul_of_pos_right h6 (by positivity : 0 < (1+π^2)/(1+x))).trans
      ((mul_lt_mul_of_pos_left h7 (by norm_num : (0:ℝ) < 51/50)).trans_eq (by field_simp; ring))

end Transport.Proofs
end
