/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real
namespace Transport.Proofs.Grid
open RationalTest

/-- A coarse uniform error bound in scaled units suffices. Keeping the
radial factor in the spectral error gives a much better reciprocal bound. -/
structure Encloses (s : ℤ) (r : ℝ) : Prop where
  pos : 0 < s
  lower : 1 ≤ (s:ℝ)/S
  upper : (s:ℝ)/S ≤ r
  close : S*(r-(s:ℝ)/S) ≤ 6400
  relative : S*(r-(s:ℝ)/S) ≤ ((s:ℝ)/S)^2

lemma eigen_value (k i : ℕ) : (eigen k i:ℝ)/S = (lo k i:ℝ) := by
  unfold eigen lo S scale
  push_cast
  ring

lemma encloses (k i : ℕ) (hi : i < 80) : Encloses (eigen k i) (spectrum (i+1) k) := by
  have hS := positive
  have h₁ : 1 ≤ ((i:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have h₂ : ((i:ℝ)+1)^2 ≤ 6400 := by
    have h : (i:ℝ)+1 ≤ 80 := by exact_mod_cast hi
    exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)
  have hl : ((i:ℝ)+1)^2 ≤ (lo k i:ℝ) := by
    unfold lo
    push_cast
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity) (by norm_num)) (sq_nonneg _)
  have hu : S*(spectrum (i+1) k - (lo k i:ℝ)) ≤ ((i:ℝ)+1)^2 := by
    refine (mul_le_mul_of_nonneg_left (sub_le_sub (limits k i).2 le_rfl) hS.le).trans_eq ?_
    unfold S RationalTest.hi lo scale
    push_cast
    ring
  refine ⟨by unfold eigen scale; positivity,?_,?_,?_,?_⟩
  all_goals rw [eigen_value]
  · exact h₁.trans hl
  · exact (limits k i).1
  · exact hu.trans h₂
  · exact hu.trans (hl.trans (le_self_pow₀ (h₁.trans hl) (by decide)))

lemma Encloses.inv {s : ℤ} {r : ℝ} (h : Encloses s r) :
    |S * (((s:ℝ)/S)⁻¹ - r⁻¹)| ≤ 1 := by
  have hS := positive
  let a := (s:ℝ)/S
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one h.lower
  have hr := ha.trans_le h.upper
  have hdiff : a⁻¹ - r⁻¹ = (r-a)/(a*r) := by field_simp
  change |S*(a⁻¹-r⁻¹)| ≤ 1
  rw [hdiff,abs_of_nonneg (mul_nonneg hS.le
    (div_nonneg (sub_nonneg.mpr h.upper) (mul_pos ha hr).le)),
    ← mul_div_assoc,div_le_iff₀ (mul_pos ha hr),one_mul]
  exact h.relative.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h.upper ha.le)

lemma Encloses.invSq {s : ℤ} {r : ℝ} (h : Encloses s r) :
    |S * ((((s:ℝ)/S)⁻¹)^2 - (r⁻¹)^2)| ≤ 2 := by
  have hs : 0 < (s:ℝ)/S := lt_of_lt_of_le zero_lt_one h.lower
  have hr := hs.trans_le h.upper
  have he (x y : ℝ) : S*(x^2-y^2) = (x+y)*(S*(x-y)) := by ring
  rw [he,abs_mul]
  have hh : |((s:ℝ)/S)⁻¹ + r⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [inv_le_one_of_one_le₀ h.lower,inv_le_one_of_one_le₀ (h.lower.trans h.upper)]
  simpa only [mul_one] using
    mul_le_mul hh h.inv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)

end Transport.Proofs.Grid
end
