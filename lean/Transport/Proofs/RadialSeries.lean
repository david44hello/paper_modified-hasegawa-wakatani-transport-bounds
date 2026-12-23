/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Reflection
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport.Proofs.Channel

variable {f : ℝ → ℂ} {σ : ℂ}

lemma pair_series {E : Type*} [NormedAddCommGroup E] {F : ℤ → E} {s : E} (h : HasSum F s) :
    HasSum (fun i : ℕ => F ((i:ℤ)+1) + F (-((i:ℤ)+1))) (s-F 0) := by
  have hh := (hasSum_nat_add_iff' 1).mpr h.nat_add_neg
  rw [Finset.sum_range_one, Nat.cast_zero, neg_zero,
    show s + F 0 - (F 0 + F 0) = s-F 0 by abel] at hh
  simpa only [Nat.cast_add,Nat.cast_one] using hh

lemma reflect_neg (hσ : σ*σ = 1) (h0 : σ*f 0 = f 0) (x : ℝ) :
    reflect σ f (-x) = σ*reflect σ f x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [reflect,h,not_lt_of_ge (neg_pos.mpr h).le, ← mul_assoc,hσ]
  · simp [h,reflect,h0]
  · simp [reflect,h.not_gt,neg_lt_zero.mpr h]

lemma reflectCoef_neg (hσ : σ*σ = 1) (h0 : σ*f 0 = f 0) (n : ℤ) :
    reflectCoef σ f (-n) = σ * reflectCoef σ f n := by
  let T : ℝ := 1-(-1)
  let F (x : ℝ) := fourier n (x : AddCircle T) * reflect σ f x
  have he : (∫ x in (-1:ℝ)..1, F x) = ∫ x in (-1:ℝ)..1, F (-x) := by
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  have hw (x : ℝ) : fourier n ((-x : ℝ) : AddCircle T) = fourier (-n) (x : AddCircle T) := by
    rw [fourier_coe_apply,fourier_coe_apply]
    push_cast
    congr 1
    ring
  unfold reflectCoef
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,neg_neg]
  simp only [Complex.real_smul,smul_eq_mul]
  change ((1/T : ℝ):ℂ) * (∫ x in (-1:ℝ)..1, F x) = _
  rw [he]
  have hh (x : ℝ) : F (-x) = σ*(fourier (-n) (x : AddCircle T)*reflect σ f x) := by
    unfold F
    rw [hw,reflect_neg hσ h0]
    ring
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul]
  exact mul_left_comm _ _ _

def mass (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, ‖f x‖^2

lemma mass_nonneg (f : ℝ → ℂ) : 0 ≤ mass f :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

lemma reflect_parseval (hf : ContinuousOn f (Icc 0 1)) (hσ : σ*σ = 1) (hn : ‖σ‖ = 1)
    (h0 : σ*f 0 = f 0) :
    HasSum (fun i : ℕ => 2*‖reflectCoef σ f ((i:ℤ)+1)‖^2)
      (mass f - ‖reflectCoef σ f 0‖^2) := by
  have hc := reflect_cont hf h0
  have hp : HasSum (fun n : ℤ => ‖reflectCoef σ f n‖^2) (mass f) := by
    have h := parseval (neg_lt_self zero_lt_one) hc
    have hl : IntervalIntegrable (fun x => ‖reflect σ f x‖^2) volume (-1) 0 :=
      ((hc.norm.pow 2).mono (Icc_subset_Icc_right zero_le_one)).intervalIntegrable_of_Icc
        (by norm_num)
    have hr : IntervalIntegrable (fun x => ‖reflect σ f x‖^2) volume 0 1 :=
      ((hc.norm.pow 2).mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
        zero_le_one
    have eq : (∫ x in (-1:ℝ)..0, ‖reflect σ f x‖^2) =
        ∫ x in (0:ℝ)..1, ‖reflect σ f x‖^2 := by
      have he := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := (1:ℝ))
        (fun x => ‖reflect σ f x‖^2)
      simp only [neg_zero,reflect_neg hσ h0,norm_mul,hn,one_mul] at he
      exact he.symm
    have ep : (∫ x in (0:ℝ)..1, ‖reflect σ f x‖^2) = mass f := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      simp [reflect,hx.1.not_gt]
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, eq, ep,
      show ((1:ℝ)- -1)⁻¹*(mass f+mass f) = mass f by ring] at h
    exact h
  have h := pair_series hp
  simp_rw [reflectCoef_neg hσ h0, norm_mul,hn,one_mul, ← two_mul] at h
  exact h

lemma odd_zero (h0 : f 0 = 0) : reflectCoef (-1) f 0 = 0 := by
  have h := reflectCoef_neg (f := f) (σ := -1) (by norm_num) (by simp [h0]) 0
  rw [neg_zero, neg_one_mul] at h
  linear_combination h / 2

end Transport.Proofs.Channel
