/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetCosine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

variable {f g : ℝ → ℂ}

lemma test_derivatives (i : ℕ) (x : ℝ) :
    HasDerivAt (sineTest i) ((frequency i:ℂ)*cosineTest i x) x ∧
    HasDerivAt (cosineTest i) (-(frequency i:ℂ)*sineTest i x) x := by
  have h := (hasDerivAt_id' x).const_mul (frequency i)
  constructor
  · convert! (h.sin.const_mul (√2)).ofReal_comp using 1
    unfold cosineTest
    push_cast
    ring
  · convert! (h.cos.const_mul (√2)).ofReal_comp using 1
    unfold sineTest
    push_cast
    ring

lemma sine_zero (i : ℕ) : sineTest i 0 = 0 ∧ sineTest i 1 = 0 := by
  simp only [sineTest,frequency,mul_one,mul_zero,Real.sin_zero,Real.sin_nat_mul_pi,
    Complex.ofReal_zero,and_self]

lemma cosine_derivative (h : WeakStep f g) (h0 : f 0 = 0) (h1 : f 1 = 0) (i : ℕ) :
    cosineCoeff g i = (frequency i:ℂ) * sineCoeff f i := by
  have hs : Continuous (sineTest i) := by unfold sineTest; fun_prop
  have hc : Continuous (cosineTest i) := by unfold cosineTest; fun_prop
  have he := h.2.2.2 (cosineTest i) (fun x => -(frequency i:ℂ)*sineTest i x)
    hc.continuousOn (hs.const_mul _).continuousOn (fun x _ => (test_derivatives i x).2)
  simp only [h0,h1,zero_mul,sub_zero,zero_sub,mul_left_comm (f _) (-(frequency i:ℂ)),
    intervalIntegral.integral_const_mul] at he
  rw [neg_mul,neg_inj] at he
  exact he.symm

lemma sine_derivative (h : WeakStep f g) (i : ℕ) :
    sineCoeff g i = -(frequency i:ℂ) * cosineCoeff f i := by
  have hs : Continuous (sineTest i) := by unfold sineTest; fun_prop
  have hc : Continuous (cosineTest i) := by unfold cosineTest; fun_prop
  have he := h.2.2.2 (sineTest i) (fun x => (frequency i:ℂ)*cosineTest i x)
    hs.continuousOn (hc.const_mul _).continuousOn (fun x _ => (test_derivatives i x).1)
  simp only [(sine_zero i).1,(sine_zero i).2,mul_zero,sub_zero,zero_sub,
    mul_left_comm (f _) (frequency i:ℂ),intervalIntegral.integral_const_mul] at he
  rw [neg_mul]
  have ht := congrArg Neg.neg he
  simp only [neg_neg] at ht
  exact ht.symm

lemma frequency_le (k : ℝ) (i : ℕ) :
    spectrum (i+1) k ≤ (1+k^2)*frequency i^2 := by
  have h : 1 ≤ frequency i := one_le_mul_of_one_le_of_one_le
    (by simp : (1:ℝ) ≤ ↑(i+1)) (by linarith [Real.pi_gt_three])
  change frequency i ^ 2 + k^2 ≤ _
  linarith only [le_mul_of_one_le_right (sq_nonneg k) (one_le_pow₀ h (n := 2))]

lemma first_moment (h : WeakStep f g) (h0 : f 0 = 0) (h1 : f 1 = 0) (k : ℝ) :
    Summable (fun i => spectrum (i+1) k * ‖sineCoeff f i‖^2) := by
  have hs := cosine_sum h.2.1 h.2.2.1
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg
    (spectral_pos (by omega : 1 ≤ i+1) k).le (sq_nonneg _)) (fun i => ?_) (hs.mul_left (1+k^2))
  rw [cosine_derivative h h0 h1,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (frequency_le k i) (sq_nonneg _)

lemma third_moment {f₁ f₂ f₃ : ℝ → ℂ} (h : WeakStep f f₁) (hd : WeakStep f₁ f₂)
    (he : WeakStep f₂ f₃) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (h20 : f₂ 0 = 0) (h21 : f₂ 1 = 0) (k : ℝ) :
    Summable (fun i => spectrum (i+1) k ^ 3 * ‖sineCoeff f i‖^2) := by
  have hs := cosine_sum he.2.1 he.2.2.1
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg
    (pow_nonneg (spectral_pos (by omega : 1 ≤ i+1) k).le _) (sq_nonneg _))
    (fun i => ?_) (hs.mul_left ((1+k^2)^3))
  rw [cosine_derivative he h20 h21,sine_derivative hd,cosine_derivative h h0 h1]
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (spectral_pos (by omega : 1 ≤ i+1) k).le
    (frequency_le k i) 3) (sq_nonneg ‖sineCoeff f i‖)).trans_eq (by ring)

end Near
open Near

theorem onset_sine_domain (k : ℝ) (θ Φ : ℝ → ℂ) (hw : Onset.StressFree θ Φ) :
    Onset.Domain k (Onset.sineCoeff θ) (Onset.sineCoeff Φ) := by
  obtain ⟨h0,h1,hp,hq,θ₁,Φ₁,Φ₂,Φ₃,hn,hφ,hφ',hφ'',h20,h21⟩ := hw
  exact ⟨first_moment hn h0 h1 k,third_moment hφ hφ' hφ'' hp hq h20 h21 k⟩

end Transport.Proofs
