/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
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
namespace Hyperbolic
open StrainTransform
open scoped ComplexConjugate

variable {k z ω v x : ℝ} {n : ℕ}

/-- The additional decay at each lattice point comes from cosh v ≥ 1. -/
lemma sample_decay (hk : 0 < k) (hn : n ≤ 2) (l : ℕ) (hl : 1 ≤ l) :
    K n (k * (2*l)) ≤ exp (-k)^l * K n k := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hp : (0:ℝ) < l := by linarith
  unfold K
  rw [← integral_const_mul]
  apply integral_mono (bessel_int hn (by positivity)) ((bessel_int hn hk).const_mul _)
  intro v
  simp only [integrand, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (cosh_pos _).le
  apply Real.exp_le_exp.mpr
  have hc := Real.one_le_cosh v
  have h : (l:ℝ) + cosh v ≤ 2*l*cosh v := by
    nlinarith [mul_le_mul_of_nonneg_left hc hp.le,
      mul_le_mul_of_nonneg_right hl' (cosh_pos v).le]
  linarith only [mul_le_mul_of_nonneg_left h hk.le]

lemma sample_power (hk : 0 < k) (hn : n ≤ 2) (p : ℕ) :
    Summable (fun i : ℕ => (k*(2*↑(i+1)))^p * K n (k*(2*↑(i+1)))) := by
  have hr : ‖exp (-k)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hs := (summable_pow_mul_geometric_of_norm_lt_one p hr).mul_left
    ((k*2)^p * K n k)
  refine Summable.of_nonneg_of_le ?_ ?_ ((summable_nat_add_iff 1).mpr hs)
  · intro i
    exact mul_nonneg (by positivity)
      (strain_bessel_integral n hn _ (by positivity)).2.le
  · intro i
    refine (mul_le_mul_of_nonneg_left (sample_decay hk hn (i+1) (Nat.succ_pos i))
      (pow_nonneg (by positivity : 0 ≤ k*(2*↑(i+1))) p)).trans_eq ?_
    rw [← mul_assoc k, mul_pow]
    ring

lemma samples_summable (hk : 0 < k) :
    Summable (fun i : ℕ => transform (profile k) (2*↑(i+1))) := by
  have h₁ := sample_power hk (show 1 ≤ 2 by decide) 1
  have h₀ := sample_power hk (Nat.zero_le 2) 2
  apply (Complex.summable_ofReal.mpr ((h₁.sub h₀).mul_left ((2:ℝ)/3))).congr
  intro i
  rw [strain_transform_profile k _ hk (by positivity), abs_of_pos (by positivity)]
  congr 1
  ring

end Hyperbolic
open Hyperbolic StrainTransform

theorem strain_sample_sign (k : ℝ) (hk : 1 ≤ k) (l : ℕ) (hl : 1 ≤ l) :
    (StrainTransform.transform (StrainTransform.profile k) (2*l)).re < 0 := by
  have hp : 0 < k := by linarith
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlp : (0:ℝ) < l := by linarith
  have hz : 3/2 < k*|2*(l:ℝ)| := by
    rw [abs_of_pos (by positivity)]
    nlinarith
  have hz' : 0 < k*|2*(l:ℝ)| := by positivity
  rw [strain_transform_profile k _ hp (by positivity), Complex.ofReal_re]
  exact mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr ((strain_bessel_sign _ hz').2.2.2 hz))

end Transport.Proofs
end
