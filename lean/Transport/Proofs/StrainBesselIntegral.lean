/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainGaussian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FunProp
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
open Function

variable {k z ω v x t : ℝ} {n : ℕ}

/-- Folding the line at zero. The reflected half differs at most by its endpoint. -/
lemma fold_line {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ v, f v) = ∫ v in Ioi (0:ℝ), f v + f (-v) := by
  have hn : IntegrableOn (fun v => f (-v)) (Ioi (0:ℝ)) :=
    hf.comp_neg.integrableOn
  rw [integral_add hf.integrableOn hn, integral_comp_neg_Ioi, neg_zero]
  simpa only [compl_Ioi] using (integral_add_compl measurableSet_Ioi hf
    (s := Ioi (0:ℝ))).symm

/-- Substitution by a positive multiple of the exponential and folding. -/
private lemma fold_scaled_exp {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi (0:ℝ))) :
    (∫ t in Ioi (0:ℝ), f t) =
      a * ∫ v in Ioi (0:ℝ), exp v * f (a*exp v) + exp (-v) * f (a*exp (-v)) := by
  have h := integral_comp_mul_left_Ioi' f 0 ha
  rw [mul_zero, smul_eq_mul] at h
  have hh := integrableOn_Ioi_comp_mul_left_iff f 0 ha
  rw [mul_zero] at hh
  have hg := (integrable_comp_exp (fun t => f (a*t))).mpr (hh.mpr hi)
  rw [← h, ← integral_comp_exp (fun t => f (a*t)), fold_line hg]
  simp only [smul_eq_mul]

private lemma phase (hk : 0 < k) (hω : ω ≠ 0) (v : ℝ) :
    -(k^2) * (|ω|/(2*k) * exp v) - ω^2 / (4 * (|ω|/(2*k) * exp v)) =
      -(k*|ω|) * cosh v := by
  rw [Real.cosh_eq, Real.exp_neg, ← sq_abs ω]
  have hω' := abs_pos.mpr hω
  field_simp
  ring

private lemma tilted (hk : 0 < k) (hω : ω ≠ 0) (n : ℕ) (v : ℝ) :
    exp v * damped n k ω (|ω|/(2*k)*exp v) =
      (|ω|/(2*k))^n * exp (-(k*|ω|)*cosh v) * exp (↑(n+1)*v) := by
  rw [damped, phase hk hω, Real.exp_nat_mul, pow_succ, mul_pow]
  ring

lemma damped_bessel (hk : 0 < k) (hω : ω ≠ 0) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), damped n k ω t) = 2*(|ω|/(2*k))^(n+1)*K (n+1) (k*|ω|) := by
  have ha : 0 < |ω|/(2*k) := by positivity
  have pair (v : ℝ) :
      exp v * damped n k ω (|ω|/(2*k)*exp v) +
      exp (-v) * damped n k ω (|ω|/(2*k)*exp (-v)) =
      (2*(|ω|/(2*k))^n) * integrand (n+1) (k*|ω|) v := by
    rw [tilted hk hω, tilted hk hω, Real.cosh_neg, mul_neg, integrand,
      Real.cosh_eq (↑(n+1)*v)]
    ring
  rw [fold_scaled_exp ha (damped_int hk n ω)]
  simp_rw [pair]
  rw [integral_const_mul, K, pow_succ]
  ring

lemma damped_zero (hk : 0 < k) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), damped n k 0 t) = ↑(Nat.factorial n) / (k^2)^(n+1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (q := (n:ℝ))
    zero_lt_one (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (sq_pos_of_pos hk)
  rw [div_one, div_one, div_one, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg (sq_nonneg k), Real.rpow_add (sq_pos_of_pos hk),
    Real.rpow_natCast, Real.rpow_one] at h
  simp only [damped, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
  simp only [Real.rpow_natCast, Real.rpow_one] at h
  rw [h, pow_succ]
  ring

end Hyperbolic
end Transport.Proofs
end
