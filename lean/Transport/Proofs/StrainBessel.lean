/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
open scoped ComplexConjugate

variable {k z ω v x : ℝ} {n : ℕ}

/-- A common exponential majorant for the three orders and the boundary term.
Complete the square after using the double-angle inequality for cosh. -/
private lemma exp_bound (hz : 0 < z) (hv : 0 ≤ v) :
    exp (-z*cosh v) * cosh (2*v) ≤ exp (9/(2*z)) * exp (-v) := by
  have hvh : v/2 ≤ sinh (v/2) := Real.self_le_sinh_iff.mpr (by positivity)
  have hc : v^2/2 ≤ cosh v := by
    have he := Real.cosh_two_mul (v/2)
    rw [show 2*(v/2) = v by ring, Real.cosh_sq] at he
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ v/2) (by linarith) |>.mpr hvh]
  have he : cosh (2*v) ≤ exp (2*v) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(2*v) ≤ 2*v by linarith)]
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h : 3*v - z*(v^2/2) ≤ 9/(2*z) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (z*v-3)]
  linarith [mul_le_mul_of_nonneg_left hc hz.le]

private lemma factor_bound (hn : n ≤ 2) (hv : 0 ≤ v) :
    cosh (↑n*v) ≤ cosh (2*v) := by
  rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hv

lemma square_bound (v : ℝ) : sinh v ^ 2 ≤ cosh (2*v) := by
  rw [Real.cosh_two_mul]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma bessel_int (hn : n ≤ 2) (hz : 0 < z) :
    IntegrableOn (integrand n z) (Ioi (0:ℝ)) := by
  have h : Continuous (integrand n z) := by unfold integrand; fun_prop
  apply Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul (exp (9/(2*z))))
    h.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hp := le_of_lt (mem_Ioi.mp hv)
  rw [integrand, Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (cosh_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (factor_bound hn hp) (exp_pos _).le).trans (exp_bound hz hp)

lemma boundary (hz : 0 < z) :
    Tendsto (fun v => sinh v * exp (-z*cosh v)) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (exp (9/(2*z)))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
    exact mul_nonneg (hv.trans (Real.self_le_sinh_iff.mpr hv)) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
    have h : sinh v ≤ cosh (2*v) := by
      rw [Real.cosh_two_mul, Real.cosh_sq]
      nlinarith [sq_nonneg (sinh v - 1)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (exp_bound hz hv)

lemma square_int (hz : 0 < z) :
    IntegrableOn (fun v => exp (-z*cosh v) * sinh v ^ 2) (Ioi (0:ℝ)) := by
  apply Integrable.mono' (bessel_int (le_refl 2) hz)
    (show Continuous (fun v => exp (-z*cosh v) * sinh v ^ 2) by fun_prop).aestronglyMeasurable
  exact ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (by positivity), integrand, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (square_bound v) (exp_pos _).le

lemma bessel_deriv (z v : ℝ) :
    HasDerivAt (fun v => sinh v * exp (-z*cosh v))
      (integrand 1 z v - z * (exp (-z*cosh v) * sinh v ^ 2)) v := by
  convert (Real.hasDerivAt_sinh v).mul
    (((Real.hasDerivAt_cosh v).const_mul (-z)).exp) using 1
  simp only [integrand, Nat.cast_one, one_mul]
  ring

end Hyperbolic
open Hyperbolic StrainTransform

theorem strain_bessel_integral (n : ℕ) (hn : n ≤ 2) (z : ℝ) (hz : 0 < z) :
    IntegrableOn (StrainTransform.integrand n z) (Ioi (0:ℝ)) ∧
    0 < StrainTransform.K n z := by
  have hi := bessel_int hn hz
  have hp (v : ℝ) : 0 < integrand n z v := mul_pos (exp_pos _) (cosh_pos _)
  refine ⟨hi, (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun v => (hp v).le) hi).mpr ?_⟩
  have hs : Function.support (integrand n z) = univ :=
    eq_univ_of_forall fun v => (hp v).ne'
  rw [hs, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem strain_bessel_parts (z : ℝ) (hz : 0 < z) :
    let E := fun v => Real.exp (-z*Real.cosh v)
    Tendsto (fun v => Real.sinh v * E v) atTop (𝓝 0) ∧
    IntegrableOn (fun v => E v * Real.sinh v ^ 2) (Ioi (0:ℝ)) ∧
    (∫ v in Ioi (0:ℝ), E v * Real.sinh v ^ 2) = StrainTransform.K 1 z / z := by
  have hi := bessel_int (show 1 ≤ 2 by decide) hz
  have hs := square_int hz
  refine ⟨boundary hz, hs, ?_⟩
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => bessel_deriv z v)
    (hi.sub (hs.const_mul z)) (boundary hz)
  rw [integral_sub hi (hs.const_mul z), integral_const_mul, sinh_zero,
    zero_mul, sub_zero] at he
  apply (eq_div_iff hz.ne').mpr
  unfold K
  rw [mul_comm]
  exact (sub_eq_zero.mp he).symm

theorem strain_bessel_recurrence (z : ℝ) (hz : 0 < z) :
    StrainTransform.K 2 z = StrainTransform.K 0 z + 2/z*StrainTransform.K 1 z := by
  have he : integrand 2 z = fun v => integrand 0 z v +
      2 * (exp (-z*cosh v) * sinh v ^ 2) := by
    funext v
    simp only [integrand, Nat.cast_ofNat, Nat.cast_zero, zero_mul, cosh_zero,
      Real.cosh_two_mul, Real.cosh_sq]
    ring
  unfold K
  rw [he, integral_add (bessel_int (Nat.zero_le 2) hz) ((square_int hz).const_mul 2),
    integral_const_mul, (strain_bessel_parts z hz).2.2]
  unfold K
  ring

theorem strain_bessel_sign (z : ℝ) (hz : 0 < z) :
    (∀ v ≥ (0:ℝ), Real.cosh v - 1 ≤ 1/2 * Real.sinh v ^ 2) ∧
    StrainTransform.K 1 z - StrainTransform.K 0 z ≤ StrainTransform.K 1 z / (2*z) ∧
    (1/2 < z → StrainTransform.K 1 z ≤ 2*z*StrainTransform.K 0 z / (2*z-1)) ∧
    (3/2 < z → StrainTransform.K 1 z < z * StrainTransform.K 0 z) := by
  have hc (v : ℝ) : cosh v - 1 ≤ 1/2 * sinh v ^ 2 := by
    rw [Real.sinh_sq]
    nlinarith [sq_nonneg (cosh v - 1)]
  have hi := bessel_int (show 1 ≤ 2 by decide) hz
  have hj := bessel_int (Nat.zero_le 2) hz
  have hb : K 1 z - K 0 z ≤ K 1 z / (2*z) := by
    calc
      _ = ∫ v in Ioi (0:ℝ), integrand 1 z v - integrand 0 z v :=
        (integral_sub hi hj).symm
      _ ≤ ∫ v in Ioi (0:ℝ), 1/2 * (exp (-z*cosh v) * sinh v ^ 2) := by
        apply integral_mono (hi.sub hj) ((square_int hz).const_mul _)
        intro v
        simp only [Pi.sub_apply, integrand, Nat.cast_one, Nat.cast_zero, one_mul,
          zero_mul, cosh_zero]
        linarith [mul_le_mul_of_nonneg_left (hc v) (exp_pos (-z*cosh v)).le]
      _ = _ := by
        rw [integral_const_mul, (strain_bessel_parts z hz).2.2]
        ring
  have hd (h : 1/2 < z) : K 1 z ≤ 2*z*K 0 z / (2*z-1) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith [(le_div_iff₀ (by positivity : 0 < 2*z)).mp hb]
  refine ⟨fun v _ => hc v, hb, hd, fun h => ?_⟩
  apply lt_of_le_of_lt (hd (by linarith))
  rw [div_lt_iff₀ (by linarith : 0 < 2*z-1)]
  have hp := (strain_bessel_integral 0 (Nat.zero_le 2) z hz).2
  linarith [mul_pos (mul_pos hz hp) (show 0 < 2*z-3 by linarith)]

end Transport.Proofs
end
