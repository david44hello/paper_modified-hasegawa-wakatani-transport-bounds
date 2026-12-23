/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.IndicatorSine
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
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs
open Weight

namespace Density
open Channel Radial

variable {s : Set ℝ}

open Finset Weighted

private lemma diff (i : ℕ) (x : ℝ) :
    fourier (-((i:ℤ)+1)) (x : AddCircle ((1:ℝ)- -1)) -
    fourier (-((i:ℤ)+1)) ((-x:ℝ) : AddCircle ((1:ℝ)- -1)) =
      -2*Complex.I*↑(Real.sin ((↑(i+1):ℝ)*π*x)) := by
  let t := (↑(i+1):ℝ)*π*x
  rw [fourier_coe_apply,fourier_coe_apply]
  rw [show 2*(π:ℂ)*Complex.I*↑(-((i:ℤ)+1))*x/(↑((1:ℝ)- -1):ℂ) =
        -(t:ℂ)*Complex.I by unfold t; push_cast; ring,
      show 2*(π:ℂ)*Complex.I*↑(-((i:ℤ)+1))*↑(-x)/(↑((1:ℝ)- -1):ℂ) =
        t*Complex.I by unfold t; push_cast; ring]
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
  unfold t
  ring

lemma coefficient (hs : MeasurableSet s) (i : ℕ) :
    sine (flag s) i = ∫ x in (0:ℝ)..1, flag s x * (wavelet i x:ℂ) := by
  let T : ℝ := 1- -1
  let W (x : ℝ) := fourier (-((i:ℤ)+1)) (x : AddCircle T) * reflect (-1) (flag s) x
  have hm : Measurable W :=
    (((map_continuous (fourier (-((i:ℤ)+1)))).comp (AddCircle.continuous_mk' T)).measurable.mul
      (odd_meas hs))
  have hb (x) : ‖W x‖ ≤ 1 := by
    unfold W
    rw [norm_mul,fourier_apply,Circle.norm_coe,one_mul]
    exact odd_bound _ _
  rw [sine,reflectCoef,fourierCoeffOn_eq_integral]
  simp only [Complex.real_smul,smul_eq_mul]
  change (↑(√2):ℂ)*Complex.I*((↑(1/T):ℂ)*(∫ x in (-1:ℝ)..1, W x)) = _
  rw [fold hm hb,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  have he : W x + W (-x) = -2*Complex.I*↑(Real.sin ((↑(i+1):ℝ)*π*x))*flag s x := by
    rw [← diff]
    simp only [W,T,reflect,ite_eq_right hx.1.not_gt,ite_eq_left (neg_lt_zero.mpr hx.1),neg_neg]
    ring
  dsimp only
  rw [he,wavelet,Complex.ofReal_mul (√2) (Real.sin _)]
  unfold T
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma flag_integrable (hs : MeasurableSet s) : Integrable (flag s) interval :=
  on_interval (flag_meas hs).aestronglyMeasurable (flag_bound s)

lemma flag_sq (hs : MeasurableSet s) : Integrable (fun x => ‖flag s x‖^2) interval :=
  on_interval ((flag_meas hs).norm.pow_const (2:ℕ)).aestronglyMeasurable fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (flag_bound s x)

lemma coeff_pair (hs : MeasurableSet s) (i : ℕ) (z : ℂ) :
    (∫ x, realPair (flag s x) ((wavelet i x:ℂ)*z) ∂interval) = realPair (sine (flag s) i) z := by
  let F := fun x => flag s x * (wavelet i x:ℂ)
  have h : Integrable F interval :=
    (show IntegrableOn (flag s) (Icc (0:ℝ) 1) volume from flag_integrable hs).mul_continuousOn
      (Complex.continuous_ofReal.comp (wavelet_cont i)).continuousOn isCompact_Icc
  have he (x) : realPair (flag s x) ((wavelet i x:ℂ)*z) = (F x).re*z.re+(F x).im*z.im := by
    simp only [F,realPair,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp_rw [he]
  have hr : Integrable (fun x => (F x).re) interval := h.re
  have hi : Integrable (fun x => (F x).im) interval := h.im
  rw [coefficient hs,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    realPair,integral_add (hr.mul_const _) (hi.mul_const _),
    integral_mul_const,integral_mul_const]
  exact congrArg₂ (· + ·) (congrArg (· * z.re) (integral_re h))
    (congrArg (· * z.im) (integral_im h))

end Density
end Transport.Proofs
end
