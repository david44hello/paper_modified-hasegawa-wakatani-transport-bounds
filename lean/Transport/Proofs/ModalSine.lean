/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterSpectral
public import Transport.Defs.Onset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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
namespace FourierForm
open Master Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {P : Profile} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

variable {F : ℝ → ℂ}

private lemma character_diff (i : ℕ) (x : ℝ) :
    fourier (-((i:ℤ)+1)) (x : AddCircle ((1:ℝ)- -1)) -
    fourier (-((i:ℤ)+1)) ((-x:ℝ) : AddCircle ((1:ℝ)- -1)) =
      -2*Complex.I*↑(Real.sin ((↑(i+1):ℝ)*π*x)) := by
  let θ := (↑(i+1) : ℝ)*π*x
  rw [fourier_coe_apply,fourier_coe_apply]
  have hp : 2*(π:ℂ)*Complex.I*↑(-((i:ℤ)+1))*↑(-x)/(↑((1:ℝ)- -1):ℂ) =
      (θ:ℂ)*Complex.I := by unfold θ; push_cast; ring
  have hn : 2*(π:ℂ)*Complex.I*↑(-((i:ℤ)+1))*x/(↑((1:ℝ)- -1):ℂ) =
      -(θ:ℂ)*Complex.I := by unfold θ; push_cast; ring
  rw [hp,hn,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_sin]
  unfold θ
  ring

private lemma fold_integral (h : ContinuousOn F (Icc (-1) 1)) :
    (∫ x in (-1:ℝ)..1, F x) = ∫ x in (0:ℝ)..1, F x + F (-x) := by
  have hl := (h.mono (Icc_subset_Icc_right zero_le_one)).intervalIntegrable_of_Icc (μ := volume)
    (by norm_num : (-1:ℝ) ≤ 0)
  have hr := (h.mono (Icc_subset_Icc_left (by norm_num : (-1:ℝ) ≤ 0))).intervalIntegrable_of_Icc (μ := volume)
    zero_le_one
  have hn : ContinuousOn (fun x => F (-x)) (Icc 0 1) := by
    refine h.comp continuous_neg.continuousOn (fun x hx => ?_)
    exact ⟨neg_le_neg hx.2,by linarith [hx.1]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,intervalIntegral.integral_add hr
    (hn.intervalIntegrable_of_Icc zero_le_one),intervalIntegral.integral_comp_neg,neg_zero,add_comm]

lemma sine_integral (hf : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 0) (i : ℕ) :
    sine F i = Onset.sineCoeff F i := by
  let T : ℝ := 1- -1
  let W (x : ℝ) := fourier (-((i:ℤ)+1)) (x : AddCircle T) * reflect (-1) F x
  have hw : ContinuousOn W (Icc (-1) 1) :=
    (((map_continuous (fourier (-((i:ℤ)+1)))).comp (AddCircle.continuous_mk' T)).continuousOn.mul
      (reflect_cont hf (by simp [h0])))
  rw [sine,reflectCoef,fourierCoeffOn_eq_integral,Onset.sineCoeff]
  simp only [Complex.real_smul,smul_eq_mul]
  change (↑(√2):ℂ)*Complex.I*((↑(1/T):ℂ)*(∫ x in (-1:ℝ)..1, W x)) = _
  rw [fold_integral hw,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  have he : W x + W (-x) = -2*Complex.I*↑(Real.sin ((↑(i+1):ℝ)*π*x))*F x := by
    rw [← character_diff]
    simp only [W,T,reflect,ite_eq_right hx.1.not_gt,ite_eq_left (neg_lt_zero.mpr hx.1),neg_neg]
    ring
  dsimp only
  rw [he,Complex.ofReal_mul (√2) (Real.sin _)]
  unfold T
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma conjugate_y (c : Params) (f : Field) (t : ℝ) (m : ℤ) (x : ℝ) :
    yCoef c f t (-m) x = conj (yCoef c f t m x) := by
  simp only [yCoef,fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le c.period_pos.le,
    Complex.real_smul,smul_eq_mul,map_mul,Complex.conj_ofReal,← integral_conj,← fourier_neg]

lemma conjugate_modes (hf : smooth f) (hw : WallZero f) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    radialSeq c f t (-m) = fun i => conj (radialSeq c f t m i) := by
  funext i
  simp only [radialSeq,mode,sine_integral (y_cont hf c ht _) (y_wall c hw ht (by simp) _),
    Onset.sineCoeff,intervalIntegral.integral_of_le zero_le_one,← integral_conj,map_mul,
    Complex.conj_ofReal,conjugate_y c f t m]

end FourierForm
end Transport.Proofs
