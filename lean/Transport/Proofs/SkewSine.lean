/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModalSine
public import Transport.Defs.SkewFlux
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
namespace SpectralFlux
open SkewFlux
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

open Channel
variable {F : ℝ → ℂ}

abbrev radialMeasure := volume.restrict (Ioc (0:ℝ) 1)

private lemma odd_integrable (hf : MemLp F 2 radialMeasure) (h0 : F 0 = 0) :
    MemLp (reflect (-1) F) 2 (volume.restrict (Ioc (-1:ℝ) 1)) := by
  have h : IntervalIntegrable (reflect (-1) F) volume 0 1 := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hf.integrable (by norm_num))).congr ?_
    rw [uIoc_of_le zero_le_one]
    exact fun x hx => by simp [reflect,hx.1.not_gt]
  have hs : IntervalIntegrable (fun x => ‖reflect (-1) F x‖^2) volume 0 1 := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      hf.norm.integrable_sq).congr ?_
    rw [uIoc_of_le zero_le_one]
    exact fun x hx => by simp [reflect,hx.1.not_gt]
  have hl := (IntervalIntegrable.iff_comp_neg (by simp) |>.mp h).symm.neg
  have hls := (IntervalIntegrable.iff_comp_neg (by simp) |>.mp hs).symm
  simp only [neg_zero,Pi.neg_def,reflect_neg (σ := -1) (by norm_num)
    (show (-1:ℂ)*F 0 = F 0 by simp [h0]),neg_one_mul,neg_neg,norm_neg] at hl hls
  exact (memLp_two_iff_integrable_sq_norm (hl.trans h).1.aestronglyMeasurable).mpr
    (hls.trans hs).1

private lemma fold_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} (h : IntervalIntegrable w volume (-1) 1) :
    (∫ x in (-1:ℝ)..1, w x) = ∫ x in (0:ℝ)..1, w x + w (-x) := by
  have hl : IntervalIntegrable w volume (-1) 0 :=
    h.mono_set (by norm_num [uIcc]; exact Icc_subset_Icc_right zero_le_one)
  have hr : IntervalIntegrable w volume 0 1 :=
    h.mono_set (by norm_num [uIcc]; exact Icc_subset_Icc_left (by norm_num))
  have hn := (IntervalIntegrable.iff_comp_neg (by simp) |>.mp hl).symm
  rw [neg_neg,neg_zero] at hn
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,intervalIntegral.integral_add hr hn,
    intervalIntegral.integral_comp_neg,neg_zero,add_comm]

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

private lemma odd_coefficient (hf : MemLp (reflect (-1) F) 2
    (volume.restrict (Ioc (-1:ℝ) 1))) (i : ℕ) : sine F i = Onset.sineCoeff F i := by
  let T : ℝ := 1- -1
  let W (x : ℝ) := fourier (-((i:ℤ)+1)) (x : AddCircle T) * reflect (-1) F x
  have hw : IntervalIntegrable W volume (-1) 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_lt_self zero_lt_one).le).mpr
      (hf.integrable (by norm_num))).continuousOn_mul
        (((map_continuous (fourier (-((i:ℤ)+1)))).comp (AddCircle.continuous_mk' T)).continuousOn)
  rw [sine,reflectCoef,fourierCoeffOn_eq_integral,Onset.sineCoeff]
  simp only [Complex.real_smul,smul_eq_mul]
  change (↑(√2):ℂ)*Complex.I*((↑(1/T):ℂ)*(∫ x in (-1:ℝ)..1, W x)) = _
  rw [fold_cell hw,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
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

private lemma odd_parseval (hf : MemLp F 2 radialMeasure) (h0 : F 0 = 0) :
    HasSum (fun i => ‖Onset.sineCoeff F i‖^2) (mass F) := by
  have ho := odd_integrable hf h0
  have hp := hasSum_sq_fourierCoeffOn (neg_lt_self zero_lt_one) ho
  have he : (∫ x in (-1:ℝ)..1, ‖reflect (-1) F x‖^2) = 2*mass F := by
    rw [fold_cell ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (neg_lt_self zero_lt_one).le).mpr ho.norm.integrable_sq), mass,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    simp only [reflect,ite_eq_right hx.1.not_gt,ite_eq_left (neg_lt_zero.mpr hx.1),neg_neg,
      neg_one_mul,norm_neg,two_mul]
  change HasSum (fun n => ‖reflectCoef (-1) F n‖^2)
    (((1:ℝ)- -1)⁻¹ * ∫ x in (-1:ℝ)..1, ‖reflect (-1) F x‖^2) at hp
  rw [he,show ((1:ℝ)- -1)⁻¹ * (2*mass F) = mass F by ring] at hp
  have h := pair_series hp
  simp only [reflectCoef_neg (σ := -1) (by norm_num) (by simp [h0] : (-1:ℂ)*F 0 = F 0),
    neg_one_mul,norm_neg,← two_mul,odd_zero h0,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero] at h
  simp_rw [← odd_coefficient ho,sine_sq]
  exact h

lemma sine_congr {G : ℝ → ℂ} (h : F =ᵐ[radialMeasure] G) :
    Onset.sineCoeff F = Onset.sineCoeff G := by
  funext i
  simp only [Onset.sineCoeff,intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (h.mono fun _ he => by dsimp only; rw [he])

/-- Odd extension works on the entire radial L² space, regardless of boundary values. -/
lemma radial_parseval (hf : MemLp F 2 radialMeasure) :
    HasSum (fun i => ‖Onset.sineCoeff F i‖^2) (∫ x, ‖F x‖^2 ∂radialMeasure) := by
  let G := (Ioi 0).indicator F
  have he : F =ᵐ[radialMeasure] G :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => (indicator_of_mem hx.1 F).symm
  rw [sine_congr he,integral_congr_ae (g := fun x => ‖G x‖^2)
    (he.mono fun _ he' => by rw [he'])]
  simpa only [mass,intervalIntegral.integral_of_le zero_le_one] using
    odd_parseval (hf.ae_eq he) (by simp [G])

end SpectralFlux
end Transport.Proofs
end
