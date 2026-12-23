/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetSpectrum
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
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

def frequency (i : ℕ) := (↑(i+1):ℝ)*π

def sineTest (i : ℕ) (x : ℝ) := (↑(√2 * Real.sin (frequency i*x)):ℂ)
def cosineTest (i : ℕ) (x : ℝ) := (↑(√2 * Real.cos (frequency i*x)):ℂ)

def cosineCoeff (g : ℝ → ℂ) (i : ℕ) :=
  ∫ x in (0:ℝ)..1, g x * cosineTest i x

/-- Extend by zero on the second unit interval, so all multiples of π
are integer Fourier frequencies on the larger circle. -/
def extendedCoeff (g : ℝ → ℂ) (n : ℤ) :=
  fourierCoeffOn (by norm_num : (0:ℝ) < 2) ((Iic 1).indicator g) n

lemma extended_sum (hf : IntegrableOn g (Icc 0 1))
    (hg : IntegrableOn (fun x => ‖g x‖^2) (Icc 0 1)) :
    Summable (fun n => ‖extendedCoeff g n‖^2) := by
  suffices he : MemLp ((Iic 1).indicator g) 2 (volume.restrict (Ioc 0 2)) from
    (hasSum_sq_fourierCoeffOn (by norm_num : (0:ℝ) < 2) he).summable
  rw [memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact (memLp_two_iff_integrable_sq_norm (hf.mono_set Ioc_subset_Icc_self).aestronglyMeasurable).mpr
    (hg.mono_set Ioc_subset_Icc_self)

def character (n : ℤ) (x : ℝ) := fourier (-n) (x : AddCircle (2:ℝ))

lemma extended_formula (g : ℝ → ℂ) (n : ℤ) :
    extendedCoeff g n = (1/2:ℂ) * ∫ x in (0:ℝ)..1, g x * character n x := by
  rw [extendedCoeff,fourierCoeffOn_eq_integral,sub_zero,Complex.real_smul]
  have he (x : ℝ) : fourier (-n) (x : AddCircle (2:ℝ)) • ((Iic 1).indicator g x) =
      (Iic 1).indicator (fun z => g z * character n z) x := by
    by_cases hx : x ∈ Iic (1:ℝ) <;> simp [hx,character,mul_comm]
  simp_rw [he]
  have hi := intervalIntegral.integral_indicator (μ := volume)
    (f := fun z => g z * character n z) (by constructor <;> norm_num : (1:ℝ) ∈ Icc 0 2)
  push_cast
  exact congrArg (fun z : ℂ => (1/2:ℂ)*z) hi

lemma character_sum (i : ℕ) (x : ℝ) :
    character ((i:ℤ)+1) x + character (-((i:ℤ)+1)) x =
    2*↑(Real.cos (frequency i*x)) := by
  rw [character,character,neg_neg,fourier_coe_apply,fourier_coe_apply]
  have hp : 2*(π:ℂ)*Complex.I*(((i:ℤ)+1:ℤ):ℂ)*x/(↑(2:ℝ):ℂ) =
      (↑(frequency i*x):ℂ)*Complex.I := by unfold frequency; push_cast; ring
  have hn : 2*(π:ℂ)*Complex.I*↑(-((i:ℤ)+1))*x/(↑(2:ℝ):ℂ) =
      -(↑(frequency i*x):ℂ)*Complex.I := by unfold frequency; push_cast; ring
  rw [hp,hn,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_cos]
  ring

lemma cosine_formula (hf : IntegrableOn g (Icc 0 1)) (i : ℕ) :
    cosineCoeff g i = (↑(√2):ℂ)*(extendedCoeff g ((i:ℤ)+1) + extendedCoeff g (-((i:ℤ)+1))) := by
  have hi (n : ℤ) : IntervalIntegrable (fun x => g x * character n x) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    have hc : Continuous (character n) :=
      (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)
    exact (hf.mul_continuousOn hc.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [extended_formula,extended_formula,← mul_add,
    ← intervalIntegral.integral_add (hi _) (hi _),← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,cosineCoeff]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x _
  dsimp only
  rw [← mul_add,character_sum,cosineTest,Complex.ofReal_mul]
  ring

theorem cosine_sum (hf : IntegrableOn g (Icc 0 1))
    (hg : IntegrableOn (fun x => ‖g x‖^2) (Icc 0 1)) :
    Summable (fun i => ‖cosineCoeff g i‖^2) := by
  have hp := (extended_sum hf hg).comp_injective (show Function.Injective
    (fun i : ℕ => (i:ℤ)+1) by intro i j h; dsimp only at h; omega)
  have hn := (extended_sum hf hg).comp_injective (show Function.Injective
    (fun i : ℕ => -((i:ℤ)+1)) by intro i j h; dsimp only at h; omega)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) ((hp.add hn).mul_left 4)
  rw [cosine_formula hf,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num)]
  dsimp only [Function.comp_apply]
  let x := extendedCoeff g ((i:ℤ)+1)
  let y := extendedCoeff g (-((i:ℤ)+1))
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,sq_nonneg (‖x‖-‖y‖)]

end Near
end Transport.Proofs
