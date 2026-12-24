/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialSeries
public import Transport.Proofs.CubicKernel
import Mathlib.Tactic.LinearCombination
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

variable {f : ℝ → ℂ} {x : ℝ}

def sine (f : ℝ → ℂ) (i : ℕ) :=
  ((√2:ℝ):ℂ)*Complex.I*reflectCoef (-1) f ((i:ℤ)+1)

def basis (i : ℕ) (x : ℝ) : ℂ := ↑(√2 * Real.sin ((↑(i+1) : ℝ)*π*x))

theorem sine_sq (f : ℝ → ℂ) (i : ℕ) :
    ‖sine f i‖^2 = 2*‖reflectCoef (-1) f ((i:ℤ)+1)‖^2 := by
  simp only [sine,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one,
    mul_pow,sq_abs,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem sine_parseval (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) :
    HasSum (fun i : ℕ => ‖sine f i‖^2) (mass f) := by
  have h := reflect_parseval hf (σ := -1) (by norm_num) (by simp) (by simp [h0])
  simp_rw [sine_sq]
  simpa only [odd_zero h0,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] using h

theorem sine_summable {k M : ℝ}
    (hs : HasSum (fun i => spectrum (i+1) k ^ 2 * ‖sine f i‖^2) M) :
    Summable (sine f) := by
  refine (StrainKernel.freq_sum.mul_left (√M)).of_norm_bounded fun i => ?_
  have hl : spectrum (i+1) k ^ 2 * ‖sine f i‖^2 ≤ M := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum i (fun _ _ => by positivity)
  have hh : spectrum (i+1) k * ‖sine f i‖ ≤ √M :=
    Real.le_sqrt_of_sq_le (by rwa [mul_pow])
  rw [mul_one_div,le_div_iff₀ (pow_pos (StrainKernel.freq_pos i) _),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (sq_nonneg k)) (norm_nonneg _)) hh

private lemma sine_bilateral (h0 : f 0 = 0) (hs : Summable (sine f)) :
    Summable (reflectCoef (-1) f) := by
  have hI := Complex.I_ne_zero
  have h2 : ((√2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : Summable (fun i : ℕ => reflectCoef (-1) f ((i:ℤ)+1)) := by
    refine (hs.div_const (((√2:ℝ):ℂ)*Complex.I)).congr fun i => ?_
    exact mul_div_cancel_left₀ _ (mul_ne_zero h2 hI)
  apply Summable.of_add_one_of_neg_add_one hp
  exact hp.neg.congr fun i => (by
    rw [reflectCoef_neg (by norm_num : (-1:ℂ)* -1 = 1) (by simp [h0]),neg_one_mul])

private lemma basis_diff (i : ℕ) (x : ℝ) :
    fourier ((i:ℤ)+1) (x : AddCircle (2:ℝ)) -
    fourier (-((i:ℤ)+1)) (x : AddCircle (2:ℝ)) =
    basis i x * (((√2:ℝ):ℂ)*Complex.I) := by
  let θ := (↑(i+1) : ℝ)*π*x
  rw [fourier_coe_apply, fourier_coe_apply]
  have hp : 2*(π:ℂ)*Complex.I*(((i:ℤ)+1:ℤ):ℂ)*x/(↑(2:ℝ):ℂ) = θ*Complex.I := by
    unfold θ
    push_cast
    ring
  have hn : 2*(π:ℂ)*Complex.I*↑(-((i:ℤ)+1))*x/(↑(2:ℝ):ℂ) = -(θ:ℂ)*Complex.I := by
    unfold θ
    push_cast
    ring
  rw [hp,hn,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  change _ = ((↑(√2*Real.sin θ):ℂ) * _)
  rw [Complex.ofReal_mul (√2) (Real.sin θ), Complex.ofReal_sin]
  have h : ((√2:ℝ):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  calc
    _ = ((√2:ℝ):ℂ)^2 * Complex.sin θ * Complex.I := by rw [h]; ring
    _ = _ := by ring

theorem sine_reconstruct (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hs : Summable (sine f)) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun i => basis i x * sine f i) (f x) := by
  let _ : Fact (0 < (2:ℝ)) := ⟨two_pos⟩
  have ha : (-1:ℝ)+2 = 1 := by norm_num
  let F : C(AddCircle (2:ℝ), ℂ) := ⟨AddCircle.liftIoc 2 (-1) (reflect (-1) f),
    AddCircle.liftIoc_continuous (by simp [ha,reflect,h1])
      (by rw [ha]; exact reflect_cont hf (by simp [h0]))⟩
  have hc : fourierCoeff F = reflectCoef (-1) f := by
    funext m
    change fourierCoeff (AddCircle.liftIoc 2 (-1) (reflect (-1) f)) m = _
    rw [fourierCoeff_liftIoc_eq]
    unfold reflectCoef
    congr 1
  have hv : F (x : AddCircle (2:ℝ)) = f x := by
    change AddCircle.liftIoc 2 (-1) (reflect (-1) f) x = _
    rw [AddCircle.liftIoc_coe_apply (by rw [ha]; exact ⟨by linarith [hx.1],hx.2⟩)]
    simp [reflect,hx.1.not_gt]
  have hu : Summable (fourierCoeff F) := by rw [hc]; exact sine_bilateral h0 hs
  have hp := pair_series (has_pointwise_sum_fourier_series_of_summable hu (x : AddCircle (2:ℝ)))
  rw [hv,hc] at hp
  simp only [odd_zero h0,zero_mul,sub_zero,smul_eq_mul] at hp
  refine hp.congr_fun fun i => ?_
  rw [reflectCoef_neg (σ := -1) (by norm_num) (by simp [h0]),sine]
  linear_combination -reflectCoef (-1) f ((i:ℤ)+1) * basis_diff i x

end Transport.Proofs.Channel
