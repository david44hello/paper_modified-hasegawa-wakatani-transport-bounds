/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainBessel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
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

/-- Gaussian subordination, with index n for the kernel of order n+1. -/
def amplitude (n : ℕ) (k t : ℝ) := t^n * √t * exp (-(k^2)*t)

def packet (n : ℕ) (k ω t x : ℝ) : ℂ :=
  ↑(amplitude n k t * exp (-t*x^2)) * oscillation ω x

def damped (n : ℕ) (k ω t : ℝ) := t^n * exp (-(k^2)*t - ω^2/(4*t))

lemma oscillation_norm (ω x : ℝ) : ‖oscillation ω x‖ = 1 := by
  rw [oscillation, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

lemma oscillation_int {f : ℝ → ℝ} (hi : Integrable f) (ω : ℝ) :
    Integrable (fun x => (f x:ℂ) * oscillation ω x) := by
  have hc : Continuous (oscillation ω) := by unfold oscillation; fun_prop
  apply hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  change ‖(f x : ℂ) * oscillation ω x‖ ≤ ‖f x‖
  rw [norm_mul, oscillation_norm, mul_one, Complex.norm_real]

private lemma integral_amplitude (hk : 0 < k) (n : ℕ) (x : ℝ) :
    (∫ t in Ioi (0:ℝ), amplitude n k t * exp (-t*x^2)) =
      Gamma (↑n+1/2+1) * kernel (n+1) k x := by
  have hb : 0 < x^2+k^2 := by positivity
  calc
    _ = ∫ t in Ioi (0:ℝ), t^((n:ℝ)+1/2) * exp (-(x^2+k^2)*t^(1:ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [amplitude, mul_assoc, ← Real.exp_add, Real.rpow_one, Real.rpow_add ht,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      ring_nf
    _ = _ := by
      rw [integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) hb,
        div_one, div_one, div_one, Real.rpow_neg hb.le, Real.rpow_add hb,
        Real.rpow_one, Real.rpow_add hb, Real.rpow_natCast, ← Real.sqrt_eq_rpow, kernel, pow_succ]
      ring

lemma packet_time (hk : 0 < k) (n : ℕ) (ω x : ℝ) :
    (∫ t in Ioi (0:ℝ), packet n k ω t x) =
      ↑(Gamma (↑n+1/2+1)) * (↑(kernel (n+1) k x) * oscillation ω x) := by
  unfold packet
  rw [integral_mul_const, integral_complex_ofReal, integral_amplitude hk, Complex.ofReal_mul, mul_assoc]

private lemma packet_norm (n : ℕ) (k ω : ℝ) (ht : 0 < t) (x : ℝ) :
    ‖packet n k ω t x‖ = amplitude n k t * exp (-t*x^2) := by
  rw [packet, norm_mul, oscillation_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by unfold amplitude; positivity)]

private lemma integral_packet_norm (n : ℕ) (k ω : ℝ) (ht : 0 < t) :
    (∫ x, ‖packet n k ω t x‖) = √π * (t^n * exp (-(k^2)*t)) := by
  simp_rw [packet_norm n k ω ht]
  rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le, amplitude]
  field_simp

lemma packet_int (hk : 0 < k) (n : ℕ) (ω : ℝ) :
    Integrable (uncurry (packet n k ω)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hc : Continuous (uncurry (packet n k ω)) := by
    unfold uncurry packet amplitude oscillation
    fun_prop
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact oscillation_int ((integrable_exp_neg_mul_sq (mem_Ioi.mp ht)).const_mul
      (amplitude n k t)) ω
  · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ))
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) zero_lt_one (sq_pos_of_pos hk)
    simp only [Real.rpow_natCast, Real.rpow_one] at h
    apply (h.const_mul √π).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (integral_packet_norm n k ω (mem_Ioi.mp ht)).symm

private lemma gaussian_angular (ht : 0 < t) (ω : ℝ) :
    (∫ x : ℝ, (↑(exp (-t*x^2)):ℂ) * oscillation ω x) =
      ↑(√(π/t) * exp (-ω^2/(4*t))) := by
  have h := fourierIntegral_gaussian (b := (t:ℂ)) (by exact ht) (-(ω:ℂ))
  have hs : (↑(√(π/t)):ℂ) = (π/(t:ℂ))^((1:ℂ)/2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [Complex.ofReal_mul, hs, Complex.ofReal_exp]
  push_cast
  rw [neg_sq] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [oscillation, mul_neg, neg_mul]
  ring

lemma packet_space (ht : 0 < t) (n : ℕ) (k ω : ℝ) :
    (∫ x : ℝ, packet n k ω t x) = ↑(√π * damped n k ω t) := by
  simp only [packet, Complex.ofReal_mul (amplitude n k t), mul_assoc]
  rw [integral_const_mul, gaussian_angular ht, ← Complex.ofReal_mul]
  congr 1
  rw [amplitude, damped, sub_eq_add_neg, Real.exp_add, Real.sqrt_div Real.pi_pos.le,
    neg_div]
  field_simp

/-- Fubini evaluates the same absolutely integrable function in the two orders. -/
lemma subordination (hk : 0 < k) (n : ℕ) (ω : ℝ) :
    ↑(Gamma (↑n+1/2+1)) * transform (kernel (n+1) k) ω =
      ↑(√π * ∫ t in Ioi (0:ℝ), damped n k ω t) := by
  unfold transform
  rw [← integral_const_mul]
  simp_rw [← packet_time hk n ω]
  rw [← integral_integral_swap (packet_int hk n ω), ← integral_const_mul,
    ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => packet_space ht n k ω

lemma kernel_int (hk : 0 < k) (n : ℕ) : Integrable (kernel (n+1) k) := by
  have hg : 0 < Gamma (↑n+1/2+1) := Gamma_pos_of_pos (by positivity)
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hg.ne') _).mp
  apply (packet_int hk n 0).integral_prod_right.re.congr
  refine ae_of_all _ fun x => ?_
  change (∫ t in Ioi (0:ℝ), packet n k 0 t x).re = _
  rw [packet_time hk]
  simp [oscillation]

lemma damped_int (hk : 0 < k) (n : ℕ) (ω : ℝ) : IntegrableOn (damped n k ω) (Ioi 0) := by
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (show √π ≠ 0 by positivity)) _).mp
  apply (packet_int hk n ω).integral_prod_left.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (∫ x, packet n k ω t x).re = _
  rw [packet_space (mem_Ioi.mp ht), Complex.ofReal_re]

lemma transform_kernel (hk : 0 < k) (n : ℕ) (ω : ℝ) :
    transform (kernel (n+1) k) ω =
      ↑(√π / Gamma (↑n+1/2+1) * ∫ t in Ioi (0:ℝ), damped n k ω t) := by
  have hg : 0 < Gamma (↑n+1/2+1) := Gamma_pos_of_pos (by positivity)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hg.ne')
  rw [subordination hk, ← Complex.ofReal_mul]
  congr 1
  field_simp


end Hyperbolic
end Transport.Proofs
end
