/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.IndicatorMoment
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

def truncation (s : Set ℝ) (n : ℕ) := polynomial n (sine (flag s))

lemma part_cont (s : Set ℝ) (n : ℕ) : Continuous (truncation s n) := polynomial_cont _ _

lemma part_pair_int (hs : MeasurableSet s) {v : ℝ → ℂ} (hv : Continuous v) :
    Integrable (fun x => realPair (flag s x) (v x)) interval := by
  have h : IntegrableOn (flag s) (Icc 0 1) volume := flag_integrable hs
  have hr : IntegrableOn (fun x => (flag s x).re) (Icc 0 1) volume := h.re
  have hi : IntegrableOn (fun x => (flag s x).im) (Icc 0 1) volume := h.im
  exact (hr.mul_continuousOn (Complex.continuous_re.comp hv).continuousOn isCompact_Icc).add
    (hi.mul_continuousOn (Complex.continuous_im.comp hv).continuousOn isCompact_Icc)

lemma part_pair (hs : MeasurableSet s) (n : ℕ) :
    (∫ x, realPair (flag s x) (truncation s n x) ∂interval) =
      ∑ i ∈ range n, ‖sine (flag s) i‖^2 := by
  let W (i : ℕ) (x : ℝ) := (wavelet i x:ℂ)*sine (flag s) i
  have hh (i : ℕ) : Continuous (W i) :=
    (Complex.continuous_ofReal.comp (wavelet_cont i)).mul continuous_const
  change (∫ x, realPair (flag s x) (∑ i ∈ range n, W i x) ∂interval) = _
  simp_rw [pair_sum_right]
  rw [integral_finsetSum _ (fun i _ => part_pair_int hs (hh i))]
  exact sum_congr rfl fun i _ => (coeff_pair hs i _).trans (Tail.pair_self _)

def squareError (s : Set ℝ) (n : ℕ) (x : ℝ) := ‖flag s x - truncation s n x‖^2

lemma error_formula (s : Set ℝ) (n : ℕ) (x : ℝ) :
    squareError s n x = ‖flag s x‖^2 + ‖truncation s n x‖^2 -
      2*realPair (flag s x) (truncation s n x) := by
  simp [squareError,Complex.sq_norm,Complex.normSq_apply,realPair]
  ring

lemma part_sq_int (s : Set ℝ) (n : ℕ) : Integrable (fun x => ‖truncation s n x‖^2) interval :=
  ((part_cont s n).norm.pow 2).continuousOn.integrableOn_Icc

lemma error_int (hs : MeasurableSet s) (n : ℕ) : Integrable (squareError s n) interval := by
  rw [funext (error_formula s n)]
  exact ((flag_sq hs).add (part_sq_int s n)).sub ((part_pair_int hs (part_cont s n)).const_mul 2)

lemma truncation_sq (s : Set ℝ) (n : ℕ) :
    (∫ x, ‖truncation s n x‖^2 ∂interval) = ∑ i ∈ range n, ‖sine (flag s) i‖^2 := by
  rw [← Radial.interval_eq]
  exact norm_poly _ _

lemma error_limit (hs : MeasurableSet s) :
    Tendsto (fun n => ∫ x, squareError s n x ∂interval) atTop (𝓝 0) := by
  have ht := (series hs).tendsto_sum_nat.const_sub (mass (flag s))
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [error_formula]
  have hi : Integrable (fun x => ‖flag s x‖^2 + ‖truncation s n x‖^2) interval :=
    (flag_sq hs).add (part_sq_int s n)
  rw [integral_sub hi
      ((part_pair_int hs (part_cont s n)).const_mul 2),
    integral_add (flag_sq hs) (part_sq_int s n),integral_const_mul,part_pair hs,truncation_sq,
    mass,Radial.interval_eq]
  ring

end Density
end Transport.Proofs
end
