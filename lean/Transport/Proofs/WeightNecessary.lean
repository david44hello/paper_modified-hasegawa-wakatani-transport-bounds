/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.IndicatorTransfer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Transport.Proofs.WeightFrequency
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

lemma initial :
    ‖sine (flag univ) 0‖^2 = 8/π^2 := by
  have h : sine (flag univ) 0 = (↑(√2 * (2/π)):ℂ) := by
    rw [coefficient MeasurableSet.univ]
    have he : (∫ x in (0:ℝ)..1, wavelet 0 x) = √2 * (2/π) := by
      simp only [wavelet,zero_add,Nat.cast_one,one_mul]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.sin pi_pos.ne',integral_sin]
      simp
      ring
    rw [← he,← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    simp [flag,hx.1.ne']
  rw [h,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by norm_num),div_pow]
  ring

end Density
open Density

theorem weight_necessary (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ)
    (hd : Weight.Dominates p f Weight.envelope) : 8/π^2 ≤ f := by
  have hl : 8/π^2 ≤ ∫ x in univ, f*p x ∂Radial.interval := by
    apply transfer MeasurableSet.univ hp f (tendsto_const_nhds (x := 8/π^2))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    refine le_trans ?_ (hd N (Channel.sine (flag univ)))
    have hn (i : ℕ) : 0 ≤ envelope (i+1) := by
      unfold envelope
      split <;> positivity
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => envelope (i+1)*‖Channel.sine (flag univ) i‖^2)
      (fun i _ => mul_nonneg (hn i) (sq_nonneg _)) (Finset.mem_range.mpr hN))
    rw [initial]
    simp [envelope]
  rwa [Measure.restrict_univ,integral_const_mul,← Radial.interval_eq,hp.2.2,mul_one] at hl

end Transport.Proofs
end
