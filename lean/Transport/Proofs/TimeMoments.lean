/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.EnergyBalance
public import Transport.Proofs.Spectral
public import Transport.Defs.Balances
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Sqrt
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
namespace Transport

namespace Proofs

variable {c : Params} {t : ℝ} {f g h : Field} {u : Fields} {wall : Wall}

theorem norm_cont (hf : smooth f) (c : Params) :
    ContinuousOn (normSq c f) (Ici 0) := (hf.mul hf).mean_cont c

theorem grad_cont (hf : smooth f) (c : Params) :
    ContinuousOn (gradSq c f) (Ici 0) :=
  (norm_cont hf.dx c).add (norm_cont hf.dy c)

theorem energy_nonneg (c : Params) (u : Fields) (t : ℝ) : 0 ≤ energy c u t :=
  div_nonneg (add_nonneg (normSq_nonneg _ _ _) (gradSq_nonneg _ _ _)) (by norm_num)

theorem time_int {F : ℝ → ℝ} (h : ContinuousOn F (Ici 0)) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable F volume 0 T :=
  (h.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le

theorem avg_nonneg {F : ℝ → ℝ} (h : ∀ t, 0 ≤ F t) {T : ℝ} (hT : 0 < T) : 0 ≤ avg F T :=
  div_nonneg (intervalIntegral.integral_nonneg hT.le fun t _ => h t) hT.le

theorem avg_add {F H : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (hH : ContinuousOn H (Ici 0))
    {T : ℝ} (hT : 0 < T) :
    avg (fun t => F t + H t) T = avg F T + avg H T := by
  unfold avg
  rw [intervalIntegral.integral_add (time_int hF hT) (time_int hH hT),add_div]

theorem avg_sub {F H : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (hH : ContinuousOn H (Ici 0))
    {T : ℝ} (hT : 0 < T) :
    avg (fun t => F t - H t) T = avg F T - avg H T := by
  unfold avg
  rw [intervalIntegral.integral_sub (time_int hF hT) (time_int hH hT),sub_div]

theorem avg_mul (b : ℝ) (F : ℝ → ℝ) (T : ℝ) :
    avg (fun t => b * F t) T = b * avg F T := by
  rw [avg,intervalIntegral.integral_const_mul,mul_div_assoc,avg]

theorem avg_mono {F H : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (hH : ContinuousOn H (Ici 0))
    (hle : ∀ t > 0, F t ≤ H t) {T : ℝ} (hT : 0 < T) :
    avg F T ≤ avg H T :=
  div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on_of_le_Ioo hT.le (time_int hF hT) (time_int hH hT)
      fun t ht => hle t ht.1) hT.le

theorem avg_abs (F : ℝ → ℝ) {T : ℝ} (hT : 0 < T) : |avg F T| ≤ avg (fun t => |F t|) T := by
  rw [avg,abs_div,abs_of_pos hT,avg]
  exact div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs hT.le) hT.le

def mixed (c : Params) (u : Fields) (t : ℝ) :=
  √(gradSq c u.n t) * √(normSq c u.ζ t)

theorem mixed_cont (hu : Solution c u wall) : ContinuousOn (mixed c u) (Ici 0) :=
  (grad_cont hu.density_smooth c).sqrt.mul (norm_cont hu.potential_smooth.lap c).sqrt

theorem avg_mixed (hu : Solution c u wall) {T : ℝ} (hT : 0 < T) :
    avg (mixed c u) T ≤ √(avg (gradSq c u.n) T) * √(avg (normSq c u.ζ) T) := by
  have hv := grad_cont hu.density_smooth c
  have hz : ContinuousOn (normSq c u.ζ) (Ici 0) := norm_cont hu.potential_smooth.lap c
  have h (a : ℝ) : 0 ≤ avg (gradSq c u.n) T * (a*a) +
      (2*avg (mixed c u) T) * a + avg (normSq c u.ζ) T := by
    have hq : 0 ≤ avg (fun t => (a*a)*gradSq c u.n t + (2*a)*mixed c u t + normSq c u.ζ t) T := by
      refine avg_nonneg (fun t => ?_) hT
      have hs := sq_nonneg (a*√(gradSq c u.n t)+√(normSq c u.ζ t))
      rw [add_sq,mul_pow,Real.sq_sqrt (gradSq_nonneg _ _ _),
        Real.sq_sqrt (normSq_nonneg _ _ _)] at hs
      unfold mixed
      linarith only [hs]
    rw [avg_add (F := fun t => (a*a)*gradSq c u.n t + (2*a)*mixed c u t)
      ((hv.const_mul (a*a)).add ((mixed_cont hu).const_mul (2*a))) hz hT,
      avg_add (hv.const_mul _) ((mixed_cont hu).const_mul _) hT, avg_mul,avg_mul] at hq
    linarith only [hq]
  have hd := discrim_le_zero h
  unfold discrim at hd
  rw [← Real.sqrt_mul (avg_nonneg (gradSq_nonneg _ _) hT)]
  apply Real.le_sqrt_of_sq_le
  linarith only [hd]

theorem avg_flux_bound (hu : Solution c u wall) {T : ℝ} (hT : 0 < T) :
    |avg (flux c u) T| ≤ 2/(5*π^2)*√(avg (gradSq c u.n) T)*√(avg (normSq c u.ζ) T) := by
  refine (avg_abs _ hT).trans ?_
  have h := avg_mono (flux_cont hu).abs ((mixed_cont hu).const_mul (2/(5*π^2)))
    (fun t ht => flux_pointwise hu ht.le) hT
  rw [avg_mul] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (avg_mixed hu hT) (by positivity))

end Proofs
end Transport
