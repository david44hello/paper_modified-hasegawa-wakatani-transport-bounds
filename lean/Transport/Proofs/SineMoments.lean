/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModesChannel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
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

variable {c : Params} {f : Field} {u : Fields} {t x : ℝ} {m : ℤ}

/-- Per-frequency energy of the field, prior to removal of the mean. -/
def moment (c : Params) (f : Field) (t : ℝ) (m : ℤ) := mass (yCoef c f t m)

def gradient (c : Params) (f : Field) (t : ℝ) (m : ℤ) :=
  moment c (dx f) t m + moment c (dy f) t m

theorem moment_nonneg (c : Params) (f : Field) (t : ℝ) (m : ℤ) : 0 ≤ moment c f t m :=
  mass_nonneg _

theorem gradient_nonneg (c : Params) (f : Field) (t : ℝ) (m : ℤ) : 0 ≤ gradient c f t m :=
  add_nonneg (moment_nonneg _ _ _ _) (moment_nonneg _ _ _ _)

theorem moment_y (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) (hm : m ≠ 0) :
    moment c (dy f) t m = |signedWave c m|^2 * moment c f t m := by
  unfold moment mass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  dsimp only
  rw [y_dy hf pf ht (Ioo_subset_Icc_self hx) hm]
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow]

theorem moment_x (hf : smooth f) (h0 : WallZero f) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    HasSum (fun i : ℕ => ((↑(i+1):ℝ)*π)^2 * ‖sine (yCoef c f t m) i‖^2)
      (moment c (dx f) t m - ‖reflectCoef 1 (yCoef c (dx f) t m) 0‖^2) := by
  have hc := y_cont hf c ht m
  have hg := y_cont hf.dx c ht m
  have h := reflect_parseval (σ := 1) hg (one_mul _) (norm_one) (one_mul _)
  unfold moment
  refine h.congr_fun fun i => ?_
  rw [odd_deriv hc hg (y_wall _ h0 ht (by simp) m) (y_wall _ h0 ht (by simp) m)
    (fun x hx => y_dx hf c ht m hx) i, sine_sq]
  have he : (i:ℂ)+1 = ((↑(i+1):ℝ):ℂ) := by push_cast; rfl
  rw [he]
  simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one,mul_pow,sq_abs]
  ring

theorem moment_sine (hf : smooth f) (h0 : WallZero f) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    HasSum (fun i => ‖sine (yCoef c f t m) i‖^2) (moment c f t m) :=
  sine_parseval (y_cont hf c ht m) (y_wall _ h0 ht (by simp) m)

theorem gradient_sine (hf : smooth f) (h0 : WallZero f) (pf : PeriodicY c f)
    (ht : 0 ≤ t) (hm : m ≠ 0) :
    HasSum (fun i => spectrum (i+1) |signedWave c m| * ‖sine (yCoef c f t m) i‖^2)
      (gradient c f t m - ‖reflectCoef 1 (yCoef c (dx f) t m) 0‖^2) := by
  have h := (moment_x hf h0 c ht m).add
    ((moment_sine hf h0 c ht m).mul_left (|signedWave c m|^2))
  rw [← moment_y hf pf ht hm,sub_add_eq_add_sub] at h
  unfold gradient
  refine h.congr_fun fun i => ?_
  rw [spectrum, add_mul]

theorem sine_lap_sq (hu : Solution c u .stressFree) (ht : 0 ≤ t) (hm : m ≠ 0) (i : ℕ) :
    ‖sine (yCoef c u.ζ t m) i‖^2 =
      spectrum (i+1) |signedWave c m| ^ 2 * ‖sine (yCoef c u.φ t m) i‖^2 := by
  rw [sine_lap hu ht hm i,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem zeta_moment (hu : Solution c u .stressFree) (ht : 0 ≤ t) (hm : m ≠ 0) :
    HasSum (fun i => spectrum (i+1) |signedWave c m| ^ 2 *
      ‖sine (yCoef c u.φ t m) i‖^2) (moment c u.ζ t m) := by
  have h := moment_sine hu.potential_smooth.lap (zeta_wall hu) c ht m
  exact h.congr_fun fun i => (sine_lap_sq hu ht hm i).symm

theorem zeta_gradient (hu : Solution c u .stressFree) (ht : 0 ≤ t) (hm : m ≠ 0) :
    HasSum (fun i => spectrum (i+1) |signedWave c m| ^ 3 * ‖sine (yCoef c u.φ t m) i‖^2)
      (gradient c u.ζ t m - ‖reflectCoef 1 (yCoef c (dx u.ζ) t m) 0‖^2) := by
  have h := gradient_sine hu.potential_smooth.lap (zeta_wall hu) hu.periodicφ.lap ht hm
  refine h.congr_fun fun i => ?_
  change _ = _ * ‖sine (yCoef c u.ζ t m) i‖^2
  rw [sine_lap_sq hu ht hm]
  ring

end Transport.Proofs.Channel
