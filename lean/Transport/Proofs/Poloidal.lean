/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Spatial
public import Mathlib.Analysis.Fourier.AddCircle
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

variable {c : Params} {f g : Field} {x t : ℝ} {m : ℤ}

lemma parseval {a b : ℝ} (hab : a < b) {F : ℝ → ℂ} (hf : ContinuousOn F (Icc a b)) :
    HasSum (fun i => ‖fourierCoeffOn hab F i‖^2) ((b-a)⁻¹ * ∫ y in a..b, ‖F y‖^2) := by
  have hi : IntegrableOn F (Ioc a b) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsq : IntegrableOn (fun y => ‖F y‖^2) (Ioc a b) :=
    (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hasSum_sq_fourierCoeffOn hab ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hsq)

def yCoef (c : Params) (f : Field) (t : ℝ) (m : ℤ) (x : ℝ) : ℂ :=
  fourierCoeffOn c.period_pos (fun y => (f t x y : ℂ)) m

def signedWave (c : Params) (m : ℤ) := 2*π*m/c.Ly

theorem y_parseval (c : Params) (hf : Continuous (f t x)) :
    HasSum (fun m => ‖yCoef c f t m x‖^2) (zonal c (f*f) t x) := by
  have h := parseval c.period_pos (Complex.continuous_ofReal.comp hf).continuousOn
  simpa only [Function.comp_apply,Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sub_zero,inv_mul_eq_div, zonal,Pi.mul_apply,← sq,yCoef] using! h

theorem y_zero (c : Params) (f : Field) (t x : ℝ) :
    yCoef c f t 0 x = ↑(zonal c f t x) := by
  rw [yCoef,fourierCoeffOn_eq_integral]
  simp only [sub_zero, neg_zero, fourier_zero, one_smul, Complex.real_smul,
    zonal,Complex.ofReal_div,Complex.ofReal_one, intervalIntegral.integral_ofReal]
  ring

theorem coeff_deriv {a b : ℝ} (hab : a < b) {F H : ℝ → ℂ}
    (hc : ContinuousOn F (Icc a b)) (hd : ContinuousOn H (Icc a b))
    (hper : F b = F a)
    (hD : ∀ y ∈ Ioo a b, HasDerivWithinAt F (H y) (Ioi y) y) (hm : m ≠ 0) :
    fourierCoeffOn hab H m =
      (2*(π:ℂ)*Complex.I*m / (↑(b-a):ℂ)) * fourierCoeffOn hab F m := by
  have hl : (↑(b-a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hab).ne'
  have hi := Complex.I_ne_zero
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hm' : (m:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [fourierCoeffOn_of_hasDeriv_right (f := F) (f' := H) hab hm (by rwa [uIcc_of_le hab.le])
    (by rw [min_eq_left hab.le, max_eq_right hab.le]; exact hD)
    (hd.intervalIntegrable_of_Icc hab.le), hper, sub_self, mul_zero,zero_sub,
    ← Complex.ofReal_sub]
  field_simp

theorem y_dy (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (hm : m ≠ 0) :
    yCoef c (dy f) t m x = ((signedWave c m:ℂ) * Complex.I) * yCoef c f t m x := by
  have hp : f t x c.Ly = f t x 0 := by simpa using pf t ht x hx 0
  have he := coeff_deriv c.period_pos
    (F := fun y => (f t x y : ℂ)) (H := fun y => (dy f t x y : ℂ))
    (Complex.continuous_ofReal.comp (hf.around ht hx)).continuousOn
    (Complex.continuous_ofReal.comp (hf.dy.around ht hx)).continuousOn
    (by simp [hp]) (fun y _ => (hf.hasDy ht hx y).ofReal_comp.hasDerivWithinAt) hm
  unfold yCoef signedWave
  rw [he,sub_zero]
  push_cast
  ring

theorem y_dy_zero (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) : yCoef c (dy f) t 0 x = 0 := by
  rw [y_zero,zonal, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf.hasDy ht hx y)
    ((hf.dy.around ht hx).intervalIntegrable 0 c.Ly)]
  simp [show f t x c.Ly = f t x 0 by simpa using pf t ht x hx 0]

theorem fluct_around (c : Params) (hf : Continuous (f t x)) : Continuous (fluct c f t x) :=
  hf.sub continuous_const

theorem y_fluct (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (hm : m ≠ 0) :
    yCoef c (fluct c f) t m x = yCoef c f t m x := by
  have he := coeff_deriv c.period_pos
    (F := fun y => (fluct c f t x y : ℂ)) (H := fun y => (dy f t x y : ℂ))
    (Complex.continuous_ofReal.comp (fluct_around c (hf.around ht hx))).continuousOn
    (Complex.continuous_ofReal.comp (hf.dy.around ht hx)).continuousOn
    (by simp [fluct,show f t x c.Ly = f t x 0 by simpa using pf t ht x hx 0])
    (fun y _ => ((hf.hasDy ht hx y).sub_const (zonal c f t x)).ofReal_comp.hasDerivWithinAt) hm
  have ha : (2*(π:ℂ)*Complex.I*m / ↑(c.Ly-0)) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hm)) (Complex.ofReal_ne_zero.mpr ?_)
    simpa using c.period_pos.ne'
  apply mul_left_cancel₀ ha
  unfold yCoef
  rw [← he]
  exact coeff_deriv c.period_pos
    (Complex.continuous_ofReal.comp (hf.around ht hx)).continuousOn
    (Complex.continuous_ofReal.comp (hf.dy.around ht hx)).continuousOn
    (by simp [show f t x c.Ly = f t x 0 by simpa using pf t ht x hx 0])
    (fun y _ => (hf.hasDy ht hx y).ofReal_comp.hasDerivWithinAt) hm

end Transport.Proofs.Channel
