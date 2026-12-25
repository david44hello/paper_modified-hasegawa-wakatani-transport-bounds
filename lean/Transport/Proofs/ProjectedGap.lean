/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ProjectedDerivative
import Transport.Proofs.PeriodicGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section
noncomputable section
open Set Real MeasureTheory
namespace Transport.Proofs
open Layers

variable {c : Params} {f : Field} {t T : ℝ}

theorem projected_radial_sharp (c : Params) (hf : smooth f) (hw : WallZero f) (ht : 0 ≤ t) :
    π^2 * normSq c (fluct c f) t ≤ normSq c (fluct c (dx f)) t := by
  have h1 := (fluct_regular hf.cont c).prod (fluct_regular hf.cont c)
  have h2 := (fluct_regular hf.dx.cont c).prod (fluct_regular hf.dx.cont c)
  rw [normSq,normSq,regular_rev h1 c ht, regular_rev h2 c ht, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ c.period_pos.le
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on c.period_pos.le
    ((radial_int c zero_le_one (Subset.refl _) h1 ht).const_mul _)
    (radial_int c zero_le_one (Subset.refl _) h2 ht)
  intro y _
  have hw' (x : ℝ) (hx : x ∈ ({0,1} : Set ℝ)) : fluct c f t x y = 0 := by
    simp [fluct, zonal,show f t x = (fun _ => 0) from funext (hw t ht x hx)]
  have hb := radial_both zero_lt_one
    (f := fun r => fluct c f t r y) (g := fun r => fluct c (dx f) t r y)
    (fun _ hx => fluct_dx hf c ht hx y) (regular_radial (fluct_regular hf.dx.cont c) ht y)
    (hw' 0 (by simp)) (hw' 1 (by simp))
  simp only [Pi.mul_apply, ← sq, sub_zero,one_pow] at hb ⊢
  have hp := Real.pi_pos
  field_simp at hb ⊢
  linarith

theorem projected_radial (c : Params) (hf : smooth f) (hw : WallZero f) (ht : 0 ≤ t) :
    π^2 * normSq c (fluct c f) t ≤ normSq c (dx f) t :=
  (projected_radial_sharp c hf hw ht).trans (projected_le c hf.dx.cont ht)

theorem projected_periodic (hf : smooth f) (hp : PeriodicY c f) (ht : 0 ≤ t) :
    (2*π/c.Ly)^2 * normSq c (fluct c f) t ≤ normSq c (dy f) t := by
  have h1 := (fluct_regular hf.cont c).prod (fluct_regular hf.cont c)
  have h2 := (hf.dy.mul hf.dy).cont
  rw [normSq,normSq,mean,mean, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    (((zonal_radial h1 c ht).intervalIntegrable_of_Icc zero_le_one).const_mul _)
    ((zonal_radial h2 c ht).intervalIntegrable_of_Icc zero_le_one)
  intro x hx
  have hper : Function.Periodic (fluct c f t x) c.Ly := by
    intro y
    unfold fluct
    rw [hp t ht x hx y]
  have h := periodic_gap c.period_pos hper (hp.dy t ht x hx) (fluct_dy hf c ht hx)
    (hf.dy.around ht hx) (fluct_integral c (hf.around ht hx))
  simp only [zonal, Pi.mul_apply, ← sq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h c.period_pos.le

theorem projected_gap (hf : smooth f) (hw : WallZero f) (hp : PeriodicY c f) (ht : 0 ≤ t) :
    c.κ^2 * normSq c (fluct c f) t ≤ gradSq c f t := by
  rw [Params.κ, Real.sq_sqrt (by positivity), add_mul]
  exact add_le_add (projected_radial c hf hw ht) (projected_periodic hf hp ht)

theorem projected_rms (hf : smooth f) (hw : WallZero f) (hp : PeriodicY c f) (hT : 0 < T) :
    rms c (fluct c f) T ≤ √(avg (gradSq c f) T)/c.κ := by
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  have hh := avg_mono ((fluct_norm_cont hf c).const_mul (c.κ^2))
    (grad_cont hf c) (fun _ ht => projected_gap hf hw hp ht.le) hT
  rw [avg_mul] at hh
  rw [le_div_iff₀' hk]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,rms_sq c _ hT]
  exact hh

end Transport.Proofs
end
