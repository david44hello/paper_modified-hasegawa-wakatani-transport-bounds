/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeakTesting
public import Transport.Proofs.WeakSquares
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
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

namespace WeakLift
open Lifted
variable {A t T : ℝ} {c : Params} {u : Fields} {τ d p b : ℝ → ℝ} {f : Field}

lemma slope_split (c : Params) (h : Trace A τ d) (hf : smooth f) (ht : 0 ≤ t) :
    mean c (radialWeight (Lifted.slope A d) f) t =
      mean c (radialWeight d f) t + A*mean c f t := by
  have hh := zonal_radial hf.cont c ht
  rw [weight_eq,weight_eq,mean]
  simp only [Lifted.slope,add_mul]
  rw [intervalIntegral.integral_add (product_int h.integrable hh)
    (product_int (continuousOn_const (c := A)).integrableOn_Icc hh),
    intervalIntegral.integral_const_mul]

lemma drift_eq {wall : Wall} (hu : Solution c u wall) (h : Trace A τ d) (hf : smooth f) (ht : 0 ≤ t) :
    drift c u f d b t =
      A*mean c (f * dy u.φ) t - mean c (radialWeight (Lifted.slope A d) (f * dy u.φ)) t := by
  rw [slope_split c h (hf.mul hu.potential_smooth.dy) ht,show ∀ a b : ℝ, a - (b+a) = -b from fun a b => by ring]
  unfold drift
  rw [← mean_neg c (radialWeight d (f * dy u.φ))]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  have hh := Ioo_subset_Icc_self hx
  have h1 : IntervalIntegrable (fun y => f t x y * dy u.φ t x y) volume 0 c.Ly :=
    ((hf.mul hu.potential_smooth.dy).around ht hh).intervalIntegrable _ _
  have h2 := ((hu.potential_smooth.dy.around ht hh).const_mul (b x)).intervalIntegrable
    (μ := volume) 0 c.Ly
  have hz := Layers.around_zero hu.potential_smooth hu.periodicφ ht hh
  have hzero : (∫ y in (0:ℝ)..c.Ly, dy u.φ t x y) = 0 := by
    exact (div_eq_zero_iff.mp hz).resolve_right c.period_pos.ne'
  simp only [zonal,radialWeight,shifted,Pi.mul_apply,Pi.neg_apply,Pi.sub_apply,radial,mul_neg,
    sub_mul,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h1 h2,hzero,mul_zero,sub_zero]

lemma cross_eq (c : Params) (h : Trace A τ d) (hf : smooth f) (hw : WallZero f) (ht : 0 ≤ t) :
    cross c f d (Lifted.slope A d) t =
      mean c (radialWeight (Lifted.slope A d) (dx f)) t - (cost d-A^2) := by
  rw [slope_split c h hf.dx ht,mean_dx_zero hf hw c ht,mul_zero,add_zero,cross,weight_eq,weight_eq]
  have hz (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      zonal c (dx f - radial (Lifted.slope A d)) t x =
        zonal c (dx f) t x - (d x + A) := by
    have hi := (hf.dx.around ht (Ioo_subset_Icc_self hx)).intervalIntegrable (μ := volume) 0 c.Ly
    simp only [zonal,Pi.sub_apply,radial,Lifted.slope,intervalIntegral.integral_sub hi
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,sub_zero,sub_div,
      mul_div_cancel_left₀ _ c.period_pos.ne']
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr h.square
  have ha := ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    h.integrable).const_mul A
  have hm := product_int h.integrable (zonal_radial hf.dx.cont c ht)
  calc
    _ = ∫ x in (0:ℝ)..1, d x*zonal c (dx f) t x - (d x^2 + A*d x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      simp only [hz x hx]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub hm (hd.add ha),intervalIntegral.integral_add hd ha,
        intervalIntegral.integral_const_mul,int_d h,cost]
      ring

end WeakLift

end Transport.Proofs
end
