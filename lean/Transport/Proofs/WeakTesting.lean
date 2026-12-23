/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeakRadial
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

variable {v : Field}

lemma add_weight (c : Params) (hb : ContinuousOn b (Icc 0 1)) (hf : smooth f) (hv : smooth v)
    (ht : 0 ≤ t) :
    mean c (radialWeight b (f+v)) t =
      mean c (radialWeight b f) t + mean c (radialWeight b v) t := by
  change mean c (radial b * (f+v)) t = _
  rw [mul_add,regular_add ((radial_regular hb).prod hf.cont)
    ((radial_regular hb).prod hv.cont) c ht]
  rfl

lemma smul_weight (c : Params) (b : ℝ → ℝ) (a : ℝ) (f : Field) (t : ℝ) :
    mean c (radialWeight b (a • f)) t = a*mean c (radialWeight b f) t := by
  change mean c (radial b * (a • f)) t = _
  rw [mul_smul_comm,mean_smul]
  rfl

lemma vanish_y (p : ℝ → ℝ) (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    mean c (radialWeight p (dy f)) t = 0 := by
  rw [weight_eq]
  calc
    _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      simp only [Layers.around_zero hf pf ht (Ioo_subset_Icc_self hx),mul_zero]
    _ = 0 := by simp

lemma test_lap (h : Trace A τ d) (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    mean c (radialWeight (offset A τ) (lap f)) t =
      -mean c (radialWeight (Lifted.slope A d) (dx f)) t := by
  change mean c (radialWeight (offset A τ) (dx (dx f)+dy (dy f))) t = _
  rw [add_weight c (offset_cont h) hf.dx.dx hf.dy.dy ht,
    vanish_y _ hf.dy pf.dy ht,add_zero,weight_parts c h hf.dx ht]

lemma test_advect {wall : Wall} (hu : Solution c u wall) (h : Trace A τ d) (hf : smooth f)
    (pf : PeriodicY c f) (ht : 0 ≤ t) :
    mean c (radialWeight (offset A τ) (jac u.φ f)) t =
      mean c (radialWeight (Lifted.slope A d) (f*dy u.φ)) t := by
  have hp := hu.potential_smooth
  have he : mean c (radialWeight (offset A τ) (jac u.φ f + dx (f*dy u.φ))) t =
      mean c (radialWeight (offset A τ) (dy (f*dx u.φ))) t := by
    apply mean_congr
    intro x hx y
    have hh := Ioo_subset_Icc_self hx
    simp only [radialWeight,Pi.add_apply,jac,dx_mul hf hp.dy ht hh,
      dy_mul hf hp.dx ht hh,hp.dxdy ht hh]
    ring
  rw [add_weight c (offset_cont h) (hp.jac hf) (hf.mul hp.dy).dx ht,
    weight_parts c h (hf.mul hp.dy) ht,
    vanish_y _ (hf.mul hp.dx) (pf.mul hu.periodicφ.dx) ht] at he
  linarith only [he]

def momentRate (c : Params) (u : Fields) (f : Field) (g : ℝ → ℝ) (t : ℝ) :=
  -mean c (radialWeight g (f*dy u.φ)) t - c.D * mean c (radialWeight g (dx f)) t

lemma moment_test {wall : Wall} (hu : Solution c u wall) (h : Trace A τ d) (hf : smooth f)
    (pf : PeriodicY c f) (hv : smooth v) (ht : 0 < t)
    (hv0 : mean c (radialWeight (offset A τ) v) t = 0)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
      dt f t x y + jac u.φ f t x y = c.D * lap f t x y + v t x y) :
    HasDerivAt (mean c (radialWeight (offset A τ) f))
      (momentRate c u f (Lifted.slope A d) t) t := by
  have hb := offset_cont h
  have hs : mean c (radialWeight (offset A τ) (dt f + jac u.φ f)) t =
      mean c (radialWeight (offset A τ) (c.D • lap f + v)) t := by
    apply mean_congr
    intro x hx y
    simp only [radialWeight,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he x hx]
  rw [add_weight c hb hf.dt (hu.potential_smooth.jac hf) ht.le,
    add_weight c hb (hf.lap.smul _) hv ht.le, hv0, smul_weight, test_lap h hf pf ht.le,
    test_advect hu h hf pf ht.le] at hs
  convert! weight_time c hb hf ht using 1
  unfold momentRate
  linarith only [hs]

lemma inner_force {wall : Wall} (hu : Solution c u wall) (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : zonal c (force c u) t x = 0 := by
  have hp := (hu.potential_smooth.sub hu.density_smooth).around ht.le (Ioo_subset_Icc_self hx)
  have he : force c u t x = fun y => c.α*((u.φ-u.n) t x y - zonal c (u.φ-u.n) t x) :=
    funext (force_eq hu ht hx)
  unfold zonal
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (hp.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const]
  simp only [zonal,sub_zero,smul_eq_mul,mul_div_cancel₀ _ c.period_pos.ne',sub_self,mul_zero,zero_div]

lemma density_test {wall : Wall} (hu : Solution c u wall) (h : Trace c.G τ d) (ht : 0 < t) :
    HasDerivAt (mean c (radialWeight (offset c.G τ) u.n))
      (momentRate c u u.n (Lifted.slope c.G d) t) t := by
  have hp := hu.potential_smooth
  apply moment_test hu h hu.density_smooth hu.periodicN
    ((force_smooth hu).add (hp.dy.smul (-c.G))) ht
  · rw [add_weight c (offset_cont h) (force_smooth hu) (hp.dy.smul _) ht.le,smul_weight,
      vanish_y _ hp hu.periodicφ ht.le,mul_zero,add_zero,weight_eq]
    calc
      _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro x hx
        simp only [inner_force hu ht hx,mul_zero]
      _ = 0 := by simp
  · intro x hx y
    rw [hu.density t ht x hx y]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,force_eq hu ht hx]
    ring

lemma pv_test (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (h : Trace (-c.G) τ d) (ht : 0 < t) :
    HasDerivAt (mean c (radialWeight (offset (-c.G) τ) (disturbance u)))
      (momentRate c u (disturbance u) (Lifted.slope (-c.G) d) t) t := by
  have hp := hu.potential_smooth
  apply moment_test hu h (smooth_disturbance hu) (periodic_disturbance hu) (hp.dy.smul c.G) ht
  · rw [smul_weight,vanish_y _ hp hu.periodicφ ht.le,mul_zero]
  · exact fun _ hx y => disturbance_eq hu he ht hx y

end WeakLift

end Transport.Proofs
end
