/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Green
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

/-- Smooth expression for the projected resistive coupling. -/
def force (c : Params) (u : Fields) : Field :=
  dt u.ζ + jac u.φ u.ζ - c.μ • lap u.ζ

theorem force_smooth (hu : Solution c u wall) : smooth (force c u) := by
  have h := hu.potential_smooth
  exact (h.lap.dt.add (h.jac h.lap)).sub (h.lap.lap.smul _)

theorem force_eq (hu : Solution c u wall) (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    force c u t x y = c.α * fluct c (u.φ - u.n) t x y := by
  simp only [force, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hu.vorticity t ht x hx y, add_sub_cancel_right]

theorem density_balance (hu : Solution c u wall) (ht : 0 < t) :
    mean c (u.n * dt u.n) t =
      mean c (u.n * force c u) t - c.D*gradSq c u.n t + c.G*flux c u t := by
  have h := hu.density_smooth
  have p := hu.potential_smooth
  have he : mean c (u.n * dt u.n + u.n * jac u.φ u.n) t =
      mean c (u.n * force c u + c.D • (u.n*lap u.n) - c.G • (u.n*dy u.φ)) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      force_eq hu ht hx]
    have heq := hu.density t ht x hx y
    rw [← mul_add, heq]
    ring
  rw [mean_add (h.mul h.dt) (h.mul (p.jac h)) c ht.le,
    mean_jac_zero_right p h hu.periodicφ hu.periodicN hu.zeroN ht.le,
    mean_sub ((h.mul (force_smooth hu)).add ((h.mul h.lap).smul _))
      ((h.mul p.dy).smul _) c ht.le,
    mean_add (h.mul (force_smooth hu)) ((h.mul h.lap).smul _) c ht.le,
    mean_smul, mean_smul, green_self h hu.periodicN hu.zeroN ht.le] at he
  rw [flux,mean_neg]
  linarith only [he]

theorem kinetic_balance (hu : Solution c u wall) (ht : 0 < t) :
    mean c (u.φ * dt u.ζ) t = mean c (u.φ * force c u) t + c.μ*normSq c u.ζ t := by
  have h := hu.potential_smooth
  have p := hu.periodicφ
  have hz : smooth u.ζ := h.lap
  have hp : PeriodicY c u.ζ := p.lap
  have hw : WallZero (u.ζ * dx u.φ) := by
    intro t ht x hx y
    have hh := (hu.boundary t ht x hx y).2.2
    cases wall with
    | stressFree => exact mul_eq_zero.mpr (Or.inl hh)
    | noSlip => exact mul_eq_zero.mpr (Or.inr hh)
  have hg : mean c (u.φ * lap u.ζ) t = normSq c u.ζ t := by
    change _ = mean c (u.ζ * lap u.φ) t
    rw [green h hz p hp (hu.zeroφ.mul _) ht.le, green hz h hp p hw ht.le,
      mul_comm (dx u.φ),mul_comm (dy u.φ)]
  have he : mean c (u.φ * force c u) t =
      mean c (u.φ * dt u.ζ + u.φ * jac u.φ u.ζ - c.μ • (u.φ * lap u.ζ)) t := by
    apply mean_congr
    intro x _ y
    simp only [force, Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [mean_sub ((h.mul hz.dt).add (h.mul (h.jac hz))) ((h.mul hz.lap).smul _) c ht.le,
    mean_add (h.mul hz.dt) (h.mul (h.jac hz)) c ht.le,
    mean_jac_zero h hz p hp hu.zeroφ ht.le, mean_smul, hg] at he
  linarith only [he]

private theorem projection_aux (hu : Solution c u wall) (ht : 0 < t) :
    normSq c (force c u) t = c.α * mean c ((u.φ-u.n)*force c u) t := by
  rw [← mean_smul, normSq]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  let d := u.φ-u.n
  let A := zonal c d t x
  let R := force c u t x
  have hd := (hu.potential_smooth.sub hu.density_smooth).around ht.le (Ioo_subset_Icc_self hx)
  have hr : Continuous R := (force_smooth hu).around ht.le (Ioo_subset_Icc_self hx)
  have he (y : ℝ) : R y = c.α * (d t x y - A) := force_eq hu ht hx y
  have hzero : (∫ y in (0:ℝ)..c.Ly, R y) = 0 := by
    rw [show R = (fun y => c.α * (d t x y - A)) from funext he,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (hd.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const]
    have hL := c.period_pos
    simp only [A,d,zonal,sub_zero,smul_eq_mul,mul_div_cancel₀ _ hL.ne',sub_self,mul_zero]
  have hid : (fun y => R y * R y) =
      (fun y => c.α * (d t x y * R y) - (c.α*A)*R y) := by
    funext y
    simp only [he]
    ring
  change (∫ y in (0:ℝ)..c.Ly, R y * R y)/c.Ly =
    (∫ y in (0:ℝ)..c.Ly, c.α * (d t x y * R y))/c.Ly
  have h₁ : Continuous (fun y => c.α * (d t x y * R y)) := continuous_const.mul (hd.mul hr)
  have h₂ : Continuous (fun y => (c.α*A)*R y) := continuous_const.mul hr
  rw [hid, intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero]

theorem projection (hu : Solution c u wall) (ht : 0 < t) :
    normSq c (force c u) t = c.α *
      (mean c (u.φ*force c u) t - mean c (u.n*force c u) t) := by
  rw [projection_aux hu ht, sub_mul,
    mean_sub (hu.potential_smooth.mul (force_smooth hu))
      (hu.density_smooth.mul (force_smooth hu)) c ht.le]

theorem dissipation_nonneg (hu : Solution c u wall) (ht : 0 < t) :
    mean c (u.n*force c u) t ≤ mean c (u.φ*force c u) t := by
  rcases c.coupling_nonneg.eq_or_lt with ha | ha
  · have h (f : Field) : mean c (f*force c u) t = mean c 0 t := by
      apply mean_congr
      intro x hx y
      simp [force_eq hu ht hx y,← ha]
    rw [h,h]
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ ha
    rw [← projection hu ht]
    exact normSq_nonneg _ _ _

theorem energy_deriv (hu : Solution c u wall) (ht : 0 < t) :
    HasDerivAt (energy c u)
      (c.G*flux c u t - c.D*gradSq c u.n t - c.μ*normSq c u.ζ t +
        (mean c (u.n * force c u) t - mean c (u.φ * force c u) t)) t := by
  have hd := ((norm_deriv hu.density_smooth c ht).add
    (grad_deriv hu.potential_smooth hu.periodicφ hu.zeroφ ht)).div_const 2
  convert! hd using 1
  change _ = (2 * mean c (u.n*dt u.n) t + -(2*mean c (u.φ*dt u.ζ) t))/2
  rw [density_balance hu ht, kinetic_balance hu ht]
  ring

theorem energy_cont (hu : Solution c u wall) : ContinuousOn (energy c u) (Ici 0) := by
  have h := hu.potential_smooth
  have g := hu.density_smooth
  exact ((g.mul g).mean_cont c |>.add
    (((h.dx.mul h.dx).mean_cont c).add ((h.dy.mul h.dy).mean_cont c))).div_const 2

theorem flux_cont (hu : Solution c u wall) : ContinuousOn (flux c u) (Ici 0) :=
  (hu.density_smooth.mul hu.potential_smooth.dy).neg.mean_cont c

end Proofs
end Transport
