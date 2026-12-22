/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Lyapunov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
namespace Transport.Proofs
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

/-- Perturbation PV with its zonal part included. -/
def disturbance (u : Fields) := u.ζ-u.n

theorem smooth_disturbance (hu : Solution c u .stressFree) : smooth (disturbance u) :=
  hu.potential_smooth.lap.sub hu.density_smooth
theorem wall_disturbance (hu : Solution c u .stressFree) : WallZero (disturbance u) :=
  wall_sub (zeta_wall hu) hu.zeroN
theorem periodic_disturbance (hu : Solution c u .stressFree) : PeriodicY c (disturbance u) :=
  hu.periodicφ.lap.sub hu.periodicN

private theorem mean_periodic_self (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    mean c (dy f * f) t = 0 := by
  have h := parts_y hf hf pf pf ht
  rw [mul_comm f] at h
  linarith

theorem vorticity_no_flux (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    mean c (u.ζ * dy u.φ) t = 0 := by
  have hp := hu.potential_smooth
  have hper := hu.periodicφ
  have hx : mean c (dx (dy u.φ) * dx u.φ) t = mean c (dy (dx u.φ) * dx u.φ) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,hp.dxdy ht (Ioo_subset_Icc_self hx) y]
  rw [mul_comm u.ζ, Fields.ζ,green hp.dy hp hper.dy hper (hu.zeroφ.dy.mul _) ht,hx,
    mean_periodic_self hp.dx hper.dx ht,mean_periodic_self hp.dy hper.dy ht]
  norm_num

theorem disturbance_flux (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    mean c (disturbance u * dy u.φ) t = flux c u t := by
  have hp := hu.potential_smooth
  have hz : smooth u.ζ := hp.lap
  rw [disturbance,sub_mul,mean_sub (hz.mul hp.dy) (hu.density_smooth.mul hp.dy) c ht,
    vorticity_no_flux hu ht,zero_sub,flux,mean_neg]

theorem disturbance_eq (hu : Solution c u .stressFree) (he : c.μ = c.D) (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    dt (disturbance u) t x y + jac u.φ (disturbance u) t x y =
      c.D*lap (disturbance u) t x y + c.G*dy u.φ t x y := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hn := hu.density_smooth
  have hc := Ioo_subset_Icc_self hx
  have hv := hu.vorticity t ht x hx y
  rw [he] at hv
  have hd := hu.density t ht x hx y
  unfold disturbance jac
  unfold jac at hv hd
  rw [dt_sub hz hn ht.le hc, dx_sub hz hn ht.le hc, dy_sub hz hn ht.le hc,lap_sub hz hn ht.le hc]
  linarith only [hv,hd]

theorem disturbance_balance (hu : Solution c u .stressFree) (he : c.μ = c.D) (ht : 0 < t) :
    mean c (disturbance u * dt (disturbance u)) t =
      c.G*flux c u t - c.D*gradSq c (disturbance u) t := by
  have h := smooth_disturbance hu
  have hp := hu.potential_smooth
  have hh := periodic_disturbance hu
  have h0 := wall_disturbance hu
  let q := disturbance u
  have ha : mean c (q*dt q + q*jac u.φ q) t =
      mean c (c.D • (q*lap q) + c.G • (q*dy u.φ)) t := by
    apply mean_congr
    intro x hx y
    simp only [q,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    rw [← mul_add, disturbance_eq hu he ht hx]
    ring
  unfold q at ha
  rw [mean_add (h.mul h.dt) (h.mul (hp.jac h)) c ht.le,
    mean_jac_zero_right hp h hu.periodicφ hh h0 ht.le,
    mean_add ((h.mul h.lap).smul _) ((h.mul hp.dy).smul _) c ht.le,mean_smul,mean_smul,
    green_self h hh h0 ht.le,disturbance_flux hu ht.le] at ha
  linarith only [ha]

end Transport.Proofs
