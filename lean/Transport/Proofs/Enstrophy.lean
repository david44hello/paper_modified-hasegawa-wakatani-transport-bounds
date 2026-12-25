/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ClipLimit
public import Transport.Proofs.ProjectedParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Transport.Proofs

variable {c : Params} {u : Fields} {t x T : ℝ}

theorem zeta_zero (hu : Solution c u .stressFree) : WallZero u.ζ :=
  fun t ht x hx y => (hu.boundary t ht x hx y).2.2

theorem fluctuating_pv (hu : Solution c u .stressFree) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    fluct c (u.pv c) t x y = fluct c u.ζ t x y - fluct c u.n t x y := by
  have hq : u.pv c = u.ζ-u.n-base c := by
    change u.ζ - (base c + u.n) = _
    rw [add_comm, ← sub_sub]
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hn := hu.density_smooth
  have hp := c.period_pos
  rw [hq, fluct_sub_eq c (hz.sub hn).cont (base_smooth c).cont ht hx,
    fluct_sub_eq c hz.cont hn.cont ht hx]
  have hb : fluct c (base c) t x y = 0 := by
    simp only [fluct,zonal,base,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      mul_div_cancel_left₀ _ hp.ne',sub_self]
  rw [hb,sub_zero]

theorem enstrophy_force (hu : Solution c u .stressFree) (ht : 0 < t) :
    mean c (u.ζ * force c u) t ≤
      c.α * (mean c (fluct c (u.pv c) * fluct c u.ζ) t - normSq c (fluct c u.ζ) t) := by
  have hp := hu.potential_smooth
  have hz : smooth u.ζ := hp.lap
  have hq := pv_smooth hu
  have hr := fluct_regular hp.cont c
  have hs := fluct_regular hz.cont c
  have hb := fluct_regular hq.cont c
  have he : mean c (u.ζ * force c u) t =
      mean c (c.α • (u.ζ * fluct c u.φ - (u.ζ * fluct c u.ζ - u.ζ * fluct c (u.pv c)))) t := by
    apply mean_congr
    intro x hx y
    have hx' := Ioo_subset_Icc_self hx
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,force_eq hu ht hx,
      fluct_sub_eq c hp.cont hu.density_smooth.cont ht.le hx',fluctuating_pv hu ht.le hx']
    ring
  rw [he,mean_smul,regular_sub (Regular.prod hz.cont hr)
    ((Regular.prod hz.cont hs).diff (Regular.prod hz.cont hb)) c ht.le,
    regular_sub (Regular.prod hz.cont hs) (Regular.prod hz.cont hb) c ht.le,
    projected_mean c hz.cont hz.cont ht.le, projected_mean c hz.cont hq.cont ht.le,
    mul_comm (fluct c u.ζ) (fluct c (u.pv c)), normSq]
  have hneg : mean c (u.ζ * fluct c u.φ) t ≤ 0 :=
    projected_lap hp hu.periodicφ hu.zeroφ ht.le
  apply mul_le_mul_of_nonneg_left _ c.coupling_nonneg
  linarith only [hneg]

theorem enstrophy_rate (hu : Solution c u .stressFree) (ht : 0 < t) :
    HasDerivAt (normSq c u.ζ)
      (2 * (mean c (u.ζ * force c u) t - c.μ * gradSq c u.ζ t)) t := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hp : PeriodicY c u.ζ := hu.periodicφ.lap
  have hj := hu.potential_smooth.jac hz
  have hf : u.ζ * force c u =
      u.ζ * dt u.ζ + u.ζ * jac u.φ u.ζ - c.μ • (u.ζ * lap u.ζ) := by
    unfold force
    rw [mul_sub,mul_add,mul_smul_comm]
  rw [hf,mean_sub ((hz.mul hz.dt).add (hz.mul hj)) ((hz.mul hz.lap).smul _) c ht.le,
    mean_add (hz.mul hz.dt) (hz.mul hj) c ht.le,
    mean_jac_zero_right hu.potential_smooth hz hu.periodicφ hp (zeta_zero hu) ht.le,
    mean_smul,green_self hz hp (zeta_zero hu) ht.le]
  convert! norm_deriv hz c ht using 1
  ring

theorem enstrophy_window (hu : Solution c u .stressFree) (hT : 0 < T) :
    c.μ * gradRms c u.ζ T ^ 2 + c.α * rms c (fluct c u.ζ) T ^ 2 ≤
      c.α*rms c (fluct c (u.pv c)) T*rms c (fluct c u.ζ) T + (normSq c u.ζ 0/2)/T := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hq := pv_smooth hu
  have hw := (hz.mul (force_smooth hu)).mean_cont c
  have hd := (grad_cont hz c).const_mul c.μ
  have hl : ContinuousOn (fun t => mean c (u.ζ*force c u) t - c.μ * gradSq c u.ζ t) (Ici 0) :=
    hw.sub hd
  have hv : avg (fun t => 2 * (mean c (u.ζ*force c u) t - c.μ * gradSq c u.ζ t)) T =
      (normSq c u.ζ T - normSq c u.ζ 0)/T := by
    rw [avg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      ((norm_cont hz c).mono Icc_subset_Ici_self)
      (fun _ hx => enstrophy_rate hu hx.1) (time_int (hl.const_mul _) hT)]
  rw [avg_mul, avg_sub hw hd hT, avg_mul, sub_div] at hv
  have h1 := fluct_regular hq.cont c
  have h2 := fluct_regular hz.cont c
  have hc := regular_mean_cont (h1.prod h2) c
  have ha := fluct_norm_cont hz c
  have hb : ContinuousOn (fun t => mean c (fluct c (u.pv c) * fluct c u.ζ) t -
      normSq c (fluct c u.ζ) t) (Ici 0) := hc.sub ha
  have hi := avg_mono hw (hb.const_mul c.α) (fun t ht => enstrophy_force hu ht) hT
  rw [avg_mul,avg_sub hc ha hT] at hi
  change avg (mean c (u.ζ * force c u)) T ≤ c.α *
    (corr c (fluct c (u.pv c)) (fluct c u.ζ) T - corr c (fluct c u.ζ) (fluct c u.ζ) T) at hi
  rw [gradRms_sq c _ hT, rms_sq c _ hT, show (normSq c u.ζ 0/2)/T = normSq c u.ζ 0/T/2 by ring]
  linarith only [hi,hv,div_nonneg (normSq_nonneg c u.ζ T) hT.le,
    mul_le_mul_of_nonneg_left (corr_le c h1 h2 hT) c.coupling_nonneg]

end Transport.Proofs
end
