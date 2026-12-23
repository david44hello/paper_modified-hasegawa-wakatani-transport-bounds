/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Lifted
public import Transport.Proofs.MasterWindow
public import Transport.Proofs.ChannelLift
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs

variable {c : Params} {u : Fields} {t T : ℝ}

lemma integrate_rate {F H : ℝ → ℝ} (hc : ContinuousOn F (Ici 0))
    (hh : ContinuousOn H (Ici 0)) (hd : ∀ t > 0, HasDerivAt F (H t) t) (hT : 0 < T) :
    avg H T = (F T-F 0)/T := by
  rw [avg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hc.mono Icc_subset_Ici_self) (fun _ h => hd _ h.1) (time_int hh hT)]

lemma avg_sub_fn {F H : ℝ → ℝ} (hf : ContinuousOn F (Ici 0))
    (hh : ContinuousOn H (Ici 0)) (hT : 0 < T) :
    avg (F-H) T = avg F T - avg H T := avg_sub hf hh hT

lemma mismatch_cont (hu : Solution c u .stressFree) :
    ContinuousOn (normSq c (Lifted.w c u)) (Ici 0) := by
  have hw := (fluct_regular hu.density_smooth.cont c).diff (fluct_regular hu.potential_smooth.cont c)
  exact regular_mean_cont (hw.prod hw) c

theorem kinetic_density_tests (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => gradSq c u.φ s / 2)
      (-c.μ*normSq c u.ζ t + c.α*mean c (fluct c u.φ * Lifted.w c u) t) t ∧
    HasDerivAt (fun s => normSq c u.n s / 2)
      (c.G*flux c u t - c.D*gradSq c u.n t - c.α*mean c (fluct c u.n * Lifted.w c u) t) t := by
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have hs : fluct c u.φ - fluct c u.n = -Lifted.w c u := (neg_sub _ _).symm
  constructor
  · convert! (grad_deriv hp hu.periodicφ hu.zeroφ ht).div_const 2 using 1
    change _ = -(2 * mean c (u.φ * dt u.ζ) t)/2
    rw [kinetic_balance hu ht,Master.force_pair hu hp ht,hs,mul_neg,mean_neg]
    ring
  · convert! (norm_deriv hn c ht).div_const 2 using 1
    rw [density_balance hu ht,Master.force_pair hu hn ht,hs,mul_neg,mean_neg]
    ring

theorem perturbation_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (energy c u)
      (c.G*flux c u t - c.D*gradSq c u.n t - c.μ*normSq c u.ζ t -
        c.α*normSq c (Lifted.w c u) t) t := by
  have hw := Master.force_kinetic hu ht 1
  rw [one_mul,one_smul] at hw
  have h := energy_deriv hu ht
  rw [hw] at h
  convert! h using 1
  unfold Lifted.w normSq
  ring

theorem perturbation_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    c.D*avg (gradSq c u.n) T + c.μ*avg (normSq c u.ζ) T +
      c.α*avg (normSq c (Lifted.w c u)) T =
      c.G*avg (flux c u) T + (energy c u 0-energy c u T)/T ∧
    c.D*avg (gradSq c u.n) T ≤ c.G*avg (flux c u) T + energy c u 0/T := by
  have hf := (flux_cont hu).const_mul c.G
  have hd := (grad_cont hu.density_smooth c).const_mul c.D
  have hz : ContinuousOn (fun t => c.μ*normSq c u.ζ t) (Ici 0) :=
    (norm_cont hu.potential_smooth.lap c).const_mul _
  have hw := (mismatch_cont hu).const_mul c.α
  have hi := integrate_rate (energy_cont hu) (((hf.sub hd).sub hz).sub hw)
    (perturbation_rate c u hu) hT
  rw [avg_sub_fn ((hf.sub hd).sub hz) hw hT,avg_sub_fn (hf.sub hd) hz hT,avg_sub_fn hf hd hT,
    avg_mul,avg_mul,avg_mul,avg_mul,sub_div] at hi
  constructor
  · rw [sub_div]
    linarith only [hi]
  · linarith only [hi,div_nonneg (energy_nonneg c u T) hT.le,
      mul_nonneg c.visc_pos.le (avg_nonneg (normSq_nonneg c u.ζ) hT),
      mul_nonneg c.coupling_nonneg (avg_nonneg (normSq_nonneg c (Lifted.w c u)) hT)]

theorem transport_floor (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    1 ≤ liminf (c.nu (avg (flux c u))) atTop := by
  obtain ⟨hb,hl,_⟩ := global_cap c u .stressFree hu
  obtain ⟨t,hlim,hT⟩ := exists_seq_tendsto_liminf hb.isCoboundedUnder_ge hl
  have h0 : Tendsto (fun n => energy c u 0/t n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hT
  have hg := c.drop_pos
  have hd := c.diff_pos
  have hlow := ((h0.neg.div_const c.G).div_const (c.D*c.G)).const_add 1
  simp only [neg_zero,zero_div,add_zero] at hlow
  refine le_of_tendsto_of_tendsto hlow hlim ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  change 1 + -(energy c u 0/t n)/c.G/(c.D*c.G) ≤ 1 + avg (flux c u) (t n)/(c.D*c.G)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (mul_pos hd hg).le
  rw [div_le_iff₀' hg]
  linarith only [(perturbation_window c u hu (t n) hn).2,
    mul_nonneg hd.le (avg_nonneg (gradSq_nonneg c u.n) hn)]

theorem pv_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    mean c (u.ζ * dy u.φ) t = 0 ∧ mean c ((u.ζ-u.n) * dy u.φ) t = flux c u t := by
  exact ⟨vorticity_no_flux hu ht,disturbance_flux hu ht⟩

end Transport.Proofs
end
