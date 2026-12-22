/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModeGradient
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

lemma sine_scale {F G : ℝ → ℂ} (a : ℂ) (he : ∀ x ∈ Icc (0:ℝ) 1, F x = a*G x) (i : ℕ) :
    sine F i = a*sine G i := by
  have h : reflectCoef (-1) F ((i:ℤ)+1) = a*reflectCoef (-1) G ((i:ℤ)+1) := by
    unfold reflectCoef
    rw [← fourierCoeffOn.const_mul]
    apply congrFun
    apply fourierCoeffOn_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold reflect
    split
    · next h => rw [he _ ⟨(neg_pos.mpr h).le,neg_le.mpr hx.1.le⟩]; ring
    · next h => exact he x ⟨le_of_not_gt h,hx.2⟩
  unfold sine
  rw [h]
  ring

theorem mode_dy (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) (p : Index) :
    mode c (dy f) t p = ((signedWave c p.1 : ℂ) * Complex.I) * mode c f t p := by
  apply sine_scale
  intro x hx
  by_cases hm : p.1 = 0
  · rw [hm,y_dy_zero hf pf ht hx]; simp [signedWave]
  exact y_dy hf pf ht hx hm

lemma force_all (hu : Solution c u .stressFree) (ht : 0 < t) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    force c u t x y = c.α*fluct c (u.φ-u.n) t x y := by
  have hp := hu.potential_smooth.sub hu.density_smooth
  have h : EqOn (fun z => force c u t z y)
      (fun z => c.α*fluct c (u.φ-u.n) t z y) (Ioo (0:ℝ) 1) :=
    fun _ hz => force_eq hu ht hz y
  have hc : ContinuousOn (fun z => c.α*fluct c (u.φ-u.n) t z y) (Icc 0 1) :=
    ((hp.radial ht.le y).sub (zonal_cont (hp.slice c ht.le))).const_mul _
  exact h.of_subset_closure ((force_smooth hu).radial ht.le y) hc Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one]) hx

lemma force_base (hu : Solution c u .stressFree) (ht : 0 < t) : baseZero (force c u) t := by
  intro y
  rw [force_all hu ht 0 ⟨le_rfl,zero_le_one⟩]
  simp [fluct,zonal,hu.zeroφ t ht.le 0 (by simp),hu.zeroN t ht.le 0 (by simp)]

lemma force_zonal (hu : Solution c u .stressFree) (ht : 0 < t) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) : zonal c (force c u) t x = 0 := by
  have hp := hu.potential_smooth.sub hu.density_smooth
  have he : force c u t x = (fun y => c.α*fluct c (u.φ-u.n) t x y) :=
    funext (force_all hu ht x hx)
  rw [zonal,he]
  unfold fluct
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hp.around ht.le hx).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const]
  simp only [zonal,sub_zero,smul_eq_mul,mul_div_cancel₀ _ c.period_pos.ne',sub_self,mul_zero,zero_div]

theorem mode_force (hu : Solution c u .stressFree) (ht : 0 < t) (p : Index) :
    mode c (force c u) t p =
      (if p.1 = 0 then 0 else (c.α:ℂ)*(mode c u.φ t p-mode c u.n t p)) := by
  have hp := hu.potential_smooth.sub hu.density_smooth
  split
  · next hm =>
    have hh : mode c (force c u) t p = (0:ℂ)*mode c u.φ t p := by
      apply sine_scale
      intro x hx
      rw [hm,y_zero,force_zonal hu ht x hx]; simp
    rw [hh,zero_mul]
  · next hm =>
    rw [← mode_sub hu.potential_smooth hu.density_smooth hu.zeroφ hu.zeroN c ht.le]
    apply sine_scale
    intro x hx
    rw [← y_fluct hp (hu.periodicφ.sub hu.periodicN) ht.le hx hm]
    have he : (fun y => ↑(force c u t x y) : ℝ → ℂ) =
        (fun y => (c.α:ℂ)*↑(fluct c (u.φ-u.n) t x y)) :=
      funext (fun y => by rw [force_all hu ht x hx,Complex.ofReal_mul])
    unfold yCoef
    rw [he, fourierCoeffOn.const_mul]

end Transport.Proofs.Channel
