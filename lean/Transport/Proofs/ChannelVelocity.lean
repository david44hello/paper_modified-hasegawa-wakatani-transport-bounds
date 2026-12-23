/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModeTotals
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

variable {c : Params} {u : Fields} {t x : ℝ} {m : ℤ}

theorem wave_ne (c : Params) (hm : m ≠ 0) : signedWave c m ≠ 0 :=
  div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm)) c.period_pos.ne'

theorem y_velocity_bound (hu : Solution c u .stressFree) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (hm : m ≠ 0) :
    ‖yCoef c (dy u.φ) t m x‖^2 ≤ (min x (1-x))^2 * (2/(3*π)) *
      (√(moment c u.ζ t m)*√(gradient c u.ζ t m)) := by
  let k := |signedWave c m|
  let F := yCoef c u.φ t m
  have hk : 0 < k := abs_pos.mpr (wave_ne c hm)
  have hz := zeta_moment hu ht hm
  have hp := zeta_gradient hu ht hm
  have hr := sine_reconstruct (y_cont hu.potential_smooth c ht m)
    (y_wall c hu.zeroφ ht (by simp) m) (y_wall c hu.zeroφ ht (by simp) m)
    (sine_summable hz) hx
  have hs : HasSum (velocityTerm k x (sine F)) (-Complex.I * (k:ℂ) * F x) :=
    (hr.mul_left (-Complex.I * (k:ℂ))).congr_fun (fun i => (mul_assoc _ _ _))
  have hnorm : ‖yCoef c (dy u.φ) t m x‖ = ‖-Complex.I * (k:ℂ) * F x‖ := by
    rw [y_dy hu.potential_smooth hu.periodicφ ht hx hm]
    simp only [k,F,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_abs,
      Complex.norm_I,one_mul,mul_one]
  have hw := (velocity_mode k x _ _ _ (sine F) hk hx (strain_strict k hk).le hz hp).2
  rw [hs.tsum_eq] at hw
  rw [hnorm]
  refine hw.trans ?_
  rw [show 2*(1/(3*π))*(min x (1-x))^2*√(moment c u.ζ t m) =
      (min x (1-x))^2 * (2/(3*π)) * √(moment c u.ζ t m) by ring,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))) (by positivity)

end Transport.Proofs.Channel

namespace Transport.Proofs
open Channel

/-- Pointwise-in-radius wall estimate, with fluctuating vorticity and
the full vorticity gradient. Both moments use the normalized poloidal measure. -/
theorem velocity_channel {c : Params} {u : Fields} (hu : Solution c u .stressFree)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    zonal c (dy u.φ * dy u.φ) t x ≤
      (min x (1-x))^2 * (2/(3*Real.pi) * Real.sqrt (normSq c (fluct c u.ζ) t)
        * Real.sqrt (gradSq c u.ζ t)) := by
  have hp := hu.potential_smooth
  have hz : smooth u.ζ := hp.lap
  have h := y_parseval c (hp.dy.around ht hx)
  rw [← h.tsum_eq]
  apply h.summable.tsum_le_of_sum_le
  intro S
  let e (m : ℤ) := ‖yCoef c (dy u.φ) t m x‖^2
  have he : ∑ m ∈ S, e m = ∑ m ∈ S.erase 0, e m := by
    by_cases h0 : (0:ℤ) ∈ S
    · rw [← Finset.sum_erase_add _ _ h0]
      simp [e,y_dy_zero hp hu.periodicφ ht hx]
    · rw [Finset.erase_eq_of_notMem h0]
  let C := (min x (1-x))^2*(2/(3*π))
  have hc : 0 ≤ C := by unfold C; positivity
  have hm := projected_sum hz hu.periodicφ.lap ht S
  have hg := gradient_sum hz c ht (S.erase 0)
  calc
    _ = ∑ m ∈ S.erase 0, e m := he
    _ ≤ ∑ m ∈ S.erase 0, C * (√(moment c u.ζ t m) * √(gradient c u.ζ t m)) :=
      Finset.sum_le_sum fun m hm => y_velocity_bound hu ht hx (Finset.mem_erase.mp hm).1
    _ ≤ C*(√(normSq c (fluct c u.ζ) t)*√(gradSq c u.ζ t)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      refine (Real.sum_sqrt_mul_sqrt_le _ (moment_nonneg c u.ζ t) (gradient_nonneg c u.ζ t)).trans ?_
      gcongr
    _ = _ := by unfold C; ring

end Transport.Proofs
