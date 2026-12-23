/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Strain
public import Transport.Proofs.StrainIntegrals
public import Transport.Proofs.Correction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs.StrainKernel

private def slice (k : ℝ) (i : ℕ) (t : ℝ) :=
  (16*k^2*(freq i)^2) * (1 / (spectrum (i+1) k + t^2)^3)

private def average (k t : ℝ) := density k t * correction (radius k t)

private lemma slice_integral {k : ℝ} (hk : 0 < k) (i : ℕ) :
    IntegrableOn (slice k i) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), slice k i t) = 3*π * strainTerm k i := by
  have hs : 0 < spectrum (i+1) k := by unfold spectrum; positivity
  obtain ⟨hint,heq⟩ := cubic_integral hs
  refine ⟨hint.const_mul _, ?_⟩
  unfold slice
  rw [integral_const_mul, heq]
  unfold strainTerm freq
  ring

private lemma slice_sum {k : ℝ} (hk : 0 < k) (t : ℝ) :
    (∑' i, slice k i t) = average k t := by
  have h (i : ℕ) : slice k i t = (16*k^2)*third i (radius k t) := by
    unfold slice third
    rw [radius_sq, spectrum, ← add_assoc]
    unfold freq
    ring
  simp_rw [h]
  rw [tsum_mul_left, third_sum (radius_pos hk t), average, density]
  ring

private lemma average_integral {k : ℝ} (hk : 0 < k) :
    (∫ t in Ioi (0:ℝ), average k t) = 3*π * strainSum k := by
  have hs : Summable (fun i => ∫ t in Ioi (0:ℝ), ‖slice k i t‖) := by
    refine ((strain_elementary k hk).1.mul_left (3*π)).congr fun i => ?_
    rw [← (slice_integral hk i).2]
    exact integral_congr_ae (Eventually.of_forall fun t =>
      (Real.norm_of_nonneg (show 0 ≤ slice k i t by unfold slice spectrum; positivity)).symm)
  have ht := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0:ℝ))) (F := slice k) (fun i => (slice_integral hk i).1) hs
  simp_rw [slice_sum hk, fun i => (slice_integral hk i).2, tsum_mul_left] at ht
  exact ht.symm

private lemma density_pos {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < density k t := by
  unfold density radius
  positivity

private lemma average_lt {k : ℝ} (hk : 0 < k) (t : ℝ) : average k t < density k t := by
  exact mul_lt_of_lt_one_right (density_pos hk t) (correction_lt (radius_pos hk t))

private lemma average_int {k : ℝ} (hk : 0 < k) : IntegrableOn (average k) (Ioi 0) := by
  have hm : Measurable (average k) := by
    unfold average density correction coth radius
    fun_prop
  refine Integrable.mono' (density_integral hk).1 hm.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro t
  have hp : 0 ≤ average k t := by
    rw [← slice_sum hk]
    exact tsum_nonneg (fun i => by unfold slice spectrum; positivity)
  rw [Real.norm_of_nonneg hp]
  exact (average_lt hk t).le

private lemma strict {k : ℝ} (hk : 0 < k) : 3*π*strainSum k < 1 := by
  have ht : IntegrableOn (fun t => density k t - average k t) (Ioi 0) :=
    (density_integral hk).1.sub (average_int hk)
  have hp (t : ℝ) := sub_pos.mpr (average_lt hk t)
  have hgt : 0 < ∫ t in Ioi (0:ℝ), density k t - average k t := by
    rw [integral_pos_iff_support_of_nonneg (fun t => (hp t).le) ht]
    have hs : Function.support (fun t => density k t - average k t) = univ :=
      Set.eq_univ_of_forall fun t => (hp t).ne'
    rw [hs, Measure.restrict_apply_univ]
    simp
  rw [integral_sub (density_integral hk).1 (average_int hk),
    (density_integral hk).2, average_integral hk] at hgt
  exact sub_pos.mp hgt

private lemma limit : Tendsto (fun k => 3*π*strainSum k) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨d, had, hd⟩ := exists_between ha
    obtain ⟨K,hK⟩ := eventually_atTop.1 (correction_limit.eventually (Ioi_mem_nhds hd))
    filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with k hk hk'
    apply lt_of_lt_of_le had
    have hle : (fun t => d*density k t) ≤ average k := by
      intro t
      have hr : k ≤ radius k t := Real.le_sqrt_of_sq_le
        (le_add_of_nonneg_right (sq_nonneg _))
      change d*density k t ≤ average k t
      rw [average, mul_comm d]
      exact mul_le_mul_of_nonneg_left (le_of_lt (hK _ (hk.trans hr))) (density_pos hk' t).le
    have h := integral_mono ((density_integral hk').1.const_mul d) (average_int hk') hle
    rwa [integral_const_mul, (density_integral hk').2, mul_one, average_integral hk'] at h
  · filter_upwards [eventually_gt_atTop 0] with k hk using (strict hk).trans hb

end Transport.Proofs.StrainKernel

namespace Transport.Proofs

/-- Strict pointwise bound from the integrated partial fractions. -/
theorem strain_strict (k : ℝ) (hk : 0 < k) :
    strainSum k < 1/(3*π) := by
  rw [lt_div_iff₀' (by positivity)]
  exact StrainKernel.strict hk

theorem strain_limit : Tendsto strainSum atTop (𝓝 (1/(3*π))) := by
  have ht := StrainKernel.limit.div_const (3*π)
  refine ht.congr fun k => ?_
  exact mul_div_cancel_left₀ _ (by positivity)

theorem strain_sup : IsLUB (strainSum '' Ioi 0) (1/(3*π)) := by
  constructor
  · rintro _ ⟨k,hk,rfl⟩
    exact (strain_strict k hk).le
  · intro b hb
    apply le_of_tendsto strain_limit
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact hb (mem_image_of_mem _ hk)

end Transport.Proofs
