/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeightedPolynomial
public import Transport.Proofs.RadialMeasure
public import Transport.Proofs.ModalSine
import Mathlib.Analysis.Real.Pi.Bounds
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
open Weight

namespace Density
open Channel Radial

variable {s : Set ℝ}

def flag (s : Set ℝ) := (s \ {0}).indicator (fun _ => (1:ℂ))

lemma zero (s : Set ℝ) : flag s 0 = 0 := by simp [flag]

lemma flag_meas (hs : MeasurableSet s) : Measurable (flag s) :=
  measurable_const.indicator (hs.diff (measurableSet_singleton _))

lemma flag_bound (s : Set ℝ) (x : ℝ) : ‖flag s x‖ ≤ 1 := by
  simp only [flag,Set.indicator]
  split <;> simp

lemma odd_meas (hs : MeasurableSet s) : Measurable (reflect (-1) (flag s)) := by
  have hn : Measurable (fun x : ℝ => -x) := measurable_id.neg
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.mul ((flag_meas hs).comp hn)) (flag_meas hs)

lemma odd_bound (s : Set ℝ) (x : ℝ) : ‖reflect (-1) (flag s) x‖ ≤ 1 := by
  unfold reflect
  split
  · simpa using flag_bound s (-x)
  · exact flag_bound s x

lemma on_interval {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b))) (hb : ∀ x, ‖f x‖ ≤ 1) :
    IntegrableOn f (Icc a b) :=
  Integrable.mono' (integrable_const (1:ℝ)) hf (ae_of_all _ hb)

lemma fold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ x in (-1:ℝ)..1, f x) = ∫ x in (0:ℝ)..1, f x + f (-x) := by
  have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 0)).mpr
    (on_interval hf.aestronglyMeasurable hb)
  have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0:ℝ) ≤ 1)).mpr
    (on_interval hf.aestronglyMeasurable hb)
  have hn : IntervalIntegrable (fun x => f (-x)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0:ℝ) ≤ 1)).mpr
    (on_interval (hf.comp measurable_id.neg).aestronglyMeasurable (fun x => hb (-x)))
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
    intervalIntegral.integral_add hr hn,intervalIntegral.integral_comp_neg,neg_zero,add_comm]

lemma reflect_mass (hs : MeasurableSet s) :
    HasSum (fun n : ℤ => ‖reflectCoef (-1) (flag s) n‖^2) (mass (flag s)) := by
  let F := reflect (-1) (flag s)
  have hm : Measurable (fun x => ‖F x‖^2) := (odd_meas hs).norm.pow_const _
  have hb (x : ℝ) : ‖‖F x‖^2‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (odd_bound _ _)
  have hi := (on_interval (a := -1) (b := 1) hm.aestronglyMeasurable hb).mono_set Ioc_subset_Icc_self
  have hp := hasSum_sq_fourierCoeffOn (neg_lt_self zero_lt_one)
    ((memLp_two_iff_integrable_sq_norm (odd_meas hs).aestronglyMeasurable).mpr hi)
  have he : (∫ x in (-1:ℝ)..1, ‖F x‖^2) = 2*mass (flag s) := by
    rw [fold hm hb,mass,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    simp only [F,reflect,ite_eq_right hx.1.not_gt,ite_eq_left (neg_lt_zero.mpr hx.1),neg_neg,
      neg_one_mul,norm_neg,two_mul]
  change HasSum _ (((1:ℝ)- -1)⁻¹ * ∫ x in (-1:ℝ)..1, ‖F x‖^2) at hp
  rw [he,show ((1:ℝ)- -1)⁻¹ * (2*mass (flag s)) = mass (flag s) by ring] at hp
  exact hp

lemma series (hs : MeasurableSet s) :
    HasSum (fun i : ℕ => ‖sine (flag s) i‖^2) (mass (flag s)) := by
  have h := pair_series (reflect_mass hs)
  simp only [reflectCoef_neg (σ := -1) (by norm_num) (by simp [zero] : (-1:ℂ)*flag s 0 = flag s 0),
    neg_one_mul,norm_neg,← two_mul,odd_zero (zero s),norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero] at h
  simp_rw [sine_sq]
  exact h

end Density
end Transport.Proofs
end
