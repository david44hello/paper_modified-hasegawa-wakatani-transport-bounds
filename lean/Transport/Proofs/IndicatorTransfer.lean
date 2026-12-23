/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.IndicatorError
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

open Finset Weighted

lemma flag_ae (s : Set ℝ) (f : ℝ → ℝ) :
    (fun x => f x * ‖flag s x‖^2) =ᵐ[interval] s.indicator f := by
  have h0 : ∀ᵐ x ∂interval, x ≠ (0:ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with x hx
  by_cases h : x ∈ s <;> simp [flag,h,hx]

lemma mass_flag (s : Set ℝ) (hs : MeasurableSet s) :
    mass (flag s) = ∫ _ in s, (1:ℝ) ∂interval := by
  rw [mass,Radial.interval_eq,← integral_indicator hs]
  apply integral_congr_ae
  simpa only [one_mul] using flag_ae s (fun _ => 1)

private lemma point_bound (x y : ℂ) (hy : ‖y‖ ≤ 1) (a B ε : ℝ)
    (ha : |a| ≤ B) (hε : 0 < ε) :
    a * ‖x‖^2 ≤ a * ‖y‖^2 + ε + (B+B^2/ε)*‖y-x‖^2 := by
  let z := y-x
  have hb := (abs_nonneg a).trans ha
  have hh : |‖x‖^2 - ‖y‖^2| ≤ ‖z‖*(‖z‖+2) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖+‖y‖),mul_comm]
    have hm : |‖x‖-‖y‖| ≤ ‖z‖ := by
      unfold z
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    refine mul_le_mul hm ?_ (by positivity) (norm_nonneg _)
    have hx : ‖x‖ ≤ ‖y‖ + ‖z‖ := by
      have ht := norm_sub_le y z
      rwa [show y-z=x by unfold z; abel] at ht
    linarith
  have hi := (le_abs_self (a*(‖x‖^2-‖y‖^2))).trans
    ((abs_mul _ _).trans_le (mul_le_mul ha hh (abs_nonneg _) hb))
  have hj : 2*B*‖z‖ ≤ ε + B^2/ε*‖z‖^2 := by
    field_simp
    linarith only [sq_nonneg (ε-B*‖z‖)]
  change _ ≤ _ + (B+B^2/ε)*‖z‖^2
  linarith only [hi,hj]

lemma transfer (hs : MeasurableSet s) {p : ℝ → ℝ} (hp : Admissible p) (a : ℝ)
    {g : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (h : ∀ᶠ n in atTop, g n ≤ a * ∫ x in (0:ℝ)..1, p x*‖truncation s n x‖^2) :
    L ≤ ∫ x in s, a*p x ∂interval := by
  obtain ⟨C,hC,hp'⟩ := upper_bound hp
  let B := |a| * C
  let w := fun x => a*p x
  have hw : Integrable w interval := hp.1.const_mul a
  have hw' : Integrable (fun x => w x * ‖flag s x‖^2) interval :=
    (hw.indicator hs).congr (flag_ae s w).symm
  apply le_of_forall_pos_le_add
  intro ε hε
  let K := B+B^2/ε
  let A := ∫ x in s, a*p x ∂interval
  have ht := ((error_limit hs).const_mul K).const_add (A+ε)
  rw [mul_zero,add_zero] at ht
  refine le_of_tendsto_of_tendsto hg ht ?_
  filter_upwards [h] with n hn
  have hx : Integrable (fun x => w x*‖truncation s n x‖^2) interval :=
    (show IntegrableOn w (Icc 0 1) volume from hw).mul_continuousOn
      ((part_cont s n).norm.pow 2).continuousOn isCompact_Icc
  have hy : Integrable (fun x => w x * ‖flag s x‖^2 + ε) interval := hw'.add (integrable_const _)
  have hi := integral_mono_ae hx (show Integrable (fun x =>
      w x*‖flag s x‖^2 + ε + K*squareError s n x) interval from
      hy.add ((error_int hs n).const_mul K)) (by
    filter_upwards [hp'] with x hh
    apply point_bound _ _ (flag_bound s x) _ B ε _ hε
    rw [show w x = a*p x by rfl,abs_mul,abs_of_nonneg hh.1]
    exact mul_le_mul_of_nonneg_left hh.2 (abs_nonneg _))
  rw [integral_add hy ((error_int hs n).const_mul K),integral_add hw' (integrable_const ε),
    integral_congr_ae (flag_ae s w),integral_indicator hs,integral_const_mul K,
    show (∫ _x, ε ∂interval) = ε by rw [← Radial.interval_eq]; simp] at hi
  rw [Radial.interval_eq,← integral_const_mul] at hn
  simp only [w,mul_assoc] at hi
  exact hn.trans hi

end Density
end Transport.Proofs
end
