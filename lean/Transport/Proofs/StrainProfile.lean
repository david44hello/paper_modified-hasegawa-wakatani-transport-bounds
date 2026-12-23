/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharpStrain
public import Transport.Defs.StrainTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace Hyperbolic
open StrainTransform
open scoped ComplexConjugate

variable {k z ω v x : ℝ} {n : ℕ}

open Finset

lemma power_five_halves (hx : 0 < x) : x^((5:ℝ)/2) = x^2 * √x := by
  rw [show (5:ℝ)/2 = (2:ℕ) + (1:ℝ)/2 by norm_num, Real.rpow_add hx,
    Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- A telescoping majorant for the tail after the first two terms. -/
private lemma cube_step (u : ℝ) (hu : 0 < u) :
    1 / (u+1)^3 ≤ 1 / (2*u^2) - 1 / (2*(u+1)^2) := by
  field_simp
  nlinarith

private lemma cube_partial (N : ℕ) :
    ∑ i ∈ range (N+2), 1/(↑(i+1):ℝ)^3 ≤ 5/4 - 1/(2*(↑(N+2):ℝ)^2) := by
  induction N with
  | zero => norm_num [sum_range_succ]
  | succ N ih =>
    rw [show N.succ+2 = N+2+1 by rfl, sum_range_succ]
    have h := cube_step (↑(N+2)) (by positivity)
    rw [Nat.cast_add (N+2) 1, Nat.cast_one]
    linarith

private lemma cube_bound (N : ℕ) : ∑ i ∈ range N, 1/(↑(i+1):ℝ)^3 ≤ 5/4 := by
  match N with
  | 0 => norm_num
  | 1 => norm_num
  | n+2 => exact (cube_partial n).trans (sub_le_self _ (by positivity))

lemma profile_le (hk : 0 < k) (hx : 0 < x) : profile k x ≤ k^2/x^3 := by
  have h : x ≤ √(x^2+k^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold profile kernel
  rw [← mul_div_assoc, mul_one]
  calc
    _ ≤ k^2*x^2/((x^2)^2*x) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
      exact le_add_of_nonneg_right (sq_nonneg k)
    _ = _ := by field_simp

end Hyperbolic
open Hyperbolic StrainTransform

theorem strain_profile (k : ℝ) (hk : 0 < k) :
    StrainTransform.profile k 0 = 0 ∧
    (∀ x, StrainTransform.profile k (-x) = StrainTransform.profile k x) ∧
    (∀ x, StrainTransform.profile k x = k^2*x^2 / (x^2+k^2)^((5:ℝ)/2) ∧
      StrainTransform.profile k x = k^2*StrainTransform.kernel 1 k x -
        k^4*StrainTransform.kernel 2 k x) ∧
    HasSum (fun i : ℕ => StrainTransform.profile k (↑(i+1)*π)) (strainSum k) := by
  refine ⟨by simp [profile], fun x => by simp [profile, kernel], fun x => ?_, ?_⟩
  · have h : 0 < x^2 + k^2 := by positivity
    unfold profile kernel
    rw [power_five_halves h]
    constructor
    · ring
    · field_simp
      ring
  · unfold strainSum
    convert (strain_elementary k hk).1.hasSum using 1
    funext i
    unfold profile kernel strainTerm spectrum
    ring

theorem strain_small_frequency (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) :
    HasSum (fun i : ℕ => 1 / (↑(i+1):ℝ)^3) StrainTransform.zetaThree ∧
    StrainTransform.zetaThree < 3/2 ∧
    strainSum k ≤ k^2*StrainTransform.zetaThree/π^3 ∧
    k^2*StrainTransform.zetaThree/π^3 < 3/(2*π^3) ∧
    3/(2*π^3) < 1/(3*π) := by
  obtain ⟨hp, hu⟩ := hk
  have hsum := summable_of_sum_range_le
    (f := fun i : ℕ => 1/(↑(i+1):ℝ)^3) (fun i => by positivity) cube_bound
  have hζ : zetaThree < 3/2 :=
    lt_of_le_of_lt (Real.tsum_le_of_sum_range_le (fun i => by positivity) cube_bound)
      (by norm_num)
  refine ⟨hsum.hasSum, hζ, ?_, ?_, ?_⟩
  · rw [mul_div_right_comm, zetaThree, ← tsum_mul_left]
    refine ((strain_profile k hp).2.2.2).tsum_eq ▸ ?_
    apply Summable.tsum_le_tsum _ (strain_profile k hp).2.2.2.summable (hsum.mul_left _)
    intro i
    refine (profile_le hp (show 0 < (↑(i+1):ℝ)*π by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  · have hζ0 : 0 ≤ zetaThree := tsum_nonneg fun _ => by positivity
    rw [show 3 / (2 * π^3) = (3/2) / π^3 by ring]
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    exact lt_of_le_of_lt (mul_le_of_le_one_left hζ0 (pow_le_one₀ hp.le hu)) hζ
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hπ := Real.pi_gt_three
    nlinarith [mul_pos Real.pi_pos (show 0 < π^2 - 9 by nlinarith)]

end Transport.Proofs
end
