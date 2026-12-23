/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainSamples
public import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.FunProp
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
open Function

variable {k z ω v x t : ℝ} {n : ℕ}

open Asymptotics
open scoped FourierTransform

def lattice (k x : ℝ) : ℂ := ↑(profile k (x*π))

lemma lattice_cont (hk : 0 < k) : Continuous (lattice k) := by
  unfold lattice profile kernel
  fun_prop (disch := intro x; positivity)

lemma lattice_decay (hk : 0 < k) :
    IsBigO (cocompact ℝ) (lattice k) (fun x : ℝ => |x| ^ (-(3:ℝ))) := by
  refine isBigO_iff.mpr ⟨k^2/π^3, Eventually.of_forall fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    rw [lattice, zero_mul, (strain_profile k hk).1, Complex.ofReal_zero, norm_zero]
    positivity
  have hp : 0 < |x| * π := by positivity
  have he : profile k (x*π) = profile k (|x| * π) := by
    simp only [profile, kernel, mul_pow, sq_abs]
  rw [lattice, Complex.norm_real, he, Real.norm_of_nonneg (by unfold profile kernel; positivity),
    Real.rpow_neg (abs_nonneg _), Real.rpow_ofNat, Real.norm_of_nonneg (by positivity)]
  refine (profile_le hk hp).trans_eq ?_
  rw [mul_pow]
  ring

/-- Mathlib uses ordinary frequencies. The π spacing converts each one into
twice its value in the angular convention. -/
lemma lattice_fourier (k ω : ℝ) :
    𝓕 (lattice k) ω = 1/(π:ℂ) * transform (profile k) (2*ω) := by
  have h := Measure.integral_comp_mul_right
    (fun x => (↑(profile k x):ℂ) * oscillation (2*ω) x) π
  rw [abs_of_pos (inv_pos.mpr pi_pos), Complex.real_smul, Complex.ofReal_inv] at h
  rw [Real.fourier_real_eq_integral_exp_smul, one_div, transform, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, lattice, oscillation]
  push_cast
  rw [mul_comm]
  congr 2
  ring

/-- Pairing is useful on both sides of Poisson summation. -/
lemma fold_lattice {f : ℝ → ℂ} {a : ℂ} (he : Function.Even f)
    (ha : HasSum (fun i : ℕ => f (↑(i+1))) a) :
    HasSum (fun l : ℤ => f l) (f 0 + 2*a) := by
  have hp : HasSum (fun i : ℕ => f (i:ℤ)) (a + f 0) := by
    have h := (hasSum_nat_add_iff (f := fun i : ℕ => f (i:ℤ)) 1 (g := a)).mp
    simpa using h (by simpa using ha)
  have hn : HasSum (fun i : ℕ => f (-(↑i+1):ℤ)) a := by
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_add, Nat.cast_one, he _] using ha
  rw [show f 0 + 2*a = a + f 0 + a by ring]
  exact HasSum.of_nat_of_neg_add_one (f := fun l : ℤ => f l) hp hn

lemma lattice_sum (hk : 0 < k) :
    HasSum (fun l : ℤ => lattice k l) (2*↑(strainSum k)) := by
  have he : Function.Even (lattice k) := by
    intro x
    simp only [lattice, neg_mul, (strain_profile k hk).2.1]
  have h := fold_lattice he (Complex.hasSum_ofReal.mpr (strain_profile k hk).2.2.2)
  simpa only [lattice, zero_mul, (strain_profile k hk).1, Complex.ofReal_zero, zero_add] using h

lemma lattice_dual (hk : 0 < k) :
    HasSum (fun l : ℤ => 𝓕 (lattice k) l)
      (1/(π:ℂ) * (transform (profile k) 0 +
        2 * ∑' i : ℕ, transform (profile k) (2*↑(i+1)))) := by
  let F : ℝ → ℂ := fun w => transform (profile k) (2*w)
  have he : Function.Even F := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    dsimp only [F]
    rw [mul_neg, strain_transform_profile k _ hk (neg_ne_zero.mpr (by positivity)),
      strain_transform_profile k _ hk (by positivity), abs_neg]
  have h := (fold_lattice he (samples_summable hk).hasSum).mul_left (1/(π:ℂ))
  simp_rw [lattice_fourier]
  simpa only [F, mul_zero] using h

lemma poisson_paired (hk : 0 < k) :
    2*↑(strainSum k) = 1/(π:ℂ) * (transform (profile k) 0 +
      2 * ∑' i : ℕ, transform (profile k) (2*↑(i+1))) := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (lattice_cont hk) (by norm_num : (1:ℝ) < 3) (lattice_decay hk) (lattice_dual hk).summable 0
  rw [← (lattice_sum hk).tsum_eq, ← (lattice_dual hk).tsum_eq]
  simpa using h

end Hyperbolic
end Transport.Proofs
end
