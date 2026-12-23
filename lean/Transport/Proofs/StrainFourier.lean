/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainBesselIntegral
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

lemma profile_int (hk : 0 < k) : Integrable (profile k) := by
  apply (((kernel_int hk 0).const_mul (k^2)).sub
    ((kernel_int hk 1).const_mul (k^4))).congr
  exact ae_of_all _ fun x => ((strain_profile k hk).2.2.1 x).2.symm

private lemma order_one (hk : 0 < k) (ω : ℝ) :
    transform (kernel 1 k) ω = ↑(2 * ∫ t in Ioi (0:ℝ), damped 0 k ω t) := by
  rw [transform_kernel hk 0, Nat.cast_zero, zero_add,
    Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Real.Gamma_one_half_eq]
  congr 1
  field_simp

private lemma order_two (hk : 0 < k) (ω : ℝ) :
    transform (kernel 2 k) ω = ↑(4/3 * ∫ t in Ioi (0:ℝ), damped 1 k ω t) := by
  rw [transform_kernel hk 1, Nat.cast_one, add_comm (1:ℝ) (1/2),
    Gamma_add_one (by norm_num : (1:ℝ)/2+1 ≠ 0),
    Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Real.Gamma_one_half_eq]
  congr 1
  field_simp
  ring

private lemma profile_linearity (hk : 0 < k) (ω : ℝ) :
    transform (profile k) ω =
      ↑(k^2) * transform (kernel 1 k) ω - ↑(k^4) * transform (kernel 2 k) ω := by
  have h (x : ℝ) : ↑(profile k x) * oscillation ω x =
      ↑(k^2) * (↑(kernel 1 k x) * oscillation ω x) -
      ↑(k^4) * (↑(kernel 2 k x) * oscillation ω x) := by
    rw [((strain_profile k hk).2.2.1 x).2]
    push_cast
    ring
  unfold transform
  simp_rw [h]
  rw [integral_sub ((oscillation_int (kernel_int hk 0) ω).const_mul _)
    ((oscillation_int (kernel_int hk 1) ω).const_mul _),
    integral_const_mul, integral_const_mul]

end Hyperbolic
open Hyperbolic StrainTransform

theorem strain_transform_integrable (k : ℝ) (hk : 0 < k) :
    ∀ f ∈ ({StrainTransform.kernel 1 k, StrainTransform.kernel 2 k,
      StrainTransform.profile k} : Set (ℝ → ℝ)), Integrable f ∧
      ∀ ω, Integrable (fun x : ℝ => (f x:ℂ)*StrainTransform.oscillation ω x) := by
  intro f hf
  have hi : Integrable f := by
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact kernel_int hk 0
    · exact kernel_int hk 1
    · exact profile_int hk
  exact ⟨hi, oscillation_int hi⟩

theorem strain_transform_three (k ω : ℝ) (hk : 0 < k) (hω : ω ≠ 0) :
    StrainTransform.transform (StrainTransform.kernel 1 k) ω =
      Complex.ofReal (2*|ω|/k*StrainTransform.K 1 (k*|ω|)) := by
  rw [order_one hk, damped_bessel hk hω]
  congr 1
  norm_num
  ring

theorem strain_transform_five (k ω : ℝ) (hk : 0 < k) (hω : ω ≠ 0) :
    StrainTransform.transform (StrainTransform.kernel 2 k) ω =
      Complex.ofReal (2*ω^2/(3*k^2)*StrainTransform.K 2 (k*|ω|)) := by
  rw [order_two hk, damped_bessel hk hω, show 1+1 = (2:ℕ) by rfl, div_pow, sq_abs]
  congr 1
  ring

theorem strain_transform_profile (k ω : ℝ) (hk : 0 < k) (hω : ω ≠ 0) :
    let z := k*|ω|
    StrainTransform.transform (StrainTransform.profile k) ω =
      Complex.ofReal ((2:ℝ)/3*z*(StrainTransform.K 1 z - z*StrainTransform.K 0 z)) := by
  dsimp only
  have hz : 0 < k*|ω| := by positivity
  rw [profile_linearity hk, strain_transform_three k ω hk hω,
    strain_transform_five k ω hk hω, strain_bessel_recurrence _ hz,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  rw [← sq_abs ω]
  field_simp
  ring

theorem strain_transform_zero (k : ℝ) (hk : 0 < k) :
    StrainTransform.transform (StrainTransform.profile k) 0 = (2:ℂ)/3 ∧
    (∫ x in Ioi (0:ℝ), StrainTransform.profile k x) = 1/3 := by
  have he : transform (profile k) 0 = ↑((2:ℝ)/3) := by
    rw [profile_linearity hk, order_one hk, order_two hk, damped_zero hk,
      damped_zero hk, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    norm_num
    field_simp
    ring
  refine ⟨he.trans (by norm_num), ?_⟩
  have h : (∫ x, profile k x) = 2/3 := by
    apply Complex.ofReal_injective
    simpa [transform, oscillation, integral_complex_ofReal] using he
  rw [fold_line (profile_int hk)] at h
  simp_rw [(strain_profile k hk).2.1] at h
  rw [integral_add (profile_int hk).integrableOn (profile_int hk).integrableOn] at h
  linarith

end Transport.Proofs
end
