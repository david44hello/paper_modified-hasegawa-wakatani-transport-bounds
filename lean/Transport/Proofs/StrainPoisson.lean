/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainLattice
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

lemma profile_rescale (hk : 0 < k) (x : ℝ) :
    profile k x = 1/k * profile 1 (x/k) := by
  have he : (x/k)^2 + 1^2 = (x^2+k^2)/k^2 := by field_simp
  unfold profile kernel
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq hk.le]
  field_simp

lemma poisson_complex (hk : 0 < k) :
    (↑(strainSum k):ℂ) = 1/(2*(π:ℂ)) * transform (profile k) 0 +
      1/(π:ℂ) * (∑' i : ℕ, transform (profile k) (2*↑(i+1))) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [poisson_paired hk]
  ring

lemma poisson_real (hk : 0 < k) :
    strainSum k = 1/(3*π) +
      1/π * ∑' i : ℕ, (transform (profile k) (2*↑(i+1))).re := by
  have h := poisson_complex hk
  rw [(strain_transform_zero k hk).1,
    show (1:ℂ)/(2*π) * (2/3) = ↑((1:ℝ)/(3*π)) by push_cast; ring,
    show (1:ℂ)/π = ↑((1:ℝ)/π) by push_cast; rfl] at h
  apply_fun Complex.re at h
  rwa [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.re_tsum (samples_summable hk)] at h

end Hyperbolic
open Hyperbolic StrainTransform

theorem strain_poisson (k : ℝ) (hk : 0 < k) :
    let F := StrainTransform.transform (StrainTransform.profile k)
    let a := fun i : ℕ => F (2*↑(i+1))
    Summable (fun i => ‖a i‖) ∧
    (↑(strainSum k):ℂ) = (1/(2*(π:ℂ)))*F 0 + (1/(π:ℂ))*(∑' i, a i) ∧
    strainSum k = 1/(3*π) + 1/π*(∑' i, (a i).re) := by
  exact ⟨(samples_summable hk).norm, poisson_complex hk, poisson_real hk⟩

theorem strain_poisson_strict (k : ℝ) (hk : 1 ≤ k) :
    (∑' i : ℕ, (StrainTransform.transform (StrainTransform.profile k) (2*↑(i+1))).re) < 0 ∧
    strainSum k < 1/(3*π) := by
  have hp : 0 < k := by linarith
  let a (i : ℕ) := (transform (profile k) (2*↑(i+1))).re
  have hi : Summable a := (Complex.hasSum_re (samples_summable hp).hasSum).summable
  have hn (i : ℕ) : a i < 0 := strain_sample_sign k hk _ (Nat.succ_pos i)
  have ht : (∑' i, a i) < 0 := by
    simpa using hi.tsum_lt_tsum (g := fun _ => (0:ℝ)) (fun i => (hn i).le) (hn 0)
      summable_zero
  refine ⟨ht, ?_⟩
  rw [poisson_real hp]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) ht)

theorem strain_scaled_limit :
    let g := fun y : ℝ => y^2/(1+y^2)^((5:ℝ)/2)
    (∀ k : ℝ, 0 < k → strainSum k = 1/k * ∑' i : ℕ, g (↑(i+1)*π/k)) ∧
    IntegrableOn g (Ioi (0:ℝ)) ∧
    Tendsto strainSum atTop (𝓝 (1/π * ∫ y in Ioi (0:ℝ), g y)) ∧
    1/π * (∫ y in Ioi (0:ℝ), g y) = 1/(3*π) := by
  intro g
  have hg : g = profile 1 := by
    funext y
    rw [((strain_profile 1 zero_lt_one).2.2.1 y).1]
    simp only [g, one_pow, one_mul, add_comm (1:ℝ)]
  rw [hg]
  have hi := (strain_transform_zero 1 zero_lt_one).2
  have hm : 1/π * (∫ y in Ioi (0:ℝ), profile 1 y) = 1/(3*π) := by rw [hi]; ring
  refine ⟨?_, (profile_int zero_lt_one).integrableOn, hm.symm ▸ strain_limit, hm⟩
  intro k hk
  rw [← (strain_profile k hk).2.2.2.tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun i => profile_rescale hk _

end Transport.Proofs
end
