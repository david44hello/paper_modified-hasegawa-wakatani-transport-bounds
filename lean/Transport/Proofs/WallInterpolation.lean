/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ProjectedMoments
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
namespace WallEstimate
open WallStrain Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {δ t x T : ℝ} {f g : Field} {m : ℤ}

open SkewFlux

lemma eigen_positive (c : Params) (z : SkewFlux.Index) : 0 < eigenvalue c z := by
  unfold eigenvalue spectrum
  positivity

lemma root_bound {ι : Type} {u v f : ι → ℝ} {a b d : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hf : ∀ i, 0 ≤ f i)
    (ha : HasSum u a) (hb : HasSum v b) (hd : 0 ≤ d)
    (h : ∀ i, f i ≤ d * (√(u i) * √(v i))) :
    Summable f ∧ ∑' i, f i ≤ d * (√a * √b) := by
  have hsum (s : Finset ι) : ∑ i ∈ s, f i ≤ d * (√a * √b) := by
    refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hd
    refine (Real.sum_sqrt_mul_sqrt_le s hu hv).trans ?_
    have hu' := ha.summable.sum_le_tsum s (fun i _ => hu i)
    have hv' := hb.summable.sum_le_tsum s (fun i _ => hv i)
    rw [ha.tsum_eq] at hu'
    rw [hb.tsum_eq] at hv'
    gcongr
  exact ⟨summable_of_sum_le hf hsum, Real.tsum_le_of_sum_le hf hsum⟩

lemma half_nonneg (c : Params) (u : Fields) (t : ℝ) (z : SkewFlux.Index) :
    0 ≤ halfTerm c u t z := by
  unfold halfTerm modePower
  dsimp only
  positivity

lemma half_bound (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    Summable (halfTerm c u t) ∧ (∑' z, halfTerm c u t z) ≤
      √(normSq c (fluct c u.ζ) t)*√(projectedGrad c u.ζ t) := by
  obtain ⟨_,hz,hp⟩ := wall_projected_moments c u hu t ht
  rw [← one_mul (√(normSq c (fluct c u.ζ) t)*_)]
  refine root_bound (u := fun z => eigenvalue c z ^ 2 * modePower c u t z)
    (v := fun z => eigenvalue c z ^ 3 * modePower c u t z) (fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun z => mul_nonneg (pow_nonneg (eigen_positive c z).le _) (sq_nonneg _))
    (half_nonneg c u t) hz hp zero_le_one ?_
  intro z
  have hs := eigen_positive c z
  have hn : 0 ≤ modePower c u t z := sq_nonneg _
  rw [one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp only [halfTerm,mul_pow,Real.sq_sqrt hs.le]
  exact le_of_eq (by ring)

lemma strain_nonneg (k : ℝ) : 0 ≤ strainSum k :=
  tsum_nonneg fun _ => by unfold strainTerm spectrum; positivity

lemma strain_le (k : ℝ) : strainSum |k| ≤ 1/(3*π) := by
  by_cases h : k = 0
  · simp [h,strainSum,strainTerm]
    positivity
  exact (strain_strict _ (abs_pos.mpr h)).le

lemma strain_term_nn (c : Params) (u : Fields) (t : ℝ) (m : ℤ) :
    0 ≤ strainTermAt c u t m :=
  mul_nonneg (strain_nonneg _) (tsum_nonneg (fun _ => half_nonneg _ _ _ _))

lemma strain_bound (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    Summable (strainTermAt c u t) ∧ 2*(∑' m, strainTermAt c u t m) ≤ X c u t ^ 2 := by
  obtain ⟨hs,h⟩ := half_bound hu ht
  have he (m : ℤ) : strainTermAt c u t m ≤ 1/(3*π)*(∑' i, halfTerm c u t (m,i)) :=
    mul_le_mul_of_nonneg_right (strain_le _) (tsum_nonneg (fun _ => half_nonneg _ _ _ _))
  have hv := hs.prod.mul_left (1/(3*π))
  have hu' := Summable.of_nonneg_of_le (strain_term_nn c u t) he hv
  refine ⟨hu',?_⟩
  have hw := hu'.tsum_le_tsum he hv
  rw [tsum_mul_left,← hs.tsum_prod] at hw
  rw [X_sq]
  refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 1/(3*π)))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end WallEstimate
open WallEstimate

theorem wall_interpolation (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    Summable (WallStrain.halfTerm c u t) ∧
    (∑' z, WallStrain.halfTerm c u t z) ≤
      √(normSq c (fluct c u.ζ) t)*√(projectedGrad c u.ζ t) ∧
    Summable (WallStrain.strainTermAt c u t) ∧
    2*(∑' m, WallStrain.strainTermAt c u t m) ≤ WallStrain.X c u t ^ 2 := by
  exact ⟨(half_bound hu ht).1,(half_bound hu ht).2,strain_bound hu ht⟩

end Transport.Proofs
end
