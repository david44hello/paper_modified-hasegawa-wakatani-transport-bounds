/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallFubini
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
namespace WallEstimate
open WallStrain Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {δ t x T : ℝ} {f g : Field} {m : ℤ}

open Layers

lemma fold_distance (hδ : layer δ) (F : ℝ → ℝ) :
    Edge.band δ (fun x => distance x * F x) =
      (∫ x in (0:ℝ)..δ, x * F x) + ∫ x in (0:ℝ)..δ, x * F (1-x) := by
  change band δ _ = _
  rw [band_fold]
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le hδ.1.le
    intro x hx
    simp only [distance,min_eq_left (by linarith [hδ.2,hx.2] : x ≤ 1-x)]
  · apply intervalIntegral.integral_congr_Ioo_of_le hδ.1.le
    intro x hx
    simp only [distance,sub_sub_cancel,min_eq_right (by linarith [hδ.2,hx.2] : x ≤ 1-x)]

lemma fold_bounds {a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(2*δ^5/15)*√a + √(2*δ^5/15)*√b ≤ √(4*δ^5/15)*√(a+b) := by
  have hh : √a+√b ≤ √2*√(a+b) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (add_nonneg ha hb)]
    linarith only [sq_nonneg (√a-√b),Real.sq_sqrt ha,Real.sq_sqrt hb]
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← Real.sqrt_mul (by positivity),show 2*δ^5/15*2 = 4*δ^5/15 by ring]

lemma two_walls (hδ : layer δ) (hF : Regular f) (ht : 0 ≤ t) (c : Params) :
    let R := slice c f t
    (∫ r in (0:ℝ)..δ, R r ^ 2) + (∫ r in (0:ℝ)..δ, R (1-r)^2) ≤ normSq c f t := by
  intro R
  have h := Edges.band_l2_le c hδ hF ht
  change band δ (zonal c (f*f) t) ≤ _ at h
  rw [band_fold] at h
  simpa only [R,slice_sq] using h

end WallEstimate
open WallEstimate

theorem wall_radial_pair (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    Edge.band δ (fun x => WallStrain.distance x * WallStrain.slice c (fluct c f) t x) ≤
      √(4*δ^5/15)*√(normSq c (fluct c (dx f)) t) := by
  have hl := wall_radial_fubini c f hf hw δ hδ t ht id (by simp)
  have hr := wall_radial_fubini c f hf hw δ hδ t ht (fun x => 1-x) (by simp)
  rw [fold_distance hδ]
  refine (add_le_add (hl.1.trans hl.2.2) (hr.1.trans hr.2.2)).trans ?_
  refine (fold_bounds hδ.1
    (intervalIntegral.integral_nonneg hδ.1.le (fun _ _ => sq_nonneg _))
    (intervalIntegral.integral_nonneg hδ.1.le (fun _ _ => sq_nonneg _))).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (two_walls hδ (fluct_regular hf.dx.cont c) ht c)) (Real.sqrt_nonneg _)

end Transport.Proofs
end
