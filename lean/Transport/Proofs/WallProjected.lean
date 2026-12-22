/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallModeBound
import Mathlib.Algebra.QuadraticDiscriminant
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

lemma slice_nonneg (c : Params) (f : Field) (t x : ℝ) : 0 ≤ slice c f t x := sqrt_nonneg _

lemma zonal_sq (c : Params) (f : Field) (t x : ℝ) : 0 ≤ zonal c (f*f) t x :=
  div_nonneg (intervalIntegral.integral_nonneg c.period_pos.le
    (fun _ _ => mul_self_nonneg _)) c.period_pos.le

lemma slice_sq (c : Params) (f : Field) (t x : ℝ) :
    slice c f t x ^ 2 = zonal c (f*f) t x := Real.sq_sqrt (zonal_sq c f t x)

lemma X_cont (hu : Solution c u .stressFree) : ContinuousOn (X c u) (Ici 0) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  exact (((fluct_norm_cont hz c).sqrt.const_mul _).mul (Master.projected_cont hz c).sqrt).sqrt

lemma avg_geom {X Y : ℝ → ℝ} (hx : ContinuousOn X (Ici 0)) (hy : ContinuousOn Y (Ici 0))
    (hx0 : ∀ t, 0 ≤ X t) (hy0 : ∀ t, 0 ≤ Y t) (hT : 0 < T) :
    avg (fun t => √(X t)*√(Y t)) T ≤ √(avg X T)*√(avg Y T) := by
  let B := fun t => √(X t)*√(Y t)
  have hB : ContinuousOn B (Ici 0) := hx.sqrt.mul hy.sqrt
  have h (a : ℝ) : 0 ≤ avg X T*(a*a)+(2*avg B T)*a+avg Y T := by
    have hq : 0 ≤ avg (fun t => (a*a)*X t + (2*a)*B t + Y t) T := by
      refine avg_nonneg (fun t => ?_) hT
      have hs := sq_nonneg (a*√(X t)+√(Y t))
      rw [add_sq,mul_pow,Real.sq_sqrt (hx0 _),Real.sq_sqrt (hy0 _)] at hs
      unfold B
      linarith only [hs]
    rw [avg_add (F := fun t => (a*a)*X t + (2*a)*B t)
      ((hx.const_mul (a*a)).add (hB.const_mul (2*a))) hy hT,
      avg_add (hx.const_mul _) (hB.const_mul _) hT,avg_mul,avg_mul] at hq
    linarith only [hq]
  have hd := discrim_le_zero h
  unfold discrim at hd
  rw [← Real.sqrt_mul (avg_nonneg hx0 hT)]
  apply Real.le_sqrt_of_sq_le
  change avg B T ^ 2 ≤ _
  linarith only [hd]

lemma avg_X (hu : Solution c u .stressFree) (hT : 0 < T) :
    avg (fun t => X c u t ^ 2) T ≤
      2/(3*π)*√(avg (normSq c (fluct c u.ζ)) T * avg (projectedGrad c u.ζ) T) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  simp_rw [X_sq,mul_assoc (2/(3*π))]
  rw [avg_mul,Real.sqrt_mul (avg_nonneg (normSq_nonneg _ _) hT)]
  exact mul_le_mul_of_nonneg_left (avg_geom (fluct_norm_cont hz c) (Master.projected_cont hz c)
    (normSq_nonneg _ _) (grad_nonneg _ _) hT) (by positivity)

end WallEstimate
open WallEstimate

theorem wall_projected_speed (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let V := WallStrain.slice c (-dy u.φ) t x
    let d := WallStrain.distance x
    V^2 ≤ 2*d^2*(∑' m, WallStrain.strainTermAt c u t m) ∧
    2*d^2*(∑' m, WallStrain.strainTermAt c u t m) ≤ d^2 * WallStrain.X c u t ^ 2 ∧
    V ≤ d * WallStrain.X c u t := by
  intro V d
  have h := Channel.y_parseval c (hu.potential_smooth.dy.neg.around ht hx)
  have hs := strain_bound hu ht
  have hv : V^2 ≤ 2*d^2*(∑' m, WallStrain.strainTermAt c u t m) := by
    unfold V
    rw [slice_sq]
    exact hasSum_le (fun m => (wall_velocity_mode c u hu t ht x hx m).2) h
      (hs.1.hasSum.mul_left (2*d^2))
  have he : 2*d^2*(∑' m, WallStrain.strainTermAt c u t m) ≤ d^2*WallStrain.X c u t ^ 2 := by
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)
  refine ⟨hv,he,le_of_sq_le_sq ?_ ?_⟩
  · rw [mul_pow]
    exact hv.trans he
  · exact mul_nonneg (le_min hx.1 (sub_nonneg.mpr hx.2)) (Real.sqrt_nonneg _)

theorem wall_strain_time (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let Z := avg (normSq c (fluct c u.ζ)) T
    let P := avg (gradSq c u.ζ) T
    let W := WallStrain.W c u T
    ContinuousOn (WallStrain.X c u) (Ici 0) ∧
    W^2 = avg (fun t => WallStrain.X c u t ^ 2) T ∧
    W^2 ≤ 2/(3*π)*√(Z * avg (projectedGrad c u.ζ) T) ∧
    2/(3*π)*√(Z * avg (projectedGrad c u.ζ) T) ≤ 2/(3*π)*√(Z*P) := by
  intro Z P W
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hw : W^2 = avg (fun t => WallStrain.X c u t ^ 2) T :=
    Real.sq_sqrt (avg_nonneg (fun _ => sq_nonneg _) hT)
  refine ⟨X_cont hu,hw,hw.le.trans (avg_X hu hT),?_⟩
  have hh : avg (projectedGrad c u.ζ) T ≤ P :=
    avg_mono (Master.projected_cont hz c) (grad_cont hz c)
      (fun _ ht => (wall_projected_gradient c u hu _ ht.le).2) hT
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hh (avg_nonneg (normSq_nonneg _ _) hT))) (by positivity)

end Transport.Proofs
end
