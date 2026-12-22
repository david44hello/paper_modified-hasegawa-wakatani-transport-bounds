/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialLimit
public import Transport.Defs.Onset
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
namespace FourierForm
open Master Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {P : Profile} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

/-- The constant cosine of the radial derivative is zero because the two
boundary traces coincide. -/
lemma derivative_zero (hf : smooth f) (hw : WallZero f) (c : Params)
    (ht : 0 ≤ t) (m : ℤ) : reflectCoef 1 (yCoef c (dx f) t m) 0 = 0 := by
  have h0 := y_wall c hw ht (by simp : (0:ℝ) ∈ ({0,1}:Set ℝ)) m
  have h1 := y_wall c hw ht (by simp : (1:ℝ) ∈ ({0,1}:Set ℝ)) m
  have hf' := y_cont hf c ht m
  have hg' := y_cont hf.dx c ht m
  have hd := reflect_deriv (-1) hf' hg' (fun x hx => y_dx hf c ht m hx)
  rw [neg_neg] at hd
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (by norm_num : (-1:ℝ) ≤ 1) (reflect_cont hf' (σ := -1) (by simp [h0])) hd
    ((reflect_cont hg' (one_mul _)).intervalIntegrable_of_Icc (by norm_num))
  have hz : (∫ x in (-1:ℝ)..1, reflect 1 (yCoef c (dx f) t m) x) = 0 := by
    rw [hi]
    simp [reflect,h1]
  rw [reflectCoef,fourierCoeffOn_eq_integral]
  simp only [neg_zero,fourier_zero,one_smul,hz,smul_zero]

lemma projected_moment (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    HasSum (fun m : ℤ => if m=0 then 0 else moment c f t m) (normSq c (fluct c f) t) := by
  have hp : Weight.Admissible (fun _ => 1) := by
    refine ⟨continuousOn_const.integrableOn_Icc,⟨1,Eventually.of_forall (fun _ =>
      ⟨zero_lt_one,le_rfl⟩)⟩,by simp⟩
  have he : radialWeight (fun _ => 1) (fluct c f * fluct c f) = fluct c f * fluct c f := by
    funext t x y
    simp [radialWeight]
  have hs := Radial.sum_moment hp hf.cont ht c
  rw [he] at hs
  refine hs.congr_fun fun m => ?_
  unfold Radial.moment
  rw [← Radial.interval_eq]
  by_cases hm : m = 0
  · subst m
    have hz : (∫ x in (0:ℝ)..1, 1*‖yCoef c (fluct c f) t 0 x‖^2) = 0 := by
      refine Eq.trans (b := ∫ _ in (0:ℝ)..1, (0:ℝ)) ?_ (by simp)
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      simp [y_zero,zonal,fluct_integral c (hf.around ht (Ioo_subset_Icc_self hx))]
    simp only [hz,↓reduceIte]
  rw [ite_eq_right hm]
  unfold moment mass
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  simp only [one_mul,y_fluct hf pf ht (Ioo_subset_Icc_self hx) hm]

theorem gradient_exact (hf : smooth f) (hw : WallZero f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    HasSum (loss c f t) (projectedGrad c f t) := by
  obtain ⟨B,_,hs⟩ := gradient_projected_sum hf hw pf ht
  have hg := (projected_moment hf.dx pf.dx ht).add (projected_moment hf.dy pf.dy ht)
  have he (m : ℤ) :
      HasSum (fun i => loss c f t (m,i))
        ((if m=0 then 0 else moment c (dx f) t m)+(if m=0 then 0 else moment c (dy f) t m)) := by
    by_cases hm : m = 0
    · simp [hm,loss]
    · simpa only [loss,hm,↓reduceIte,eigen,mode,derivative_zero hf hw c ht,gradient,
        norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using gradient_sine hf hw pf ht hm
  have h : B = projectedGrad c f t := (hs.prod_fiberwise he).unique hg
  rwa [← h]

end FourierForm
end Transport.Proofs
