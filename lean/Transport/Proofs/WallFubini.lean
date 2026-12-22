/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallTraces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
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
variable {R F : ℝ → ℝ}

def triangular (δ r : ℝ) := (δ^2-r^2)/2

lemma triangular_cont (δ : ℝ) : Continuous (triangular δ) := by unfold triangular; fun_prop

lemma kernel_sq (δ : ℝ) :
    (∫ r in (0:ℝ)..δ, triangular δ r ^ 2) = 2*δ^5/15 := by
  let P (r : ℝ) := δ^4*r/4 - δ^2*r^3/6 + r^5/20
  have hd (x : ℝ) : HasDerivAt P (triangular δ x ^ 2) x := by
    have h := hasDerivAt_id' x
    convert! (((h.const_mul (δ^4)).div_const 4).sub
      (((h.pow 3).const_mul (δ^2)).div_const 6)).add ((h.pow 5).div_const 20) using 1
    unfold triangular
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((triangular_cont δ).pow 2).intervalIntegrable _ _)]
  unfold P
  ring

lemma primitive_deriv (hδ : 0 < δ) (hR : ContinuousOn R (Icc 0 δ)) {x : ℝ}
    (hx : x ∈ Icc 0 δ) :
    HasDerivWithinAt (fun z => ∫ r in (0:ℝ)..z, R r) (R x) (Icc 0 δ) x := by
  let d (r : ℝ) := R (max 0 (min r δ))
  have hd : Continuous d := by
    refine hR.comp_continuous (by fun_prop : Continuous (fun r : ℝ => max 0 (min r δ))) ?_
    exact fun _ => ⟨le_max_left _ _,max_le hδ.le (min_le_right _ _)⟩
  have hm (r) (hr : r ∈ Icc 0 δ) : d r = R r := by
    unfold d
    rw [min_eq_left hr.2,max_eq_right hr.1]
  have he (z) (hz : z ∈ Icc 0 δ) :
      (∫ r in (0:ℝ)..z, R r) = ∫ r in (0:ℝ)..z, d r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hz.1]
    exact fun r hr => (hm r ⟨hr.1,hr.2.trans hz.2⟩).symm
  have h := intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 x)
    hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  rw [hm x hx] at h
  exact h.hasDerivWithinAt.congr he (he x hx)

lemma triangle_identity (hδ : 0 < δ) (hR : ContinuousOn R (Icc 0 δ)) :
    (∫ r in (0:ℝ)..δ, triangular δ r * R r) =
      ∫ x in (0:ℝ)..δ, x * (∫ r in (0:ℝ)..x, R r) := by
  let J (x : ℝ) := ∫ r in (0:ℝ)..x, R r
  have h1 (x) (_ : x ∈ uIcc 0 δ) :
      HasDerivWithinAt (triangular δ) (-x) (uIcc 0 δ) x := by
    apply HasDerivAt.hasDerivWithinAt
    convert! ((((hasDerivAt_id' x).pow 2).const_sub (δ^2)).div_const 2) using 1
    ring
  have h2 (x) (hx : x ∈ uIcc 0 δ) : HasDerivWithinAt J (R x) (uIcc 0 δ) x := by
    rw [uIcc_of_le hδ.le] at hx ⊢
    exact primitive_deriv hδ hR hx
  have hi : IntervalIntegrable (fun x : ℝ => -x) volume 0 δ :=
    continuous_neg.intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt h1 h2 hi
    (hR.intervalIntegrable_of_Icc hδ.le)]
  simp [J,triangular,neg_mul,intervalIntegral.integral_neg]

lemma integral_pair (hδ : 0 < δ) (hF : ContinuousOn F (Icc 0 δ))
    (hR : ContinuousOn R (Icc 0 δ)) :
    (∫ r in (0:ℝ)..δ, F r * R r) ≤
      √(∫ r in (0:ℝ)..δ, F r ^ 2) * √(∫ r in (0:ℝ)..δ, R r ^ 2) := by
  apply optimize_pair (intervalIntegral.integral_nonneg hδ.le (fun _ _ => sq_nonneg _))
    (intervalIntegral.integral_nonneg hδ.le (fun _ _ => sq_nonneg _))
  intro a
  have h1 : IntervalIntegrable (fun x => F x * R x) volume 0 δ := (hF.mul hR).intervalIntegrable_of_Icc (μ := volume) hδ.le
  have h2 : IntervalIntegrable (fun x => F x^2) volume 0 δ := (hF.pow 2).intervalIntegrable_of_Icc (μ := volume) hδ.le
  have h3 : IntervalIntegrable (fun x => R x^2) volume 0 δ := (hR.pow 2).intervalIntegrable_of_Icc (μ := volume) hδ.le
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h2.const_mul _) h3]
  apply intervalIntegral.integral_mono_on hδ.le (h1.const_mul _) ((h2.const_mul _).add h3)
  intro r _
  linarith only [sq_nonneg (a*F r-R r)]

lemma one_wall (hδ : 0 < δ) (hF : ContinuousOn F (Icc 0 δ))
    (hR : ContinuousOn R (Icc 0 δ))
    (h : ∀ x ∈ Icc 0 δ, F x ≤ ∫ r in (0:ℝ)..x, R r) :
    let I := ∫ r in (0:ℝ)..δ, (δ^2-r^2)/2 * R r
    (∫ x in (0:ℝ)..δ, x * F x) ≤ I ∧
    I = (∫ x in (0:ℝ)..δ, x * (∫ r in (0:ℝ)..x, R r)) ∧
    I ≤ √(2*δ^5/15) * √(∫ r in (0:ℝ)..δ, (R r)^2) := by
  have he := triangle_identity hδ hR
  refine ⟨?_,he,?_⟩
  · have hi : ContinuousOn (fun x => ∫ r in (0:ℝ)..x, R r) (Icc 0 δ) :=
      fun _ hx => (primitive_deriv hδ hR hx).continuousWithinAt
    unfold triangular at he
    rw [he]
    exact intervalIntegral.integral_mono_on hδ.le
      ((continuousOn_id.mul hF).intervalIntegrable_of_Icc hδ.le)
      ((continuousOn_id.mul hi).intervalIntegrable_of_Icc hδ.le)
      (fun x hx => mul_le_mul_of_nonneg_left (h x hx) hx.1)
  · rw [← kernel_sq δ]
    exact integral_pair hδ (triangular_cont δ).continuousOn hR

lemma reflect_mem (hδ : layer δ) : MapsTo (fun x => 1-x) (Icc 0 δ) (Icc (0:ℝ) 1) :=
  fun _ hx => ⟨sub_nonneg.mpr (left_sub hδ hx).2,sub_le_self _ hx.1⟩

end WallEstimate
open WallEstimate

theorem wall_radial_fubini (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ e ∈ ({id, fun x : ℝ => 1-x} : Set (ℝ → ℝ)),
    let F := fun x => WallStrain.slice c (fluct c f) t (e x)
    let R := fun x => WallStrain.slice c (fluct c (dx f)) t (e x)
    let I := ∫ r in (0:ℝ)..δ, (δ^2-r^2)/2 * R r
    (∫ x in (0:ℝ)..δ, x * F x) ≤ I ∧
    I = (∫ x in (0:ℝ)..δ, x * (∫ r in (0:ℝ)..x, R r)) ∧
    I ≤ √(2*δ^5/15) * √(∫ r in (0:ℝ)..δ, (R r)^2) := by
  have hF := slice_cont (fluct_regular hf.cont c) c ht
  have hR := slice_cont (fluct_regular hf.dx.cont c) c ht
  intro e he
  rcases he with rfl|he
  · exact one_wall hδ.1 (hF.mono (Layers.left_sub hδ)) (hR.mono (Layers.left_sub hδ))
      (fun x hx => (wall_slice_trace c f hf hw t ht x (Layers.left_sub hδ hx)).1)
  · rw [Set.mem_singleton_iff] at he
    subst e
    refine one_wall hδ.1 (hF.comp (by fun_prop) (reflect_mem hδ))
      (hR.comp (by fun_prop) (reflect_mem hδ)) ?_
    intro x hx
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    exact (wall_slice_trace c f hf hw t ht (1-x) (reflect_mem hδ hx)).2

end Transport.Proofs
end
