/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExactEnergy
public import Transport.Proofs.RadialMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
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

namespace WeakLift
open Lifted
variable {A t T : ℝ} {c : Params} {u : Fields} {τ d p b : ℝ → ℝ} {f : Field}

lemma affine_trace (A : ℝ) : Trace A (fun x => A*(1-x)) (fun _ => -A) := by
  refine ⟨by simp,by simp,by fun_prop,continuousOn_const.integrableOn_Icc,
    continuousOn_const.integrableOn_Icc,?_⟩
  intro ψ ψ' hc hd hh
  have ha : ContinuousOn (fun x : ℝ => A*(1-x)) (Icc 0 1) := by fun_prop
  have h1 := (hc.const_mul (-A)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h2 : IntervalIntegrable (fun x => A*(1-x)*ψ' x) volume 0 1 :=
    (ha.mul hd).intervalIntegrable_of_Icc zero_le_one
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (ha.mul hc) (fun x hx => show HasDerivAt (fun x => A*(1-x)*ψ x)
      (-A*ψ x + A*(1-x)*ψ' x) x from by
        convert! (((hasDerivAt_id' x).const_sub 1).const_mul A).mul (hh x hx) using 1
        ring) (h1.add h2)
  change (∫ x in (0:ℝ)..1, -A*ψ x + A*(1-x)*ψ' x) = _ at h3
  rw [intervalIntegral.integral_add h1 h2] at h3
  simp only [Pi.mul_apply] at h3
  linarith only [h3]

lemma offset_cont (h : Trace A τ d) : ContinuousOn (offset A τ) (Icc 0 1) :=
  h.continuous.sub (affine_trace A).continuous

lemma int_slope (h : Trace A τ d) : IntegrableOn (slope A d) (Icc 0 1) :=
  h.integrable.add (continuousOn_const (c := A)).integrableOn_Icc

lemma int_d (h : Trace A τ d) : (∫ x in (0:ℝ)..1, d x) = -A := by
  have hi := h.parts (fun _ => 1) (fun _ => 0) continuousOn_const continuousOn_const
    (fun x _ => hasDerivAt_const x _)
  simp only [mul_zero,mul_one,intervalIntegral.integral_zero,h.right,h.left] at hi
  linarith

lemma product_int {q : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1)) :
    IntervalIntegrable (fun x => p x*q x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    (hp.mul_continuousOn hq isCompact_Icc)

lemma slope_square (h : Trace A τ d) :
    IntegrableOn (fun x => slope A d x ^ 2) (Icc 0 1) ∧ cost (slope A d) = cost d - A^2 := by
  have he : (fun x => slope A d x ^ 2) = (fun x => d x^2 + (2*A)*d x + A^2) := by
    funext x
    unfold Lifted.slope
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr h.square
  have hj := ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    h.integrable).const_mul (2*A)
  unfold cost
  rw [he]
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      ((hi.add hj).add intervalIntegrable_const)
  · rw [intervalIntegral.integral_add (hi.add hj) intervalIntegrable_const,
      intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,int_d h,
      intervalIntegral.integral_const,smul_eq_mul]
    ring

lemma offset_parts (h : Trace A τ d) {ψ ψ' : ℝ → ℝ} (hc : ContinuousOn ψ (Icc 0 1))
    (hd : ContinuousOn ψ' (Icc 0 1)) (hh : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt ψ (ψ' x) x) :
    (∫ x in (0:ℝ)..1, offset A τ x*ψ' x) = -(∫ x in (0:ℝ)..1, slope A d x*ψ x) := by
  simp only [offset,Lifted.slope,sub_mul,add_mul]
  rw [intervalIntegral.integral_sub (product_int h.continuous.integrableOn_Icc hd)
    (product_int (affine_trace A).continuous.integrableOn_Icc hd),
    h.parts ψ ψ' hc hd hh,(affine_trace A).parts ψ ψ' hc hd hh,
    intervalIntegral.integral_add (product_int h.integrable hc) (product_int
      (continuousOn_const (c := A)).integrableOn_Icc hc),h.left,h.right]
  simp only [neg_mul,intervalIntegral.integral_neg]
  ring

lemma radial_regular (hb : ContinuousOn b (Icc 0 1)) : Regular (radial b) :=
  hb.comp (continuous_fst.comp continuous_snd).continuousOn
    (show MapsTo (fun z : ℝ × ℝ × ℝ => z.2.1) slab (Icc 0 1) from fun _ h => h.2.1)

lemma weight_eq (c : Params) (p : ℝ → ℝ) (f : Field) (t : ℝ) :
    mean c (radialWeight p f) t = ∫ x in (0:ℝ)..1, p x*zonal c f t x := by
  simp only [mean,zonal,radialWeight,intervalIntegral.integral_const_mul,mul_div_assoc]

lemma weight_parts (c : Params) (h : Trace A τ d) (hf : smooth f) (ht : 0 ≤ t) :
    mean c (radialWeight (offset A τ) (dx f)) t =
      -mean c (radialWeight (Lifted.slope A d) f) t := by
  rw [weight_eq,weight_eq]
  exact offset_parts h (zonal_radial hf.cont c ht) (zonal_radial hf.dx.cont c ht)
    (fun x hx => (zonal_dx hf c ht (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))

lemma slope_cont (c : Params) (h : Trace A τ d) (hf : smooth f) :
    ContinuousOn (mean c (radialWeight (Lifted.slope A d) f)) (Ici 0) := by
  have he : ContinuousOn (mean c (radialWeight (offset A τ) (dx f))) (Ici 0) :=
    regular_mean_cont ((radial_regular (offset_cont h)).prod hf.dx.cont) c
  refine he.neg.congr fun t ht => ?_
  simp only [Pi.neg_apply,weight_parts c h hf ht,neg_neg]

lemma weight_time (c : Params) (hb : ContinuousOn b (Icc 0 1)) (hf : smooth f) (ht : 0 < t) :
    HasDerivAt (mean c (radialWeight b f)) (mean c (radialWeight b (dt f)) t) t := by
  let a (x : ℝ) := b (max 0 (min x 1))
  have ha : Continuous a := by
    apply hb.comp_continuous (by fun_prop : Continuous (fun x : ℝ => max 0 (min x 1)))
    exact fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have he {g : Field} (hg : smooth g) {s : ℝ} (hs : 0 ≤ s) :
      mean c (radialWeight b g) s = Layers.strip c 0 1 (Layers.weight a g) s := by
    rw [Layers.strip_zonal c zero_le_one (Subset.refl _) (Layers.weight_cont ha hg) hs]
    apply mean_congr
    intro x hx y
    simp only [radialWeight,Layers.weight,a,min_eq_left hx.2.le,max_eq_right hx.1.le]
  rw [he hf.dt ht.le]
  refine (Layers.bias_deriv c ha hf ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using he hf (le_of_lt hs)

end WeakLift

end Transport.Proofs
end
