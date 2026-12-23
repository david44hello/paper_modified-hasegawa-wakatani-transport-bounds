/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallFubini
public import Transport.Proofs.WeakRadial
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory



namespace RadialEnergy
open Lifted WeakLift
variable {f g : ℝ → ℝ}

lemma young (hg : IntegrableOn g (Icc 0 1))
    (hs : IntegrableOn (fun x => g x^2) (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1)) :
    -(2*π^2)*(∫ x in (0:ℝ)..1, g x*f x) ≤ cost g + π^4*cost f := by
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hs
  have h2 : IntervalIntegrable (fun x => f x^2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  rw [cost,cost,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1 (h2.const_mul _)]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((product_int hg hf).const_mul _) (h1.add (h2.const_mul _))
  intro x _
  linarith only [sq_nonneg (g x + π^2*f x)]

lemma smooth_both (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ContinuousOn g (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    π^2*cost f ≤ cost g := by
  have h := radial_both zero_lt_one hf hg h0 h1
  unfold cost
  rw [sub_zero,one_pow,one_div,inv_mul_eq_div,le_div_iff₀' (by positivity)] at h
  exact h

/-- Center a primitive and integrate once more to get a zero-boundary
test function. This transfers the smooth inequality to weak derivatives. -/
lemma auxiliary (hf : ContinuousOn f (Icc 0 1)) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h (f x) x) ∧ π^2*cost h ≤ cost f := by
  let H := fun x => ∫ r in (0:ℝ)..x, f r
  let h := fun x => H x - ∫ r in (0:ℝ)..1, H r
  let w := fun x => ∫ r in (0:ℝ)..x, h r
  have hd (x) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt H (f x) (Icc 0 1) x :=
    WallEstimate.primitive_deriv zero_lt_one hf hx
  have hH : ContinuousOn H (Icc 0 1) := fun x hx => (hd x hx).continuousWithinAt
  have hc : ContinuousOn h (Icc 0 1) := hH.sub continuousOn_const
  have hh (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt h (f x) x :=
    ((hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).sub_const _
  have hw (x) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt w (h x) (Icc 0 1) x :=
    WallEstimate.primitive_deriv zero_lt_one hc hx
  have hwc : ContinuousOn w (Icc 0 1) := fun x hx => (hw x hx).continuousWithinAt
  have h0 : w 0 = 0 := by simp [w]
  have h1 : w 1 = 0 := by
    unfold w h
    rw [intervalIntegral.integral_sub (hH.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const,intervalIntegral.integral_const]
    simp
  have hi : IntervalIntegrable (fun x => f x * w x) volume 0 1 :=
    (hf.mul hwc).intervalIntegrable_of_Icc zero_le_one
  have hj : IntervalIntegrable (fun x => h x^2) volume 0 1 :=
    (hc.pow 2).intervalIntegrable_of_Icc zero_le_one
  have he : (∫ x in (0:ℝ)..1, f x * w x + h x^2) = h 1*w 1 - h 0*w 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hc.mul hwc) _ (hi.add hj)
    intro x hx
    rw [sq]
    exact (hh x hx).mul ((hw x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))
  rw [intervalIntegral.integral_add hi hj,h0,h1,mul_zero,mul_zero,sub_zero] at he
  change (∫ x in (0:ℝ)..1, f x*w x) + cost h = 0 at he
  have hy := young hf.integrableOn_Icc (hf.pow 2).integrableOn_Icc hwc
  rw [eq_neg_of_add_eq_zero_left he] at hy
  refine ⟨h,hc,hh,?_⟩
  linarith only [hy,mul_le_mul_of_nonneg_left (smooth_both hw hc h0 h1) (sq_nonneg π)]

end RadialEnergy

theorem weak_poincare (f g : ℝ → ℝ) (hf : Lifted.Trace 0 f g) :
    π^2 * Lifted.cost f ≤ Lifted.cost g := by
  obtain ⟨h,hc,hd,hh⟩ := RadialEnergy.auxiliary hf.continuous
  have he := hf.parts h f hc hf.continuous hd
  rw [hf.left,hf.right,zero_mul,zero_mul,sub_zero,zero_sub] at he
  simp only [← sq] at he
  have hy := RadialEnergy.young hf.integrable hf.square hc
  rw [show (∫ x in (0:ℝ)..1, g x*h x) = -Lifted.cost f by
    unfold Lifted.cost
    rw [he,neg_neg]] at hy
  linarith only [hy,mul_le_mul_of_nonneg_left hh (sq_nonneg π)]

end Transport.Proofs
end
