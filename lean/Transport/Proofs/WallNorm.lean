/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.EdgeAbsorb
public import Transport.Proofs.ProjectedWall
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

open Lifted WeakLift
theorem projected_lift (c : Params) (f : Field) (hf : smooth f)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d) (t : ℝ) (ht : 0 ≤ t) :
    normSq c (fluct c (dx f)) t ≤ normSq c (dx f - Lifted.radial (Lifted.slope A d)) t ∧
    projectedGrad c f t ≤ Lifted.gradient c f (Lifted.slope A d) t := by
  let p := zonal c (dx f) t
  let g := Lifted.slope A d
  have hp : ContinuousOn p (Icc 0 1) := zonal_radial hf.dx.cont c ht
  have hi : IntervalIntegrable (fun x => p x^2) volume 0 1 :=
    (hp.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (slope_square h).1
  have hh := (product_int (int_slope h) hp).const_mul 2
  have he : normSq c (fluct c (dx f)) t = normSq c (dx f - radial p) t := rfl
  have hz : 2 * mean c (radialWeight g (dx f)) t ≤ cost p + cost g := by
    rw [weight_eq,cost,cost,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi hg]
    apply intervalIntegral.integral_mono_on zero_le_one hh (hi.add hg)
    intro x _
    change 2*(g x*p x) ≤ p x^2 + g x^2
    linarith only [sq_nonneg (p x-g x)]
  have h0 : mean c (radialWeight p (dx f)) t = cost p := by
    rw [weight_eq,cost]
    simp only [p,sq]
  have hc : normSq c (fluct c (dx f)) t ≤ normSq c (dx f - radial g) t := by
    rw [he,shifted_norm c hf.dx hp.integrableOn_Icc (hp.pow 2).integrableOn_Icc ht,h0,
      shifted_norm c hf.dx (int_slope h) (slope_square h).1 ht]
    unfold g at hz
    linarith only [hz]
  exact ⟨hc,add_le_add hc (projected_le c hf.dy.cont ht)⟩

namespace Edges
open Layers
variable {c : Params} {δ t : ℝ} {f g : Field}

lemma regular_walls (c : Params) (h : layer δ) (hf : Regular f) (ht : 0 ≤ t) :
    Edge.band δ (zonal c f t) = walls c δ f t := by
  rw [walls,strip_zonal c h.1.le (left_sub h) hf ht,
    strip_zonal c (by linarith [h.1]) (right_sub h) hf ht]
  rfl

lemma band_l2 (c : Params) (h : layer δ) (hf : Regular f) (hg : Regular g)
    (hw : WallZero f) (ht : 0 ≤ t)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, HasDerivWithinAt (fun r => f t r y) (g t x y) (Icc 0 1) x) :
    Edge.band δ (zonal c (f*f) t) ≤ 4*δ^2/π^2*Edge.band δ (zonal c (g*g) t) := by
  have hh := hf.prod hf
  have hi := hg.prod hg
  have hδ := h.1
  rw [regular_walls c h hh ht,regular_walls c h hi ht,walls_eq c h hh ht,walls_eq c h hi ht,
    ← mul_div_assoc,← intervalIntegral.integral_const_mul]
  apply div_le_div_of_nonneg_right _ c.period_pos.le
  apply intervalIntegral.integral_mono_on c.period_pos.le (band_int c h hh ht)
    ((band_int c h hi ht).const_mul _)
  intro y _
  have hx := regular_radial hg ht y
  have hl := radial_left (f := fun x => f t x y) (g := fun x => g t x y) hδ
    (fun _ ha => (hd _ (left_sub h ha) y).mono (left_sub h))
    (hx.mono (left_sub h)) (hw t ht 0 (by simp) y)
  have hr := radial_right (f := fun x => f t x y) (g := fun x => g t x y)
    (show 1-δ < 1 by linarith)
    (fun _ ha => (hd _ (right_sub h ha) y).mono (right_sub h))
    (hx.mono (right_sub h)) (hw t ht 1 (by simp) y)
  rw [sub_zero] at hl
  rw [sub_sub_cancel] at hr
  simp only [band,Pi.mul_apply,← sq,mul_add]
  exact add_le_add hl hr

lemma band_l2_le (c : Params) (h : layer δ) (hf : Regular f) (ht : 0 ≤ t) :
    Edge.band δ (zonal c (f*f) t) ≤ normSq c f t := by
  have hi := hf.prod hf
  rw [regular_walls c h hi ht,walls_eq c h hi ht,normSq,regular_rev hi c ht]
  apply div_le_div_of_nonneg_right _ c.period_pos.le
  apply intervalIntegral.integral_mono_on c.period_pos.le (band_int c h hi ht)
    (radial_int c zero_le_one (Subset.refl _) hi ht)
  intro y _
  simp only [Pi.mul_apply,← sq]
  exact band_sq_le h (regular_radial hf ht y)

end Edges

theorem projected_layer_norms (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (f : Field) (hf : smooth f) (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let q := fluct c f
    let qx := fluct c (dx f)
    let v := dy u.φ
    let vx := dx v
    Edge.band δ (zonal c (q*q) t) ≤ 4*δ^2/π^2*Edge.band δ (zonal c (qx*qx) t) ∧
    Edge.band δ (zonal c (v*v) t) ≤ 4*δ^2/π^2*Edge.band δ (zonal c (vx*vx) t) := by
  exact ⟨Edges.band_l2 c hδ (fluct_regular hf.cont c) (fluct_regular hf.dx.cont c)
    (fluct_wall c hw) ht (fun _ hx y => fluct_dx hf c ht hx y),
    Edges.band_l2 c hδ hu.potential_smooth.dy.cont hu.potential_smooth.dy.dx.cont
      hu.zeroφ.dy ht (fun _ hx y => hu.potential_smooth.dy.hasDx ht hx y)⟩

end Transport.Proofs
end
