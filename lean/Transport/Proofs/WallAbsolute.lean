/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.WallNorm
public import Transport.Proofs.WallRate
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

namespace Edges
open Layers
variable {c : Params} {δ t x : ℝ} {f v : Field}

lemma slice_abs (c : Params) (hf : Regular f) (hv : Regular v) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (k : ℝ) :
    2*k*|zonal c (f*(-v)) t x| ≤ k^2*zonal c (v*v) t x + zonal c (f*f) t x := by
  have h1 := (regular_slice (hf.prod hv) ht hx).intervalIntegrable (μ := volume) 0 c.Ly
  have h2 := (regular_slice (hv.prod hv) ht hx).intervalIntegrable (μ := volume) 0 c.Ly
  have h3 := (regular_slice (hf.prod hf) ht hx).intervalIntegrable (μ := volume) 0 c.Ly
  have ha (a : ℝ) :
      2*a*zonal c (f*v) t x ≤ a^2*zonal c (v*v) t x + zonal c (f*f) t x := by
    unfold zonal
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h2.const_mul _) h3]
    apply div_le_div_of_nonneg_right _ c.period_pos.le
    apply intervalIntegral.integral_mono_on c.period_pos.le (h1.const_mul _) ((h2.const_mul _).add h3)
    intro y _
    simp only [Pi.mul_apply]
    linarith only [sq_nonneg (a*v t x y-f t x y)]
  have he : zonal c (f*(-v)) t x = -zonal c (f*v) t x := by
    simp only [mul_neg,zonal,Pi.neg_apply,intervalIntegral.integral_neg,neg_div]
  rw [he,abs_neg]
  rcases le_total 0 (zonal c (f*v) t x) with hh|hh
  · rw [abs_of_nonneg hh]; exact ha k
  · rw [abs_of_nonpos hh]; linarith only [ha (-k)]

lemma integral_abs (c : Params) (hf : Regular f) (hv : Regular v) (h : layer δ)
    (ht : 0 ≤ t) (k : ℝ) :
    2*k*Edge.band δ (fun x => |zonal c (f*(-v)) t x|) ≤
      k^2*Edge.band δ (zonal c (v*v) t) + Edge.band δ (zonal c (f*f) t) := by
  have h1 := (zonal_radial (hf.prod (show Regular (-v) from hv.neg)) c ht).abs
  have h2 := (zonal_radial (hv.prod hv) c ht).const_mul (k^2)
  have h3 := zonal_radial (hf.prod hf) c ht
  unfold Edge.band
  change 2*k*band δ (fun x => |zonal c (f*(-v)) t x|) ≤
    k^2*band δ (zonal c (v*v) t) + band δ (zonal c (f*f) t)
  rw [← band_mul,← band_mul,← band_add h h2 h3]
  exact band_mono h (h1.const_mul _) (h2.add h3) (fun _ hx => slice_abs c hf hv ht hx k)

end Edges

theorem absolute_layer_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (f : Field) (hf : smooth f) (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    Edge.band δ (fun x => |zonal c (fluct c f * (-dy u.φ)) t x|) / δ ≤
      2*δ/π^2 * √(normSq c (fluct c u.ζ) t) *
        √(Lifted.gradient c f (Lifted.slope A d) t) := by
  let v := dy u.φ
  let q := fluct c f
  let Z := normSq c (fluct c u.ζ) t
  let H := Lifted.gradient c f (Lifted.slope A d) t
  let B := Edge.band δ (fun x => |zonal c (q*(-v)) t x|)
  let C := 2*δ^2/π^2
  have hδ' := hδ.1
  have hC : 0 < C := by unfold C; positivity
  have hZ : 0 ≤ Z := normSq_nonneg _ _ _
  have hH : 0 ≤ H := add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)
  obtain ⟨hq,hv⟩ := projected_layer_norms c u hu f hf hw δ hδ t ht
  have h1 : Edge.band δ (zonal c (q*q) t) ≤ 4*δ^2/π^2*H := by
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Edges.band_l2_le c hδ (fluct_regular hf.dx.cont c) ht).trans ?_
    exact (projected_lift c f hf A τ d h t ht).1.trans
      (le_add_of_nonneg_right (normSq_nonneg _ _ _))
  have h2 : Edge.band δ (zonal c (v*v) t) ≤ 4*δ^2/π^2*(Z/4) := by
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Edges.band_l2_le c hδ hu.potential_smooth.dy.dx.cont ht).trans ?_
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 4)]
    exact projected_velocity c u hu t ht
  have hs : B/C ≤ √Z*√H := by
    apply Layers.optimize_pair hZ hH
    intro k
    rw [← mul_div_assoc,div_le_iff₀' hC]
    have hp : Regular v := hu.potential_smooth.dy.cont
    have hr : Regular q := fluct_regular hf.cont c
    have hb : 2*(2*k)*B ≤ (2*k)^2*(4*δ^2/π^2*(Z/4)) + 4*δ^2/π^2*H :=
      (Edges.integral_abs c hr hp hδ ht (2*k)).trans
        (add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) h1)
    unfold C
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [hb]
  rw [div_le_iff₀ hC] at hs
  rw [div_le_iff₀ hδ']
  exact hs.trans_eq (by unfold C Z H; ring)

end Transport.Proofs
end
