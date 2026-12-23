/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallFolding
public import Transport.Proofs.EdgeProfile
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

lemma signed_bound (c : Params) (u : Fields) (f : Field) (hδ : layer δ) (t : ℝ) :
    |Edge.convection c u f δ t| ≤ absoluteFlux c u f δ t := by
  unfold Edge.convection absoluteFlux Edge.band
  exact (abs_add_le _ _).trans (add_le_add
    (intervalIntegral.abs_integral_le_integral_abs hδ.1.le)
    (intervalIntegral.abs_integral_le_integral_abs (by linarith [hδ.1])))

lemma wall_drift (hu : Solution c u .stressFree) (hf : smooth f) (hδ : layer δ) (ht : 0 ≤ t) :
    absoluteFlux c u f δ t ≤ X c u t *
      Edge.band δ (fun x => distance x * slice c (fluct c f) t x) := by
  have hq := fluct_regular hf.cont c
  have hv := hu.potential_smooth.dy
  have hc := (zonal_radial (hq.prod hv.neg.cont) c ht).abs
  have hd : ContinuousOn (fun x => distance x * slice c (fluct c f) t x) (Icc 0 1) :=
    (show Continuous (fun x => distance x) by unfold distance; fun_prop).continuousOn.mul
      (slice_cont hq c ht)
  change band δ _ ≤ X c u t * band δ _
  rw [← band_mul]
  apply band_mono hδ hc (hd.const_mul _)
  intro x hx
  have h := (wall_projected_speed c u hu t ht x hx).2.2
  have he : slice c (-dy u.φ) t x = slice c (dy u.φ) t x := by
    simp only [slice,neg_mul_neg]
  rw [he] at h
  refine (product_abs hq hv.cont c ht hx).trans ?_
  refine (mul_le_mul_of_nonneg_right h (slice_nonneg _ _ _ _)).trans_eq ?_
  ring

lemma wall_factor (hδ : 0 < δ) : √(4*δ^5/15) / δ = 2/√15 * δ^((3:ℝ)/2) := by
  have hp : (δ^((3:ℝ)/2))^2 = δ^3 := by
    rw [← Real.rpow_mul_natCast hδ.le]
    norm_num
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by positivity),mul_pow,div_pow,Real.sq_sqrt (by norm_num),hp]
  field_simp
  ring

end WallEstimate
open WallEstimate

theorem wall_strain_layer (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    |Edge.convection c u f δ t| ≤ WallStrain.absoluteFlux c u f δ t ∧
    WallStrain.absoluteFlux c u f δ t / δ ≤
      2/√15 * δ^((3:ℝ)/2) * WallStrain.X c u t *
        √(Lifted.gradient c f (Lifted.slope A d) t) := by
  refine ⟨signed_bound c u f hδ t,?_⟩
  have hb := (wall_drift hu hf hδ ht).trans
    (mul_le_mul_of_nonneg_left (wall_radial_pair c f hf hw δ hδ t ht) (Real.sqrt_nonneg _))
  have hg : normSq c (fluct c (dx f)) t ≤ Lifted.gradient c f (Lifted.slope A d) t :=
    (projected_lift c f hf A τ d h t ht).1.trans (le_add_of_nonneg_right (normSq_nonneg _ _ _))
  refine (div_le_div_of_nonneg_right hb hδ.1.le).trans ?_
  rw [← wall_factor hδ.1]
  rw [show WallStrain.X c u t * (√(4*δ^5/15) * √(normSq c (fluct c (dx f)) t)) / δ =
      √(4*δ^5/15)/δ * WallStrain.X c u t * √(normSq c (fluct c (dx f)) t) by ring]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg)
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hδ.1.le) (Real.sqrt_nonneg _))

theorem wall_strain_pv (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let f := u.ζ-u.n
    let g := Lifted.slope (-c.G) (Edge.derivative (-c.G) δ)
    |Edge.convection c u f δ t| / δ ≤ WallStrain.absoluteFlux c u f δ t / δ ∧
    WallStrain.absoluteFlux c u f δ t / δ ≤
      2/√15 * δ^((3:ℝ)/2) * WallStrain.X c u t * √(Lifted.gradient c f g t) := by
  have hs := wall_strain_layer c u hu (u.ζ-u.n) (smooth_disturbance hu)
    (wall_disturbance hu) (-c.G) _ _ (Edges.trace (-c.G) hδ) δ hδ t ht
  exact ⟨div_le_div_of_nonneg_right hs.1 hδ.1.le,hs.2⟩

theorem wall_strain_density (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    WallStrain.absoluteFlux c u u.n δ t / δ ≤
      2/√15 * δ^((3:ℝ)/2) * WallStrain.X c u t * √(Lifted.gradient c u.n g t) := by
  exact (wall_strain_layer c u hu u.n hu.density_smooth hu.zeroN
    c.G _ _ (Edges.trace c.G hδ) δ hδ t ht).2

end Transport.Proofs
end
