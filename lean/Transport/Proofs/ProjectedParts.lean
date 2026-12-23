/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ProjectedDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
noncomputable section
open Set Real MeasureTheory
namespace Transport.Proofs

variable {f g : Field} {c : Params} {t : ℝ}

lemma fluct_wall (c : Params) (hw : WallZero g) : WallZero (fluct c g) := by
  intro t ht x hx y
  simp [fluct,zonal,show g t x = (fun _ => 0) from funext (hw t ht x hx)]

lemma projected_parts_x (c : Params) (hf : smooth f) (hg : smooth g)
    (hw : WallZero g) (ht : 0 ≤ t) :
    mean c (dx f * fluct c g) t + mean c (f * fluct c (dx g)) t = 0 := by
  have h1 := Regular.prod hf.dx.cont (fluct_regular hg.cont c)
  have h2 := Regular.prod hf.cont (fluct_regular hg.dx.cont c)
  rw [← regular_add h1 h2 c ht,
    regular_rev (f := dx f * fluct c g + f * fluct c (dx g)) (h1.add h2) c ht]
  have he (y : ℝ) :
      (∫ x in (0:ℝ)..1, (dx f * fluct c g + f * fluct c (dx g)) t x y) = 0 := by
    let H (x : ℝ) := f t x y * fluct c g t x y
    have hC : ContinuousOn H (Icc 0 1) :=
      (hf.radial ht y).mul (regular_radial (fluct_regular hg.cont c) ht y)
    have hI := (regular_radial (f := dx f * fluct c g + f * fluct c (dx g))
      (h1.add h2) ht y).intervalIntegrable_of_Icc zero_le_one (μ := volume)
    have hD (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
        HasDerivAt H ((dx f * fluct c g + f * fluct c (dx g)) t x y) x := by
      have hx' := Ioo_subset_Icc_self hx
      exact ((hf.hasDx ht hx' y).mul (fluct_dx hg c ht hx' y)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hC hD hI]
    simp only [H,fluct_wall c hw t ht 0 (by simp) y,fluct_wall c hw t ht 1 (by simp) y,
      mul_zero,sub_zero]
  simp_rw [he]
  simp

lemma projected_parts_y (hf : smooth f) (hg : smooth g) (pf : PeriodicY c f)
    (pg : PeriodicY c g) (ht : 0 ≤ t) :
    mean c (dy f * fluct c g) t + mean c (f * dy g) t = 0 := by
  have h1 := Regular.prod hf.dy.cont (fluct_regular hg.cont c)
  have h2 := (hf.mul hg.dy).cont
  rw [← regular_add h1 h2 c ht]
  let h := dy f * fluct c g + f * dy g
  have he : mean c h t = mean c 0 t := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hI : Continuous (h t x) := regular_slice (f := h) (h1.add h2) ht hx'
    have hD (y : ℝ) : HasDerivAt (fun z => f t x z * fluct c g t x z) (h t x y) y :=
      (hf.hasDy ht hx' y).mul (fluct_dy hg c ht hx' y)
    unfold zonal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hD y)
      (hI.intervalIntegrable _ _)]
    have hf0 : f t x c.Ly = f t x 0 := by simpa using pf t ht x hx' 0
    have hg0 : g t x c.Ly = g t x 0 := by simpa using pg t ht x hx' 0
    simp [fluct,hf0,hg0]
  exact he.trans (by simp [mean,zonal])

theorem projected_lap (hf : smooth f) (hp : PeriodicY c f) (hw : WallZero f) (ht : 0 ≤ t) :
    mean c (lap f * fluct c f) t ≤ 0 := by
  have hx := projected_parts_x c hf.dx hf hw ht
  have hy := projected_parts_y hf.dy hf hp.dy hp ht
  have hv := projected_mean c hf.dx.cont hf.dx.cont ht
  change mean c ((dx (dx f) + dy (dy f)) * fluct c f) t ≤ 0
  rw [add_mul,regular_add (Regular.prod hf.dx.dx.cont (fluct_regular hf.cont c))
    (Regular.prod hf.dy.dy.cont (fluct_regular hf.cont c)) c ht]
  have h0 := normSq_nonneg c (fluct c (dx f)) t
  have h1 := normSq_nonneg c (dy f) t
  unfold normSq at h0 h1
  linarith only [hx,hy,hv,h0,h1]

end Transport.Proofs
end
