/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Centering
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Transport.Proofs
open Layers

variable {f : Field} {t x : ℝ}

theorem regular_radial (hf : Regular f) (ht : 0 ≤ t) (y : ℝ) :
    ContinuousOn (fun x => f t x y) (Icc (0:ℝ) 1) :=
  hf.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
    (show MapsTo (fun x => (t,x,y)) (Icc 0 1) slab from fun _ hx => ⟨ht,hx,mem_univ _⟩)

theorem zonal_radial (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    ContinuousOn (zonal c f t) (Icc 0 1) :=
  regular_radial (hf.center c) ht 0

private lemma primitive {F g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 1))
    (he : ∀ x ∈ Icc (0:ℝ) 1, (∫ r in (0:ℝ)..x, g r) = F x - F 0)
    (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt F (g x) (Icc 0 1) x := by
  let d (r : ℝ) := g (max 0 (min r 1))
  have hd : Continuous d := by
    apply hc.comp_continuous (by fun_prop : Continuous (fun r : ℝ => max 0 (min r 1)))
    exact fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have hm (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : d r = g r := by
    unfold d
    rw [min_eq_left hr.2,max_eq_right hr.1]
  have hid (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      F r = (∫ a in (0:ℝ)..r, d a) + F 0 := by
    have hh : (∫ a in (0:ℝ)..r, d a) = ∫ a in (0:ℝ)..r, g a := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hr.1]
      exact fun _ ha => hm _ ⟨ha.1,ha.2.trans hr.2⟩
    rw [hh,he r hr,sub_add_cancel]
  have hh := (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 x)
    hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt).add_const (F 0)
  rw [hm x hx] at hh
  exact hh.hasDerivWithinAt.congr (fun r hr => hid r hr) (hid x hx)

theorem zonal_dx (hf : smooth f) (c : Params) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (zonal c f t) (zonal c (dx f) t x) (Icc 0 1) x := by
  apply primitive (zonal_radial hf.dx.cont c ht) _ hx
  intro r hr
  have hs := Icc_subset_Icc (le_refl (0:ℝ)) hr.2
  have hh (y : ℝ) : (∫ z in (0:ℝ)..r, dx f t z y) = f t r y - f t 0 y := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 ((hf.radial ht y).mono hs)
    · intro z hz
      exact (hf.hasDx ht (hs (Ioo_subset_Icc_self hz)) y).hasDerivAt
        (Icc_mem_nhds hz.1 (hz.2.trans_le hr.2))
    · exact ((hf.dx.radial ht y).mono hs).intervalIntegrable_of_Icc hr.1
  rw [← strip_zonal c hr.1 hs hf.dx.cont ht, strip]
  simp_rw [hh]
  rw [intervalIntegral.integral_sub ((hf.around ht hr).intervalIntegrable _ _)
    ((hf.around ht ⟨le_rfl,zero_le_one⟩).intervalIntegrable _ _), sub_div]
  rfl

theorem fluct_dx (hf : smooth f) (c : Params) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    HasDerivWithinAt (fun r => fluct c f t r y) (fluct c (dx f) t x y) (Icc 0 1) x :=
  (hf.hasDx ht hx y).sub (zonal_dx hf c ht hx)

theorem fluct_dy (hf : smooth f) (c : Params) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    HasDerivAt (fluct c f t x) (dy f t x y) y :=
  (hf.hasDy ht hx y).sub_const (zonal c f t x)

end Transport.Proofs
end
