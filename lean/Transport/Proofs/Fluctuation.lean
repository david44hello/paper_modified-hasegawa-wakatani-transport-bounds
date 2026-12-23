/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Moments
public import Transport.Proofs.TimeMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs
open Layers

abbrev Regular (f : Field) := ContinuousOn (unpack f) slab

variable {f g : Field} {c : Params} {t x : ℝ}

theorem regular_slice (hf : Regular f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    Continuous (f t x) :=
  continuousOn_univ.mp (hf.comp (continuousOn_const.prodMk
    (continuousOn_const.prodMk continuousOn_id))
    (show MapsTo (fun y => (t,x,y)) univ slab from fun _ _ => ⟨ht,hx,mem_univ _⟩))

theorem zonal_regular (hf : Regular f) (c : Params) :
    Regular (fun t x _ => zonal c f t x) := by
  intro p hp
  have hs : Icc 0 (p.1+1) ×ˢ cell c ⊆ slab := fun _ h => ⟨h.1.1,h.2.1,mem_univ _⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (cell_compact c)).exists_bound_of_continuousOn (hf.mono hs)
  have hv : ∀ᶠ z in 𝓝[slab] p, z ∈ slab ∧ z.1 < p.1+1 := by
    have hu : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 p, z.1 < p.1+1 :=
      continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with z hz hw using ⟨hz,hw⟩
  unfold ContinuousWithinAt unpack zonal
  simp only [intervalIntegral.integral_of_le c.period_pos.le, ← integral_Icc_eq_integral_Ioc]
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun (z : ℝ × ℝ × ℝ) => f z.1 z.2.1) (fun _ => B)
  · filter_upwards [hv] with z hz
    exact (regular_slice hf hz.1.1 hz.1.2.1).integrableOn_Icc.aestronglyMeasurable
  · filter_upwards [hv] with z hz
    exact (ae_restrict_mem measurableSet_Icc).mono fun y hy =>
      hB (z.1,z.2.1,y) ⟨⟨hz.1.1,hz.2.le⟩,hz.1.2.1,hy⟩
  · exact continuousOn_const.integrableOn_Icc
  · apply Eventually.of_forall
    intro y
    have hm : MapsTo (fun z : ℝ × ℝ × ℝ => (z.1,z.2.1,y)) slab slab :=
      fun _ hz => ⟨hz.1,hz.2.1,mem_univ _⟩
    exact (hf.comp (continuousOn_fst.prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk continuousOn_const)) hm) p hp

theorem fluct_regular (hf : Regular f) (c : Params) : Regular (fluct c f) :=
  hf.sub (zonal_regular hf c)

theorem regular_mean_eq (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    mean c f t = (∫ p in rect c 0 1, sectionAt f t p)/c.Ly := by
  exact (strip_zonal c zero_le_one (Subset.refl _) hf ht).symm.trans
    (strip_eq c zero_le_one (Subset.refl _) hf ht)

theorem regular_mean_cont (hf : Regular f) (c : Params) :
    ContinuousOn (mean c f) (Ici 0) :=
  (strip_cont c zero_le_one (Subset.refl _) hf).congr
    (fun _ ht => (strip_zonal c zero_le_one (Subset.refl _) hf ht).symm)

theorem regular_norm_cont (hf : Regular f) (c : Params) :
    ContinuousOn (normSq c f) (Ici 0) :=
  regular_mean_cont (f := f*f) (hf.mul hf) c

theorem fluct_norm_cont (hf : smooth f) (c : Params) :
    ContinuousOn (normSq c (fluct c f)) (Ici 0) :=
  regular_norm_cont (fluct_regular hf.cont c) c

theorem regular_add (hf : Regular f) (hg : Regular g) (c : Params) (ht : 0 ≤ t) :
    mean c (f+g) t = mean c f t + mean c g t := by
  rw [regular_mean_eq (f := f+g) (hf.add hg) c ht, regular_mean_eq hf c ht,
      regular_mean_eq hg c ht, ← add_div, ← integral_add
        (rect_int c (Subset.refl _) hf ht) (rect_int c (Subset.refl _) hg ht)]
  rfl

theorem regular_sub (hf : Regular f) (hg : Regular g) (c : Params) (ht : 0 ≤ t) :
    mean c (f-g) t = mean c f t - mean c g t := by
  rw [sub_eq_add_neg, regular_add hf (g := -g) hg.neg c ht, mean_neg, sub_eq_add_neg]

theorem regular_rev (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    mean c f t = (∫ y in (0:ℝ)..c.Ly, ∫ x in (0:ℝ)..1, f t x y)/c.Ly :=
  (strip_zonal c zero_le_one (Subset.refl _) hf ht).symm

end Transport.Proofs
end
