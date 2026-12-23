/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Regularity
public import Transport.Proofs.Potential
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport

def sectionAt (f : Field) (t : ℝ) (p : ℝ × ℝ) := f t p.1 p.2
def cell (c : Params) := Icc (0:ℝ) 1 ×ˢ Icc 0 c.Ly

theorem cell_compact (c : Params) : IsCompact (cell c) := isCompact_Icc.prod isCompact_Icc

variable {f g : Field} {t x : ℝ} {c : Params}

theorem smooth.time (hf : smooth f) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    ContinuousOn (fun t => f t x y) (Ici 0) :=
  fun _ ht => (hf.hasDt ht hx y).continuousWithinAt

theorem smooth.radial (hf : smooth f) (ht : 0 ≤ t) (y : ℝ) :
    ContinuousOn (fun x => f t x y) (Icc 0 1) :=
  fun _ hx => (hf.hasDx ht hx y).continuousWithinAt

theorem smooth.around (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    Continuous (f t x) :=
  continuous_iff_continuousAt.mpr fun y => (hf.hasDy ht hx y).continuousAt

theorem smooth.slice (hf : smooth f) (c : Params) (ht : 0 ≤ t) :
    ContinuousOn (sectionAt f t) (cell c) :=
  hf.cont.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hp => ⟨ht,hp.1,mem_univ _⟩)

theorem smooth.integrable (hf : smooth f) (c : Params) (ht : 0 ≤ t) :
    IntegrableOn (sectionAt f t) (cell c) :=
  (hf.slice c ht).integrableOn_compact (cell_compact c)

theorem smooth.mean_eq (hf : smooth f) (c : Params) (ht : 0 ≤ t) :
    mean c f t = (∫ p in cell c, sectionAt f t p)/c.Ly := by
  have h := hf.integrable c ht
  rw [Measure.volume_eq_prod] at h
  rw [Measure.volume_eq_prod, cell, setIntegral_prod _ h]
  unfold mean zonal
  rw [intervalIntegral.integral_div, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]
  simp_rw [intervalIntegral.integral_of_le c.period_pos.le, integral_Icc_eq_integral_Ioc]
  rfl

theorem smooth.mean_rev (hf : smooth f) (c : Params) (ht : 0 ≤ t) :
    mean c f t = (∫ y in (0:ℝ)..c.Ly, ∫ x in (0:ℝ)..1, f t x y)/c.Ly := by
  rw [hf.mean_eq c ht, Measure.volume_eq_prod, cell, ← Measure.prod_restrict]
  have h := hf.integrable c ht
  rw [Measure.volume_eq_prod, cell, IntegrableOn, ← Measure.prod_restrict] at h
  rw [integral_prod_symm _ h]
  simp_rw [intervalIntegral.integral_of_le c.period_pos.le,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rfl

theorem smooth.bound (hf : smooth f) (c : Params) (T : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ p ∈ cell c, ‖sectionAt f t p‖ ≤ B := by
  have h : IsCompact (Icc 0 T ×ˢ cell c) := isCompact_Icc.prod (cell_compact c)
  have hsub : Icc 0 T ×ˢ cell c ⊆ slab := fun p hp => ⟨hp.1.1,hp.2.1,mem_univ _⟩
  obtain ⟨B,hB⟩ := h.exists_bound_of_continuousOn (hf.cont.mono hsub)
  exact ⟨B,fun s hs p hp => hB (s,p) ⟨hs,hp⟩⟩

theorem smooth.mean_cont (hf : smooth f) (c : Params) : ContinuousOn (mean c f) (Ici 0) := by
  intro t ht
  obtain ⟨B,hB⟩ := hf.bound c (t+1)
  have hi : IntegrableOn (fun _ : ℝ × ℝ => B) (cell c) :=
    continuousOn_const.integrableOn_compact (cell_compact c)
  rw [ContinuousWithinAt, hf.mean_eq c ht]
  have hv : ∀ᶠ z in 𝓝[Ici (0:ℝ)] t, z ∈ Icc 0 (t+1) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t < t+1 by linarith))]
      with z hz hz' using ⟨hz,le_of_lt hz'⟩
  have h := tendsto_integral_filter_of_dominated_convergence (F := sectionAt f)
    (f := sectionAt f t) (l := 𝓝[Ici 0] t) (μ := volume.restrict (cell c)) (fun _ => B)
    (hv.mono fun z hz => (hf.integrable c hz.1).aestronglyMeasurable)
    (hv.mono fun z hz => (ae_restrict_mem (cell_compact c).measurableSet).mono
      (fun p hp => hB z hz p hp)) hi
    ((ae_restrict_mem (cell_compact c).measurableSet).mono
      fun p hp => hf.time hp.1 p.2 t ht)
  exact (h.div_const c.Ly).congr' (hv.mono fun z hz => (hf.mean_eq c hz.1).symm)

theorem smooth.mean_deriv (hf : smooth f) (c : Params) (ht : 0 < t) :
    HasDerivAt (mean c f) (mean c (Transport.dt f) t) t := by
  obtain ⟨B,hB⟩ := hf.dt.bound c (t+1)
  have hi : IntegrableOn (fun _ : ℝ × ℝ => B) (cell c) :=
    continuousOn_const.integrableOn_compact (cell_compact c)
  have hv : Ioo 0 (t+1) ∈ 𝓝 t := Ioo_mem_nhds ht (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := sectionAt f)
    (F' := sectionAt (Transport.dt f)) (μ := volume.restrict (cell c)) (bound := fun _ => B)
    hv (by filter_upwards [hv] with z hz using
      (hf.integrable c hz.1.le).aestronglyMeasurable) (hf.integrable c ht.le)
    (hf.dt.integrable c ht.le).aestronglyMeasurable
    ((ae_restrict_mem (cell_compact c).measurableSet).mono
      fun p hp z hz => hB z (Ioo_subset_Icc_self hz) p hp) hi
    ((ae_restrict_mem (cell_compact c).measurableSet).mono fun p hp z hz =>
      (hf.hasDt hz.1.le hp.1 p.2).hasDerivAt (Ici_mem_nhds hz.1))
  rw [hf.dt.mean_eq c ht.le]
  exact (h.2.div_const c.Ly).congr_of_eventuallyEq (by
    filter_upwards [hv] with z hz using hf.mean_eq c hz.1.le)

end Transport
