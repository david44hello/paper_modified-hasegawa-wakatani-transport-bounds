/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterSpectral
public import Transport.Defs.WeightedBounds
public import Transport.Proofs.ProjectedDerivative
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
namespace Radial
open Master Clip Channel

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

abbrev interval : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

lemma interval_eq (F : ℝ → ℝ) : (∫ x in (0:ℝ)..1, F x) = ∫ x, F x ∂interval := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]

lemma mean_eq (c : Params) (p : ℝ → ℝ) (f : Field) (t : ℝ) :
    mean c (radialWeight p f) t = ∫ x, p x * zonal c f t x ∂interval := by
  rw [mean,interval_eq]
  simp only [zonal,radialWeight,intervalIntegral.integral_const_mul,mul_div_assoc]

lemma upper_bound (hp : Weight.Admissible p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂interval, p x ∈ Icc 0 B := by
  obtain ⟨B,hB⟩ := hp.2.1
  exact ⟨max B 0,le_max_right _ _,hB.mono fun _ h => ⟨h.1.le,h.2.trans (le_max_left _ _)⟩⟩

lemma positive_ae (hp : Weight.Admissible p) : ∀ᵐ x ∂interval, 0 ≤ p x := by
  obtain ⟨_,_,h⟩ := upper_bound hp
  exact h.mono fun _ h => h.1

lemma product_int (hp : Weight.Admissible p) (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    Integrable (fun x => p x*zonal c f t x) interval :=
  hp.1.mul_continuousOn (zonal_radial hf c ht) isCompact_Icc

lemma time_cont (hp : Weight.Admissible p) (hf : Regular f) (c : Params) :
    ContinuousOn (mean c (radialWeight p f)) (Ici 0) := by
  intro t ht
  have hv : ContinuousOn (fun z : ℝ × ℝ => zonal c f z.1 z.2) (Ici 0 ×ˢ Icc 0 1) :=
    (hf.center c).comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
      (show MapsTo (fun z : ℝ × ℝ => (z.1,z.2,0)) (Ici 0 ×ˢ Icc 0 1) slab from
        fun _ h => ⟨h.1,h.2,mem_univ _⟩)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hv.mono (Set.prod_mono (Icc_subset_Ici_self : Icc 0 (t+1) ⊆ Ici 0) (Subset.refl _)))
  have hn : ∀ᶠ z in 𝓝[Ici 0] t, z ∈ Icc 0 (t+1) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show t < t+1 by linarith))] with z hz hy using ⟨hz,le_of_lt hy⟩
  unfold ContinuousWithinAt
  rw [show mean c (radialWeight p f) = _ from funext (mean_eq c p f)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖p x‖*B)
    ?_ ?_ (hp.1.norm.mul_const B) ?_
  · filter_upwards [hn] with z hz using (product_int hp hf c hz.1).aestronglyMeasurable
  · filter_upwards [hn] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (z,x) ⟨hz,hx⟩) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hc : ContinuousOn (fun z => zonal c f z x) (Ici 0) :=
      hv.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hx⟩)
    exact (hc.const_mul (p x)) t ht

def variance (c : Params) (u : Fields) (p : ℝ → ℝ) :=
  let q := fluct c (u.ζ-u.n)
  mean c (radialWeight p (q*q))

lemma continuous_variance (hu : Solution c u .stressFree) (hp : Weight.Admissible p) :
    ContinuousOn (variance c u p) (Ici 0) := by
  have hq := fluct_regular (smooth_disturbance hu).cont c
  exact time_cont hp (hq.prod hq) c

end Radial
end Transport.Proofs
