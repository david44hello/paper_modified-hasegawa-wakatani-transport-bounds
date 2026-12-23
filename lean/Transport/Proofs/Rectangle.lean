/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Spatial
public import Transport.Proofs.LayerCost
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs.Layers

def rect (c : Params) (a b : ℝ) := Icc a b ×ˢ Icc 0 c.Ly

def strip (c : Params) (a b : ℝ) (f : Field) (t : ℝ) :=
  (∫ y in (0:ℝ)..c.Ly, ∫ x in a..b, f t x y) / c.Ly

def walls (c : Params) (δ : ℝ) (f : Field) (t : ℝ) :=
  strip c 0 δ f t + strip c (1-δ) 1 f t

def weight (w : ℝ → ℝ) (f : Field) : Field := fun t x y => w x*f t x y

variable {a b t δ : ℝ} {c : Params} {f : Field} {w : ℝ → ℝ}

lemma weight_cont (hw : Continuous w) (hf : smooth f) : ContinuousOn (unpack (weight w f)) slab :=
  (hw.comp (continuous_fst.comp continuous_snd)).continuousOn.mul hf.cont

private lemma rect_compact (c : Params) (a b : ℝ) : IsCompact (rect c a b) :=
  isCompact_Icc.prod isCompact_Icc

lemma rect_int (c : Params) (hs : Icc a b ⊆ Icc (0:ℝ) 1)
    (hf : ContinuousOn (unpack f) slab) (ht : 0 ≤ t) :
    IntegrableOn (sectionAt f t) (rect c a b) :=
  (hf.comp (continuousOn_const.prodMk continuousOn_id)
    (show MapsTo (fun p : ℝ × ℝ => (t,p)) (rect c a b) slab from
      fun _ hp => ⟨ht,hs hp.1,mem_univ _⟩)).integrableOn_compact (rect_compact c a b)

lemma radial_int (c : Params) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (0:ℝ) 1)
    (hf : ContinuousOn (unpack f) slab) (ht : 0 ≤ t) :
    IntervalIntegrable (fun y => ∫ x in a..b, f t x y) volume 0 c.Ly := by
  have hi := rect_int c hs hf ht
  rw [Measure.volume_eq_prod, rect, IntegrableOn, ← Measure.prod_restrict] at hi
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le c.period_pos.le]
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact hi.integral_prod_right

lemma strip_eq (c : Params) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (0:ℝ) 1)
    (hf : ContinuousOn (unpack f) slab) (ht : 0 ≤ t) :
    strip c a b f t = (∫ p in rect c a b, sectionAt f t p)/c.Ly := by
  have hi := rect_int c hs hf ht
  rw [Measure.volume_eq_prod, rect, IntegrableOn, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, rect, ← Measure.prod_restrict, integral_prod_symm _ hi]
  simp only [strip, intervalIntegral.integral_of_le c.period_pos.le,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc, sectionAt]

lemma strip_cont (c : Params) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (0:ℝ) 1)
    (hf : ContinuousOn (unpack f) slab) : ContinuousOn (strip c a b f) (Ici 0) := by
  intro t ht
  have hk := rect_compact c a b
  have hsub : Icc 0 (t+1) ×ˢ rect c a b ⊆ slab := fun _ hp =>
    ⟨hp.1.1, hs hp.2.1,mem_univ _⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn (hf.mono hsub)
  have hi : IntegrableOn (fun _ : ℝ × ℝ => B) (rect c a b) :=
    continuousOn_const.integrableOn_compact hk
  rw [ContinuousWithinAt, strip_eq c hab hs hf ht]
  have hv : ∀ᶠ z in 𝓝[Ici (0:ℝ)] t, z ∈ Icc 0 (t+1) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t < t+1 by linarith))]
      with z hz hz' using ⟨hz,le_of_lt hz'⟩
  have h := tendsto_integral_filter_of_dominated_convergence (F := sectionAt f)
    (f := sectionAt f t) (l := 𝓝[Ici 0] t) (μ := volume.restrict (rect c a b)) (fun _ => B)
    (hv.mono fun z hz => (rect_int c hs hf hz.1).aestronglyMeasurable)
    (hv.mono fun z hz => (ae_restrict_mem hk.measurableSet).mono
      (fun p hp => hB (z,p) ⟨hz,hp⟩)) hi
    ((ae_restrict_mem hk.measurableSet).mono fun p hp =>
      (hf.comp (continuousOn_id.prodMk continuousOn_const)
        (show MapsTo (fun z => (z,p)) (Ici (0:ℝ)) slab from
          fun _ hz => ⟨hz,hs hp.1,mem_univ _⟩)) t ht)
  exact (h.div_const c.Ly).congr' (hv.mono fun z hz => (strip_eq c hab hs hf hz.1).symm)

lemma walls_cont (c : Params) (h : layer δ) (hf : smooth f) :
    ContinuousOn (walls c δ f) (Ici 0) :=
  (strip_cont c h.1.le (left_sub h) hf.cont).add
    (strip_cont c (by linarith [h.1]) (right_sub h) hf.cont)

lemma walls_eq (c : Params) (h : layer δ) (hf : ContinuousOn (unpack f) slab) (ht : 0 ≤ t) :
    walls c δ f t = (∫ y in (0:ℝ)..c.Ly, band δ (fun x => f t x y))/c.Ly := by
  unfold walls strip band
  rw [intervalIntegral.integral_add (radial_int c h.1.le (left_sub h) hf ht)
    (radial_int c (by linarith [h.1]) (right_sub h) hf ht), add_div]

lemma bias_deriv (c : Params) (hw : Continuous w) (hf : smooth f) (ht : 0 < t) :
    HasDerivAt (strip c 0 1 (weight w f)) (strip c 0 1 (weight w (dt f)) t) t := by
  have hB' := weight_cont hw hf.dt
  have hs : Icc 0 (t+1) ×ˢ cell c ⊆ slab := fun _ hp => ⟨hp.1.1,hp.2.1,mem_univ _⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (cell_compact c)).exists_bound_of_continuousOn (hB'.mono hs)
  have hi : IntegrableOn (fun _ : ℝ × ℝ => B) (cell c) :=
    continuousOn_const.integrableOn_compact (cell_compact c)
  have hv : Ioo 0 (t+1) ∈ 𝓝 t := Ioo_mem_nhds ht (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := sectionAt (weight w f)) (F' := sectionAt (weight w (dt f)))
    (μ := volume.restrict (cell c)) (bound := fun _ => B) hv
    (by filter_upwards [hv] with z hz using
      (rect_int c (Subset.refl _) (weight_cont hw hf) hz.1.le).aestronglyMeasurable)
    (rect_int c (Subset.refl _) (weight_cont hw hf) ht.le)
    (rect_int c (Subset.refl _) hB' ht.le).aestronglyMeasurable
    ((ae_restrict_mem (cell_compact c).measurableSet).mono
      fun p hp z hz => hB (z,p) ⟨Ioo_subset_Icc_self hz,hp⟩) hi
    ((ae_restrict_mem (cell_compact c).measurableSet).mono fun p hp z hz =>
      ((hf.hasDt hz.1.le hp.1 p.2).hasDerivAt (Ici_mem_nhds hz.1)).const_mul (w p.1))
  rw [strip_eq c zero_le_one (Subset.refl _) hB' ht.le]
  exact (h.2.div_const c.Ly).congr_of_eventuallyEq (by
    filter_upwards [hv] with z hz using strip_eq c zero_le_one (Subset.refl _)
      (weight_cont hw hf) hz.1.le)

end Transport.Proofs.Layers
end
