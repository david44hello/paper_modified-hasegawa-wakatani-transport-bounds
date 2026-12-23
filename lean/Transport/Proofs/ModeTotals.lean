/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SineMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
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
namespace Transport.Proofs.Channel

variable {c : Params} {f : Field} {t : ℝ}

theorem zonal_cont (hf : ContinuousOn (sectionAt f t) (cell c)) :
    ContinuousOn (zonal c f t) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := (cell_compact c).exists_bound_of_continuousOn hf
  have hf' (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ContinuousOn (f t x) (Icc 0 c.Ly) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx,hy⟩)
  have hi : IntegrableOn (fun _ : ℝ => B) (Icc 0 c.Ly) := continuousOn_const.integrableOn_Icc
  intro x hx
  unfold ContinuousWithinAt zonal
  simp only [intervalIntegral.integral_of_le c.period_pos.le,
    ← integral_Icc_eq_integral_Ioc]
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[Icc (0:ℝ) 1] x)
    (F := f t) (f := f t x) (fun _ => B) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy using
      (hf' y hy).integrableOn_Icc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ae_restrict_mem measurableSet_Icc).mono (fun y hy => hB (z,y) ⟨hz,hy⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have h : ContinuousOn (fun r => f t r y) (Icc (0:ℝ) 1) :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr,hy⟩)
    exact h x hx

theorem fluct_cont (hf : smooth f) (c : Params) (ht : 0 ≤ t) :
    ContinuousOn (sectionAt (fluct c f) t) (cell c) :=
  (hf.slice c ht).sub ((zonal_cont (hf.slice c ht)).comp continuousOn_fst
    (fun _ hp => hp.1))

private theorem sum_bound {g : Field} (hf : smooth f) (c : Params) (ht : 0 ≤ t)
    (hs : ContinuousOn (sectionAt g t) (cell c))
    (hg : ∀ x ∈ Icc (0:ℝ) 1, Continuous (g t x))
    (S : Finset ℤ) (he : ∀ m ∈ S, ∀ x ∈ Icc (0:ℝ) 1, yCoef c g t m x = yCoef c f t m x) :
    ∑ m ∈ S, moment c f t m ≤ normSq c g t := by
  let b (m : ℤ) (x : ℝ) := ‖yCoef c f t m x‖^2
  have hi (m : ℤ) (_ : m ∈ S) : IntervalIntegrable (b m) volume 0 1 :=
    ((y_cont hf c ht m).norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hz : ContinuousOn (zonal c (g*g) t) (Icc 0 1) := zonal_cont (hs.mul hs)
  unfold moment mass normSq mean
  rw [← intervalIntegral.integral_finsetSum (f := b) hi]
  apply intervalIntegral.integral_mono_on zero_le_one _
    (hz.intervalIntegrable_of_Icc zero_le_one)
  · intro x hx
    have h := y_parseval c (hg x hx)
    rw [← h.tsum_eq]
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
      (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _))
    intro m hm
    rw [he m hm x hx]
  · simpa only [← Finset.sum_apply] using! IntervalIntegrable.sum S hi

theorem moment_sum (hf : smooth f) (c : Params) (ht : 0 ≤ t) (S : Finset ℤ) :
    ∑ m ∈ S, moment c f t m ≤ normSq c f t :=
  sum_bound hf c ht (hf.slice c ht) (fun _ hx => hf.around ht hx) S
    (fun _ _ _ _ => rfl)

theorem gradient_sum (hf : smooth f) (c : Params) (ht : 0 ≤ t) (S : Finset ℤ) :
    ∑ m ∈ S, gradient c f t m ≤ gradSq c f t := by
  simp only [gradient,Finset.sum_add_distrib,gradSq]
  exact add_le_add (moment_sum hf.dx c ht S) (moment_sum hf.dy c ht S)

theorem projected_sum (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) (S : Finset ℤ) :
    ∑ m ∈ S.erase 0, moment c f t m ≤ normSq c (fluct c f) t :=
  sum_bound hf c ht (fluct_cont hf c ht) (fun _ hx => fluct_around c (hf.around ht hx)) _
    (fun _ hm _ hx => y_fluct hf pf ht hx (Finset.mem_erase.mp hm).1)

end Transport.Proofs.Channel
