/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Search
public import Transport.Proofs.SearchSeries
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.OpenPos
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


open Search
namespace FiniteSearch
variable {d : ℕ} {c : Params} {P : Profile} {x y : Point d} {t : ℝ}

lemma weight_integral (x : Point d) :
    (∫ s in (0:ℝ)..1, Search.weight x s) = x.g := by
  simp only [Search.weight]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((Master.series_cont _).intervalIntegrable _ _),Master.series_integral (valid x.p)]
  simp

end FiniteSearch
open FiniteSearch

theorem search_zero_variance (d : ℕ) (x : Search.Point d) (m : ℝ)
    (hf : Search.floor x m) (hg : x.g = 0) :
    (∫ s in (0:ℝ)..1, Search.weight x s) = 0 ∧
    (∀ s ∈ Icc (0:ℝ) 1, Search.weight x s = 0) ∧ x.p = 0 := by
  have he := (weight_integral x).trans hg
  have hc : Continuous (Search.weight x) := continuous_const.add (Master.series_cont _)
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] Search.weight x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [hg,mul_zero,Pi.zero_apply] using hf s hs
  have hi := he
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at hi
  have hz : Set.EqOn (Search.weight x) 0 (Icc (0:ℝ) 1) :=
    Measure.eqOn_of_ae_eq ((integral_eq_zero_iff_of_nonneg_ae hn hc.integrableOn_Icc).mp hi)
      hc.continuousOn continuousOn_const (by rw [interior_Icc,closure_Ioo zero_ne_one])
  refine ⟨he,fun _ hs => hz hs,?_⟩
  have hs : (∫ s in (0:ℝ)..1, cosSeries (series x.p) s ^ 2) = 0 := by
    have h := intervalIntegral.integral_congr_Ioo_of_le zero_le_one (μ := volume)
      (f := fun s => cosSeries (series x.p) s ^ 2) (g := fun _ => (0:ℝ)) (by
        intro s h
        have h0 : x.g + cosSeries (series x.p) s = 0 := hz (Ioo_subset_Icc_self h)
        rw [hg,zero_add] at h0
        simp [h0])
    exact h.trans intervalIntegral.integral_zero
  rw [Master.series_cost (valid x.p),FiniteSearch.cost] at hs
  exact zero_vec (by linarith only [hs])

end Transport.Proofs
end
