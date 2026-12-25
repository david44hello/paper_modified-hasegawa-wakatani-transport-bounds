/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharedCost
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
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
namespace Shared
open SkewFlux SharedSpectrum Master
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

variable {A B : ℝ → Index → ℝ} {H : ℝ → ℝ}

lemma average_series (hT : 0 < T)
    (hc : ∀ z, ContinuousOn (fun t => A t z) (Ici 0))
    (hb : ∀ t ≥ 0, ∀ z, ‖A t z‖ ≤ B t z)
    (hs : ∀ t ≥ 0, Summable (B t))
    (hi : IntervalIntegrable (fun t => ∑' z, B t z) volume 0 T)
    (he : ∀ t ≥ 0, HasSum (A t) (H t)) :
    HasSum (fun z => avg (fun t => A t z) T) (avg H T) := by
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 T))
    (F := fun z t => A t z) (f := H) (fun z t => B t z)
    (fun z => (time_int (hc z) hT).1.aestronglyMeasurable)
    (fun z => ha.mono fun t ht => hb t ht.1.le z)
    (ha.mono fun t ht => hs t ht.1.le) hi.1 (ha.mono fun t ht => he t ht.1.le)
  simp only [avg,intervalIntegral.integral_of_le hT.le]
  exact h.div_const T

lemma total_integrable (hT : 0 < T)
    (hc : ∀ z, ContinuousOn (fun t => A t z) (Ici 0))
    (hn : ∀ t ≥ 0, ∀ z, 0 ≤ A t z)
    (hh : ContinuousOn H (Ici 0)) (hb : ∀ t ≥ 0, (∑' z, A t z) ≤ H t) :
    IntervalIntegrable (fun t => ∑' z, A t z) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
  refine (time_int hh hT).1.mono' (AEMeasurable.tsum (f := fun z t => A t z)
    (fun z => (time_int (hc z) hT).1.aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (tsum_nonneg (hn t ht.1.le))]
  exact hb t ht.1.le

lemma positive_average (hT : 0 < T)
    (hc : ∀ z, ContinuousOn (fun t => A t z) (Ici 0))
    (hn : ∀ t ≥ 0, ∀ z, 0 ≤ A t z)
    (hs : ∀ t ≥ 0, Summable (A t))
    (hi : IntervalIntegrable (fun t => ∑' z, A t z) volume 0 T) :
    HasSum (fun z => avg (fun t => A t z) T) (avg (fun t => ∑' z, A t z) T) :=
  average_series (A := A) (B := A) hT hc
    (fun t ht z => (Real.norm_of_nonneg (hn t ht z)).le) hs hi (fun t ht => (hs t ht).hasSum)

/-- A bounded nonnegative diagonal multiplier on the common PV spectrum
allows summation in either order with the time integral. -/
lemma weighted_average (hu : Test c u) (hT : 0 < T) {d : Index → ℝ} {C : ℝ}
    (hd : ∀ z, 0 ≤ d z) (hb : ∀ z, d z ≤ C) :
    let A := fun t z => d z * ‖pv c u t z‖^2
    (∀ t ≥ 0, Summable (A t)) ∧ IntervalIntegrable (fun t => ∑' z, A t z) volume 0 T ∧
    HasSum (fun z => d z * avg (fun t => ‖pv c u t z‖^2) T) (avg (fun t => ∑' z, A t z) T) := by
  intro A
  have hc (z) : ContinuousOn (fun t => A t z) (Ici 0) := ((pv_time hu z).norm.pow 2).const_mul _
  have hn (t) (_ : 0 ≤ t) (z) : 0 ≤ A t z := mul_nonneg (hd z) (sq_nonneg _)
  have he (t) (z) : A t z ≤ C * ‖pv c u t z‖^2 :=
    mul_le_mul_of_nonneg_right (hb z) (sq_nonneg _)
  have hs (t) (ht : 0 ≤ t) : Summable (A t) :=
    Summable.of_nonneg_of_le (hn t ht) (he t) ((pv_sum hu ht).summable.mul_left C)
  have hi := total_integrable (A := A) hT hc hn
    ((regular_norm_cont (fluct_regular hu.q.cont c) c).const_mul C)
    (fun t ht => hasSum_le (he t) (hs t ht).hasSum ((pv_sum hu ht).mul_left C))
  exact ⟨hs,hi,(positive_average (A := A) hT hc hn hs hi).congr_fun
    fun z => (avg_mul _ _ _).symm⟩

end Shared
end Transport.Proofs
end
