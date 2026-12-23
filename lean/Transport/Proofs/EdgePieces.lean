/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.WeakBalances
import Mathlib.Topology.Order.LiminfLimsup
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

namespace Edges
open Edge
variable {δ a b m : ℝ} {f g : ℝ → ℝ}

def mask (δ : ℝ) := Iic δ ∪ Ici (1-δ)

lemma measurable (δ : ℝ) : MeasurableSet (mask δ) :=
  measurableSet_Iic.union measurableSet_Ici

lemma deriv_int (A δ : ℝ) : IntegrableOn (derivative A δ) (Icc 0 1) := by
  have he : derivative A δ = (mask δ).indicator (fun _ => -A/(2*δ)) := by
    funext x
    simp [derivative,mask,Set.indicator]
  rw [he]
  exact (continuousOn_const (c := -A/(2*δ))).integrableOn_Icc.indicator (measurable δ)

lemma deriv_sq (A δ : ℝ) :
    IntegrableOn (fun x => derivative A δ x ^ 2) (Icc 0 1) := by
  have he : (fun x => derivative A δ x ^ 2) = (mask δ).indicator (fun _ => (-A/(2*δ))^2) := by
    funext x
    simp only [derivative,mask,Set.indicator,mem_union,mem_Iic,mem_Ici]
    split <;> simp
  rw [he]
  exact (continuousOn_const (c := (-A/(2*δ))^2)).integrableOn_Icc.indicator (measurable δ)

lemma layers (h : layer δ) (hf : IntegrableOn f (Icc 0 1))
    (hl : ∀ x ∈ Ioo (0:ℝ) δ, f x = g x)
    (hm : ∀ x ∈ Ioo δ (1-δ), f x = 0)
    (hr : ∀ x ∈ Ioo (1-δ) 1, f x = g x) :
    (∫ x in (0:ℝ)..1, f x) = Edge.band δ g := by
  have hδ := h.1
  have hmid : δ ≤ 1-δ := by linarith [h.2]
  have hR : 1-δ ≤ 1 := by linarith
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf.mono_set (Icc_subset_Icc ha hb))
  have he : (∫ x in δ..1-δ, f x) = 0 := by
    have hz : (∫ x in δ..1-δ, f x) = ∫ _ in δ..1-δ, (0:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hmid hm
    simp [hz]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1-δ) le_rfl (hδ.le.trans hmid) hR) (hi (1-δ) 1 (hδ.le.trans hmid) hR le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ le_rfl hδ.le (hmid.trans hR))
      (hi δ (1-δ) hδ.le hmid hR),he,add_zero,Edge.band]
  exact congrArg₂ (· + ·) (intervalIntegral.integral_congr_Ioo_of_le hδ.le hl)
    (intervalIntegral.integral_congr_Ioo_of_le hR hr)

lemma test (A : ℝ) (h : layer δ) (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in (0:ℝ)..1, derivative A δ x*f x) = -A/(2*δ) * Edge.band δ f := by
  rw [show -A/(2*δ) * Edge.band δ f = Edge.band δ (fun x => -A/(2*δ)*f x) from
    (Layers.band_mul δ _ f).symm]
  refine layers h ((deriv_int A δ).mul_continuousOn hf isCompact_Icc) ?_ ?_ ?_
  · intro x hx; simp [derivative,hx.2.le]
  · intro x hx; simp [derivative,not_le.mpr hx.1,not_le.mpr hx.2]
  · intro x hx; simp [derivative,hx.1.le]

lemma square (A : ℝ) (h : layer δ) :
    Lifted.cost (derivative A δ) = A^2/(2*δ) := by
  have hd := h.1
  unfold Lifted.cost
  refine (layers (g := fun _ => (-A/(2*δ))^2) h (deriv_sq A δ) ?_ ?_ ?_).trans ?_
  · intro x hx; simp [derivative,hx.2.le]
  · intro x hx; simp [derivative,not_le.mpr hx.1,not_le.mpr hx.2]
  · intro x hx; simp [derivative,hx.1.le]
  · rw [Edge.band,intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    field_simp
    ring

end Edges

end Transport.Proofs
end
