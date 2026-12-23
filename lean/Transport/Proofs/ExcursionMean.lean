/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionLimits
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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


namespace Truncation
variable {c : Params} {u : Fields} {t : ℝ} {f g : Field} {F G : ℕ → Field}

lemma integral_limit {a b B : ℝ} (hab : a ≤ b) {P : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (P n) (Icc a b)) (hb : ∀ n, ∀ x ∈ Icc a b, ‖P n x‖ ≤ B)
    (hl : ∀ x ∈ Icc a b, Tendsto (fun n => P n x) atTop (𝓝 (p x))) :
    Tendsto (fun n => ∫ x in a..b, P n x) atTop (𝓝 (∫ x in a..b, p x)) := by
  simp only [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hc n).integrableOn_Icc.aestronglyMeasurable)
    continuousOn_const.integrableOn_Icc
    (fun n => (ae_restrict_mem measurableSet_Icc).mono (hb n))
    ((ae_restrict_mem measurableSet_Icc).mono hl)

lemma Approx.zonal_bound {B : ℝ} (hB : ∀ n, ∀ z ∈ cell c, ‖sectionAt (F n) t z‖ ≤ B)
    (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖zonal c (F n) t x‖ ≤ B := by
  rw [zonal,norm_div,Real.norm_of_nonneg c.period_pos.le,div_le_iff₀ c.period_pos]
  have h : ∀ y ∈ Set.uIoc (0:ℝ) c.Ly, ‖F n t x y‖ ≤ B := by
    rw [uIoc_of_le c.period_pos.le]
    exact fun y hy => hB n (x,y) ⟨hx,Ioc_subset_Icc_self hy⟩
  simpa only [sub_zero,abs_of_pos c.period_pos] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

lemma Approx.zonal_limit (h : Approx c t F f) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => zonal c (F n) t x) atTop (𝓝 (zonal c f t x)) := by
  obtain ⟨B,hB⟩ := h.bound
  exact (integral_limit c.period_pos.le (P := fun n => F n t x) (p := f t x) (B := B)
    (fun n => (regular_slice (h.reg n) h.time hx).continuousOn)
    (fun n y hy => hB n (x,y) ⟨hx,hy⟩) (fun y hy => h.point (x,y) ⟨hx,hy⟩)).div_const _

lemma Approx.project (h : Approx c t F f) :
    Approx c t (fun n => fluct c (F n)) (fluct c f) := by
  obtain ⟨B,hB⟩ := h.bound
  have hz : Approx c t (fun n s x _ => zonal c (F n) s x) (fun s x _ => zonal c f s x) :=
    ⟨h.time,fun n => zonal_regular (h.reg n) c,
      ⟨B,fun n z h => Approx.zonal_bound hB n z.1 h.1⟩,fun z hz => h.zonal_limit z.1 hz.1⟩
  exact h.sub hz

lemma Approx.averages (h : Approx c t F f) :
    Tendsto (fun n => mean c (F n) t) atTop (𝓝 (mean c f t)) := by
  obtain ⟨B,hB⟩ := h.bound
  exact integral_limit zero_le_one (P := fun n => zonal c (F n) t) (p := zonal c f t)
    (fun n => zonal_radial (h.reg n) c h.time) (Approx.zonal_bound hB) h.zonal_limit

lemma Approx.squares (h : Approx c t F f) :
    Tendsto (fun n => normSq c (F n) t) atTop (𝓝 (normSq c f t)) :=
  (h.mul h).averages

end Truncation

end Transport.Proofs
end
