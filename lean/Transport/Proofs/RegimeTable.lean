/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeightCertificates
public import Transport.Proofs.CosineBounds
public import Transport.Proofs.Lift
public import Transport.Proofs.KineticBound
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


private lemma from_flux (c : Params) (F : ℝ → ℝ) (x b : ℝ)
    (h : Upper F x) (he : x/(c.D*c.G) = b) : Upper (c.nu F) (1+b) := by
  apply upper_nu c _ h.1 h.2.1
  rw [← he]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h.2.2 (mul_pos c.diff_pos c.drop_pos).le)

/-- Analytical comparison table, skew PV. Both displayed factors bound
total transport. The excess is at most a constant times G²/(αD). -/
theorem table_skew (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) :
    ∀ f ∈ ([17/20,8283/10000] : List ℝ),
      Upper (c.nu (avg (flux c u))) (1+f*c.G^2*Weight.B c/(4*c.D)) ∧
      f*c.G^2*Weight.B c/(4*c.D) ≤ f/(16*(1+π^2))*(c.G^2/(c.α*c.D)) := by
  intro f hf
  obtain ⟨hx,hs,_⟩ := pv_from_cosines weight_one weight_eight c u hu he ha hL f hf
  have hD := c.diff_pos
  have hG := c.drop_pos
  have h : (f*c.G^3*Weight.B c/4)/(c.D*c.G) = f*c.G^2*Weight.B c/(4*c.D) := by field_simp
  refine ⟨from_flux c _ _ _ hx h,?_⟩
  rw [← h]
  refine (div_le_div_of_nonneg_right hs (mul_pos hD hG).le).trans_eq ?_
  field_simp

/-- Analytical comparison table, kinetic PV. The bound on the excess
is uniform in the period and has the stated dependence on the parameters. -/
theorem table_kinetic (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    let e := c.α*c.G/(8*c.D)*Weight.factor c (Weight.maximumAt c)
    Upper (c.nu (avg (flux c u))) (1+e) ∧
    Upper (fun T => c.nu (avg (flux c u)) T-1) e ∧
    e ≤ 9/(128*√3*π^3)*(c.α*c.G/c.D^2) := by
  intro e
  obtain ⟨hx,hs⟩ := kinetic_bound c u hu he ha
  have hD := c.diff_pos
  have hG := c.drop_pos
  have h : c.α*c.G^2/8*Weight.factor c (Weight.maximumAt c)/(c.D*c.G) = e := by
    unfold e
    field_simp
  refine ⟨from_flux c _ _ _ hx h,?_,?_⟩
  · rw [← h]
    exact Radial.nu_excess c _ _ hx
  · rw [← h]
    refine (div_le_div_of_nonneg_right (le_trans hs (min_le_left _ _))
      (mul_pos hD hG).le).trans_eq ?_
    field_simp

/-- Both cosine improvements of the viscosity-only kinetic estimate,
in total transport units at an arbitrary positive period. -/
theorem table_kinetic_factors (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    ∀ f ∈ ([17/20,8283/10000] : List ℝ),
      Upper (c.nu (avg (flux c u))) (1+f*(9/(128*√3*π^3))*(c.α*c.G/c.D^2)) := by
  intro f hf
  have hD := c.diff_pos
  have hG := c.drop_pos
  obtain ⟨h1,h8⟩ := kinetic_from_cosines weight_one weight_eight c u hu he ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · apply from_flux c _ _ _ h1
    field_simp
    ring
  · apply from_flux c _ _ _ h8
    field_simp

end Transport.Proofs
end
