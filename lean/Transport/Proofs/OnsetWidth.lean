/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetConstants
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
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

def upperRatio (r s : ℝ) := s*(1+r*s)*(s^2+1+s)/(1-r)

lemma ratio_estimate (c : Params) (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : c.D ≤ c.α) (hs : 0 < s) :
    chi c r s ≤ upperRatio r s * c.D/c.α := by
  have hD := c.diff_pos
  have hα := hD.trans_le ha
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  have hA : (1-r)*c.α ≤ a c r s := le_add_of_nonneg_left (by positivity)
  have hB : (1-r)*c.α ≤ b c r s := le_add_of_nonneg_left (by positivity)
  have hna := (a_pos c hr hs).le
  have hbound : c.D*s^2+c.α*(1+s) ≤ c.α*(s^2+1+s) := by
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg s)]
  rw [chi,determinant_factor]
  calc
    _ ≤ (1-r)*c.D*s*(1+r*s)*(c.α*(s^2+1+s))/((1-r)*c.α*((1-r)*c.α)) := by gcongr
    _ = _ := by unfold upperRatio; field_simp

lemma kappa_le (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) :
    kappa c r δ ≤ Onset.sigma c r := by
  have hx := fraction_range c hr hd
  let x := Onset.sigma c r*δ/4
  have h0 : 0 ≤ 1-x := sub_nonneg.mpr hx.2.le
  have h1 : 1-x ≤ 1 := sub_le_self _ hx.1.le
  have hs : 1-x ≤ √(1-x) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hx' : x ≤ Onset.sigma c r := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left hd.2 (sigma_range c hr).1.le,(sigma_range c hr).1]
  change 1 - √(1-x) ≤ _
  linarith only [hs,hx']

end Near
open Near

theorem onset_width (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Params, c.μ = c.D → 1 ≤ c.R →
      ∀ δ K₀, Onset.Gap c r δ K₀ →
        Onset.sigma c r ≤ C/c.R ∧ Onset.kappa c r δ ≤ C/c.R ∧
        Onset.radius c r δ K₀ ≤ C*c.D/c.R := by
  let B := upperRatio r (π^2)
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hB : 0 < B := by unfold B upperRatio; positivity
  refine ⟨max B (B*π^3/64),by positivity,fun c he hR δ K₀ gap => ?_⟩
  have hD := c.diff_pos
  have ha : c.D ≤ c.α := by
    rw [Params.R,he,le_div_iff₀ hD,one_mul] at hR
    exact hR
  have hp := hD.trans_le ha
  have hR' : 0 < c.R := zero_lt_one.trans_le hR
  have hs : Onset.sigma c r ≤ B/c.R := by
    refine (sigma_le c hr le_rfl).trans ((ratio_estimate c hr ha (sq_pos_of_pos pi_pos)).trans_eq ?_)
    rw [Params.R,he,div_div_eq_mul_div]
  have hk := (kappa_le c hr gap.1).trans hs
  have hu := div_le_div_of_nonneg_right (le_max_left B (B*π^3/64)) hR'.le
  refine ⟨hs.trans hu,hk.trans hu,?_⟩
  have hη : Onset.radius c r δ K₀ ≤ Onset.etaMax c r δ / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine hη.trans ?_
  unfold Onset.etaMax
  calc
    _ ≤ (B/c.R)/4 * (π^3*c.D/4) / 4 := by
      have hκ := (kappa_range c hr gap.1).1
      gcongr
      exact min_le_right _ _
    _ = B*π^3/64*c.D/c.R := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Transport.Proofs
