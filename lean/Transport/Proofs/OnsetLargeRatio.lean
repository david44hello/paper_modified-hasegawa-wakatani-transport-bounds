/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetInterval
public import Transport.Proofs.OnsetWidth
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
namespace OnsetEstimates
open Onset Near

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

lemma product_bounds (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hα : c.D ≤ c.α) :
    (1-r)^2*c.α^2 ≤ a c r s*b c r s ∧
    a c r s*b c r s ≤ ((s+1)*((1+r*s)*s^2+1))*c.α^2 := by
  have hd := c.diff_pos
  have ha := hd.trans_le hα
  have h₁ := hr.1
  have h₂ := sub_pos.mpr hr.2
  have hA := a_pos c hr hs
  have hB := b_pos c hr hs
  have h₃ : (1-r)*c.α ≤ c.α := mul_le_of_le_one_left ha.le (by linarith)
  constructor
  · rw [← mul_pow, sq]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ c.D*s))
      (le_add_of_nonneg_left (by positivity : 0 ≤ (1-r+r*s)*c.D*s^2))
      (by positivity) hA.le
  calc
    _ ≤ (c.α*s+c.α)*((1+r*s)*c.α*s^2+c.α) := by
      apply mul_le_mul _ _ hB.le (by positivity)
      · unfold a; gcongr
      · unfold b
        apply add_le_add _ h₃
        gcongr
        linarith
    _ = _ := by ring

lemma determinant_bound (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hα : c.D ≤ c.α) :
    dissDet c.D c.α r s ≤ (s*(1+r*s)*(s^2+1+s))*c.D*c.α := by
  have hd := c.diff_pos
  have ha := hd.trans_le hα
  have h₁ := hr.1
  have h₂ := sub_pos.mpr hr.2
  rw [determinant_factor]
  calc
    _ ≤ 1*c.D*s*(1+r*s)*(c.α*s^2+c.α*(1+s)) := by gcongr; linarith
    _ = _ := by ring

lemma kappa_sharp (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) :
    kappa c r δ ≤ δ*Onset.sigma c r/4 := by
  obtain ⟨hx,hy⟩ := fraction_range c hr hd
  have hu : 1-Onset.sigma c r*δ/4 ≤ √(1-Onset.sigma c r*δ/4) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  unfold kappa
  linarith

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_large_ratio (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Params, c.μ = c.D → 1 ≤ c.R →
      let s := π^2
      let A := Onset.a c r s * Onset.b c r s
      0 < dissDet c.D c.α r s ∧ dissDet c.D c.α r s ≤ C*c.D^2*c.R ∧
      (1-r)^2*c.D^2*c.R^2 ≤ A ∧ A ≤ C*c.D^2*c.R^2 ∧
      Onset.sigma c r ≤ Onset.chi c r s ∧ Onset.chi c r s ≤ C/c.R ∧
      ∀ δ ∈ Ioc (0:ℝ) 1, Onset.kappa c r δ ≤ δ*Onset.sigma c r/4 := by
  let s := π^2
  let C := max (upperRatio r s)
    (max (s*(1+r*s)*(s^2+1+s)) ((s+1)*((1+r*s)*s^2+1)))
  have hs : 0 < s := sq_pos_of_pos pi_pos
  have h₁ := hr.1
  have h₂ := sub_pos.mpr hr.2
  have hC : 0 < C := by unfold C upperRatio; positivity
  refine ⟨C,hC, fun c he hR => ?_⟩
  have hd := c.diff_pos
  have hα : c.D ≤ c.α := by
    rw [Params.R,he,le_div_iff₀ hd,one_mul] at hR
    exact hR
  have ha := hd.trans_le hα
  have h₀ : 0 < c.R := zero_lt_one.trans_le hR
  have hD : c.D*c.R = c.α := by rw [Params.R,he]; field_simp
  have hdet : s*(1+r*s)*(s^2+1+s) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hab : (s+1)*((1+r*s)*s^2+1) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hl,hu⟩ := product_bounds hr hs hα
  refine ⟨det_positive c hr hs,?_,?_,?_,sigma_le c hr le_rfl,?_,fun _ hd => kappa_sharp c hr hd⟩
  · refine (determinant_bound hr hs hα).trans ?_
    calc
      _ ≤ C*c.D*c.α := by gcongr
      _ = _ := by rw [← hD]; ring
  · rw [mul_assoc,← mul_pow,hD]
    exact hl
  · refine hu.trans ?_
    rw [mul_assoc C,← mul_pow,hD]
    gcongr
  · refine (ratio_estimate c hr hα hs).trans ?_
    rw [show upperRatio r s*c.D/c.α = upperRatio r s/c.R by rw [Params.R,he]; field_simp]
    exact div_le_div_of_nonneg_right (le_max_left _ _) h₀.le

end Transport.Proofs
end
