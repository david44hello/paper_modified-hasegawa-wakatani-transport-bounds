/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetPair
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

private lemma mixed_denominator (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hk : 0 < k)
    (hs : 0 < s) (hx : 2*π^3*k ≤ s^2) {u v : ℝ} (hu : s ≤ u) (hv : s ≤ v) :
    k/√(a c r u*b c r v) ≤ 1/(2*π^3*c.D*√r) := by
  have h₀ := hr.1
  have hd := c.diff_pos
  have ha := a_pos c hr (hs.trans_le hu)
  have hb := b_pos c hr (hs.trans_le hv)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply Real.le_sqrt_of_sq_le
  calc
    _ = (2*π^3*k)^2*c.D^2*r := by
      simp only [mul_pow,Real.sq_sqrt h₀.le]
      ring
    _ ≤ (s^2)^2*c.D^2*r := by gcongr
    _ = c.D*s*(r*c.D*s^3) := by ring
    _ ≤ a c r u*b c r v := mul_le_mul
      ((weight_floor c hr hs).1.trans (a_mono c r hu))
      ((weight_floor c hr hs).2.trans (b_mono c hr hs hv)) (by positivity) ha.le

private lemma commutator_denominator (c : Params) (hr : r ∈ Ioo (0:ℝ) 1)
    (hk : 0 < k) (hj : 1 ≤ j) :
    let t := ((j:ℝ)*(j+2:ℝ))^((5:ℝ)/2)
    2*π^5*r*c.D*k*t ≤ √(b c r (spectrum j k)*b c r (spectrum (j+2) k)) := by
  intro t
  have hr0 := hr.1
  have hd := c.diff_pos
  have h₁ := (spectral_floors hk j).2.2
  have h₂ := (spectral_floors hk (j+2)).2.2
  have hl := (weight_floor c hr (spectral_pos hj k)).2
  have hu := (weight_floor c hr (spectral_pos (by omega : 1 ≤ j+2) k)).2
  have ht : t^2 = ((j:ℝ)*(j+2:ℝ))^5 := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity),show (5:ℝ)/2*↑(2:ℕ) = 5 by norm_num,
      Real.rpow_ofNat]
  apply Real.le_sqrt_of_sq_le
  calc
    _ = (r*c.D*(2*π^5*(j:ℝ)^5*k))*(r*c.D*(2*π^5*(↑(j+2):ℝ)^5*k)) := by
      rw [mul_pow,ht]
      push_cast
      ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans hl)
      ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans hu)
      (by positivity) (b_pos c hr (spectral_pos hj k)).le

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_pair_ratios (c : Params) (r k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hk : 0 < k) (j : ℕ) (hj : 1 ≤ j) :
    let s := spectrum j k
    let t := spectrum (j+2) k
    let a := Onset.a c r
    let b := Onset.b c r
    let x := 2*((j:ℝ)+1)/(π^3*c.D*((j:ℝ)*(j+2:ℝ))^((5:ℝ)/2))
    max (k/√(a s*b t)) (k/√(a t*b s)) ≤ 1/(2*π^3*c.D*√r) ∧
    4*π^2*r*((j:ℝ)+1)*k / √(b s*b t) ≤ x ∧ x ≤ 2/(π^3*c.D) := by
  intro s t a b x
  have hs : 0 < s := spectral_pos hj _
  have ht : 0 < t := spectral_pos (by omega : 1 ≤ j+2) _
  have hst : s ≤ t := spectrum_mono _ (by omega)
  have hi := spectral_product hj hk
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hD := c.diff_pos
  have hr0 := hr.1
  let u := ((j:ℝ)*(j+2:ℝ))^((5:ℝ)/2)
  have hu : (j:ℝ)+1 ≤ u := by
    have h : (j:ℝ)+1 ≤ (j:ℝ)*(j+2:ℝ) := by nlinarith
    exact h.trans (Real.self_le_rpow_of_one_le (by linarith) (by norm_num))
  have hup : 0 < u := by linarith
  have hb₁ : 0 < b s := b_pos c hr hs
  have hb₂ : 0 < b t := b_pos c hr ht
  refine ⟨max_le (mixed_denominator c hr hk hs hi le_rfl hst)
    (mixed_denominator c hr hk hs hi hst le_rfl), ?_, ?_⟩
  · change _ ≤ 2*((j:ℝ)+1)/(π^3*c.D*u)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hd : 2*π^5*r*c.D*k*u ≤ √(b s*b t) := commutator_denominator c hr hk hj
    exact (le_of_eq (by ring : 4*π^2*r*((j:ℝ)+1)*k*(π^3*c.D*u) =
      2*((j:ℝ)+1)*(2*π^5*r*c.D*k*u))).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  · change 2*((j:ℝ)+1)/(π^3*c.D*u) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*π^3*c.D)]

end Transport.Proofs
end
