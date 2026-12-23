/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralContinuous
public import Transport.Defs.Dome
public import Transport.Proofs.NeutralMatching
public import Transport.Proofs.NeutralShort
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

lemma lead_at_sqrt (ht : 0 < t) :
    lead (π^2+t) (√t) ^ 2 = (1+π^2+t)^3/t := by
  rw [lead, div_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (by positivity)]
  ring

lemma strict_minimum (ht : 0 < t) (hne : t ≠ stationary) :
    lead (π^2+stationary) (√stationary) ^ 2 <
      squareLimit (matching (π^2+stationary)) t ∧
    squareLimit (matching (π^2+stationary)) t ≤ lead (π^2+t) (√t) ^ 2 := by
  obtain ⟨h₁,h₂⟩ := continuous_min ht
  exact ⟨pow_lt_pow_left₀ (lt_of_le_of_ne h₁ (mt h₂.mp hne))
      (lead_pos (by linarith [star_pos]) (Real.sqrt_pos.mpr stationary_pos)).le (by decide),
    pow_le_pow_left₀ (mul_nonneg (lead_pos (by positivity) (by positivity)).le (sqrt_nonneg _))
      (compare_lead _ (by positivity) (by positivity)) 2⟩

lemma F_eq (ht : 0 < t) :
    Dome.F t = (1+(π^2+t))*(4*(1-preferred)*(π^2+t)*(1+preferred*(π^2+t)))/t := by
  change squareLimit preferred t = _
  rw [squareLimit, coupled_factor (Ioo_subset_Icc_self preferred_in) (by positivity),
    Real.sq_sqrt ht.le]

private lemma expansion {x : ℝ} (hx : 0 < x) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ t > 0, (1+(x+t))*(4*(1-r)*(x+t)*(1+r*(x+t)))/t = a/t+b+c*t+d*t^2 := by
  let u := 4*(1-r)
  have hu : 0 < u := mul_pos (by norm_num) (sub_pos.mpr hr.2)
  have hp := hr.1
  refine ⟨u*(x+(1+r)*x^2+r*x^3), u*(1+2*(1+r)*x+3*r*x^2),
    u*(1+r+3*r*x), u*r, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro t ht
  unfold u
  field_simp
  ring

end Comparison
open Comparison Stability Neutral

theorem dome_modal_limit (c : Params) (he : c.μ = c.D) (r k : ℝ)
    (hr : r ∈ Ioo (0:ℝ) 1) (hk : 0 < k) :
    let s := π^2+k^2
    Tendsto (fun R => (modeNL (Neutral.atRatio c R) r s k/√(R*c.D*c.D))^2)
      atTop (𝓝 (Neutral.squareLimit r (k^2))) ∧
    Neutral.squareLimit r (k^2) =
      (1+s)^3/k^2*(1-((1+(2*r-1)*s)/(1+s))^2) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have ht := (nl_limit he hs r k).pow 2
  rw [Neutral.squareLimit, Real.sqrt_sq hk.le]
  refine ⟨ht, ?_⟩
  change coupled r s k ^ 2 = _
  rw [coupled, lead, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (ratio_pos (Ioo_subset_Icc_self hr) hs)]
  ring

theorem dome_stationary :
    let T := Neutral.stationary
    let s := π^2+T
    let r := Neutral.matching s
    let L := fun t : ℝ => (1+π^2+t)^3/t
    s = (3*π^2+1)/2 ∧ 1+s = 3/2*(1+π^2) ∧
    r = (3*π^2-1)/(2*(3*π^2+1)) ∧
    (∀ t > 0, 1+(2*r-1)*(π^2+t) = -(t-T)/s) ∧
    (∀ t > 0, t ≠ T → L T < L t ∧ Neutral.squareLimit r T < Neutral.squareLimit r t) := by
  intro T s r L
  have hs : 1 < s := star_pos
  have hs' : 0 < s := by linarith
  have he : s = (3*π^2+1)/2 := by unfold s T stationary; ring
  refine ⟨he, by rw [he]; ring, ?_, ?_, ?_⟩
  · unfold r matching
    rw [he]
    field_simp
    ring
  · intro t _
    have hd : π^2+t = s+(t-T) := by unfold s; ring
    rw [hd]
    unfold r matching
    field_simp
    ring
  · intro t ht hn
    obtain ⟨h₁,h₂⟩ := strict_minimum ht hn
    constructor
    · simpa only [L, T, lead_at_sqrt ht, lead_at_sqrt stationary_pos] using h₁.trans_le h₂
    · change squareLimit (matching s) T < _
      rw [squareLimit, match_eq hs']
      exact h₁

theorem dome_discrete_formula :
    let r := Neutral.matching (π^2+4)
    let d := r/(1-r)
    r = (π^2+3)/(2*(π^2+4)) ∧ d = (π^2+3)/(π^2+5) ∧
    1+(2*r-1)*(π^2+4) = 0 ∧
    (∀ t > 0, let s := π^2+t
      Dome.F t = 4*s*(1+d*(1+s))*(1+s)/((1+d)^2*t)) ∧
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ t > 0, Dome.F t = a/t+b+c*t+d*t^2 := by
  intro r d
  have h0 : 0 < r := preferred_in.1
  have h1 : 0 < 1-r := sub_pos.mpr preferred_in.2
  have hr : r = (π^2+3)/(2*(π^2+4)) := by unfold r matching; ring
  refine ⟨hr, ?_, (match_condition r target_pos).mpr rfl, ?_, ?_⟩
  · unfold d
    rw [div_eq_div_iff h1.ne' (by positivity), hr]
    field_simp
    ring
  · intro t ht
    rw [F_eq ht]
    change (1+(π^2+t))*(4*(1-r)*(π^2+t)*(1+r*(π^2+t)))/t = _
    unfold d
    field_simp
    ring
  · obtain ⟨a,b,c,d',ha,hb,hc,hd,he⟩ := expansion (sq_pos_of_pos pi_pos) preferred_in
    exact ⟨a,b,c,d',ha,hb,hc,hd, fun t ht => (F_eq ht).trans (he t ht)⟩

end Transport.Proofs
end
