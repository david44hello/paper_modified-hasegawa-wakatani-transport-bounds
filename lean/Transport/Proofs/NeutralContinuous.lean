/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralShape
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Proofs
namespace Stability
open Neutral

variable {c : Params} {r s t k R h : ℝ} {j m : ℕ}

lemma stationary_pos : 0 < stationary := by unfold stationary; positivity
lemma star_pos : 1 < π^2+stationary := by nlinarith [pi_gt_three,stationary_pos]

private lemma polynomial_factor (T u : ℝ) (_hT : 0 < T) (hu : 0 < T+u) (hs : 0 < 3*T-1) :
    (3*T+u)*((3*T+u)^2-(-u/(3*T-1))^2)/(T+u) - (3*T)^3/T =
      u^2/(T+u)*((3-((3*T-1)⁻¹)^2)*(3*T)+(1-((3*T-1)⁻¹)^2)*u) := by
  field_simp
  ring

lemma exact_factor (ht : 0 < t) :
    let T := stationary
    let s := π^2+T
    let r := matching s
    squareLimit r t - squareLimit r T =
      (t-T)^2/t*((3-(s⁻¹)^2)*(1+s)+(1-(s⁻¹)^2)*(t-T)) := by
  let T := stationary
  let s := π^2+T
  have hT : 0 < T := stationary_pos
  have hs : 0 < s := zero_lt_one.trans star_pos
  have hr := Ioo_subset_Icc_self (matching_range star_pos)
  have he : s = 3*T-1 := by unfold s T stationary; ring
  have hu := polynomial_factor T (t-T) hT (by linarith) (by linarith)
  have heq : 1+(2*matching s-1)*(π^2+t) = -(t-T)/s := by
    unfold matching
    field_simp
    unfold s
    ring
  change coupled (matching s) (π^2+t) (√t)^2 - coupled (matching s) s (√T)^2 = _
  rw [coupled_square (r := matching s) hr (by positivity),Real.sq_sqrt ht.le,heq,
    match_eq hs,lead,div_pow ((1+s)*√(1+s)) (√T),mul_pow,Real.sq_sqrt hT.le,Real.sq_sqrt (by positivity : 0 ≤ 1+s)]
  rw [show 3*T = 1+s by linarith,show 1+s-1 = s by ring,show T+(t-T) = t by ring,
    show 1+s+(t-T) = 1+(π^2+t) by unfold s; ring] at hu
  rw [show (1+s)^3=(1+s)^2*(1+s) by ring] at hu
  exact hu

lemma continuous_min {t : ℝ} (ht : 0 < t) :
    let T := stationary
    let s := π^2+T
    let r := matching s
    lead s (√T) ≤ coupled r (π^2+t) (√t) ∧
    (lead s (√T) = coupled r (π^2+t) (√t) ↔ t = T) := by
  let T := stationary
  let s := π^2+T
  let r := matching s
  have hT : 0 < T := stationary_pos
  have hs : 1 < s := star_pos
  have hs0 := zero_lt_one.trans hs
  by_cases he : t = T
  · subst t
    change lead s (√T) ≤ coupled (matching s) s (√T) ∧
      (lead s (√T) = coupled (matching s) s (√T) ↔ T = T)
    simp [match_eq hs0]
  have hi : (s⁻¹)^2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hs) (by decide)
  have h1 : 0 < 1+s+(t-T) := by unfold s; linarith [sq_nonneg π]
  have hb : 0 < (3-(s⁻¹)^2)*(1+s)+(1-(s⁻¹)^2)*(t-T) := by
    linarith only [hs,mul_pos (sub_pos.mpr hi) h1]
  have hx : 0 < squareLimit r t - squareLimit r T := by
    have heq := exact_factor ht
    change squareLimit r t - squareLimit r T = _ at heq
    rw [heq]
    exact mul_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) ht) hb
  have hl : lead s (√T) < coupled r (π^2+t) (√t) := by
    rw [← match_eq hs0]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (lead_pos (by positivity) (by positivity)).le
      (sqrt_nonneg _)) (sub_pos.mp hx)
  exact ⟨hl.le,iff_of_false hl.ne he⟩

end Stability
open Stability

theorem continuous_factor (t : ℝ) (ht : 0 < t) :
    let T := Neutral.stationary
    let s := π^2+T
    let r := Neutral.matching s
    Neutral.squareLimit r t - Neutral.squareLimit r T =
      (t-T)^2/t*((3-(s⁻¹)^2)*(1+s)+(1-(s⁻¹)^2)*(t-T)) := by
  exact exact_factor ht

theorem continuous_optimum :
    let T := Neutral.stationary
    let s := π^2+T
    let r := Neutral.matching s
    r ∈ Ioo (0:ℝ) 1 ∧
    (∀ j : ℕ, 1 ≤ j → ∀ k : ℝ, 0 < k →
      Neutral.lead s (√T) ≤ Neutral.coupled r (spectrum j k) k ∧
      (Neutral.lead s (√T) = Neutral.coupled r (spectrum j k) k ↔ j = 1 ∧ k^2 = T)) ∧
    (∀ w ∈ Icc (0:ℝ) 1, Neutral.coupled w s (√T) ≤ Neutral.lead s (√T) ∧
      (Neutral.coupled w s (√T) = Neutral.lead s (√T) ↔ w = r)) := by
  intro T s r
  have hT : 0 < T := stationary_pos
  have hs : 0 < s := zero_lt_one.trans star_pos
  have hr : r ∈ Ioo (0:ℝ) 1 := matching_range star_pos
  refine ⟨hr,fun j hj k hk => ?_,fun w hw => ⟨compare_lead w hs (by positivity),
    match_iff hw hs (by positivity)⟩⟩
  have hv := continuous_min (sq_pos_of_pos hk)
  dsimp only at hv
  rw [Real.sqrt_sq hk.le] at hv
  rcases hj.eq_or_lt with he|hl
  · subst j
    simpa only [spectrum,Nat.cast_one,one_mul,true_and] using! hv
  · have ht := coupled_strict hr (Near.spectral_pos le_rfl k) (radial_strict hl k) hk
    have h1 : Neutral.lead s (√T) ≤ Neutral.coupled r (spectrum 1 k) k := by
      simpa only [spectrum,Nat.cast_one,one_mul] using! hv.1
    exact ⟨(h1.trans_lt ht).le,iff_of_false (h1.trans_lt ht).ne (fun he => hl.ne he.1.symm)⟩

end Transport.Proofs
