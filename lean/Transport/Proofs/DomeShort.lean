/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeDecimals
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

lemma maximum_square (he : c.μ = c.D) (ha : 0 < c.α)
    (hk : 0 < k) (hs : 1 < s) :
    (modeNL c (matching s) s k / √(c.α*c.D))^2 =
      (1+s)^2*(1+s+s^2/c.R)/k^2 := by
  have hp := zero_lt_one.trans hs
  rw [nl_scaled_square he ha (matching_range hs) hp hk, ← shape_identity,
    (match_condition (matching s) hp).mpr rfl, zero_pow (by decide : 2 ≠ (0:ℕ)), sub_zero]

lemma optimum (he : c.μ = c.D) (ha : 0 < c.α) (hk : 0 < k)
    (hs : 1 < s) (hr : r ∈ Ioo (0:ℝ) 1) :
    let f := fun r => modeNL c r s k / √(c.α*c.D)
    f r ≤ f (matching s) ∧ (f r = f (matching s) ↔ r = matching s) := by
  intro f
  have hp := zero_lt_one.trans hs
  have hR : 0 < c.R := div_pos ha c.visc_pos
  have hf (w : ℝ) : 0 ≤ f w := by unfold f modeNL; positivity
  rw [← pow_le_pow_iff_left₀ (hf r) (hf _) (by decide : 2 ≠ (0:ℕ)),
    ← pow_left_inj₀ (hf r) (hf _) (by decide : 2 ≠ (0:ℕ))]
  unfold f
  rw [maximum_square he ha hk hs, nl_scaled_square he ha hr hp hk, ← shape_identity]
  constructor
  · gcongr
    exact sub_le_self _ (sq_nonneg _)
  · rw [div_left_inj' (by positivity : k^2 ≠ 0), mul_left_inj' (by positivity :
      1+s+s^2/c.R ≠ 0), sub_eq_self, sq_eq_zero_iff, match_condition r hp]

private lemma fixed_interval (he : c.μ = c.D) (ha : 0 < c.α) (hR : c.R = 50)
    (hl : 14709604401/1000000000 ≤ s) (hu : s ≤ 14709604402/1000000000) :
    modeNL c (6/13) s (11/5) / √(c.α*c.D) ∈
      Ioc (31962760/1000000:ℝ) (31962761/1000000) := by
  have hs : 0 < s := by linarith
  let g := fun x : ℝ => 4*(1-6/13)*x*(1+6/13*x)*(1+x+x^2/50)/(11/5)^2
  have hg : (modeNL c (6/13) s (11/5) / √(c.α*c.D))^2 = g s := by
    rw [nl_scaled_square he ha (by constructor <;> norm_num) hs (by norm_num), hR]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by unfold modeNL; positivity)
    rw [hg]
    refine lt_of_lt_of_le (b := g (14709604401/1000000000)) (by norm_num [g]) ?_
    unfold g
    gcongr
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [hg]
    refine le_trans (b := g (14709604402/1000000000)) ?_ (by norm_num [g])
    unfold g
    gcongr

private lemma best_interval (he : c.μ = c.D) (ha : 0 < c.α) (hR : c.R = 50)
    (hl : 14709604401/1000000000 ≤ s) (hu : s ≤ 14709604402/1000000000) :
    modeNL c (matching s) s (11/5) / √(c.α*c.D) ∈
      Ioc (31963880/1000000:ℝ) (31963881/1000000) := by
  have hs : 1 < s := by linarith
  have hp := zero_lt_one.trans hs
  let g := fun x : ℝ => (1+x)^2*(1+x+x^2/50)/(11/5)^2
  have hg : (modeNL c (matching s) s (11/5) / √(c.α*c.D))^2 = g s := by
    rw [maximum_square he ha (by norm_num) hs,hR]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by unfold modeNL; positivity)
    rw [hg]
    refine lt_of_lt_of_le (b := g (14709604401/1000000000)) (by norm_num [g]) ?_
    unfold g
    gcongr
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [hg]
    refine le_trans (b := g (14709604402/1000000000)) ?_ (by norm_num [g])
    unfold g
    gcongr

end Comparison
open Comparison Stability Neutral

theorem dome_short_optimum (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 10*π/11) (hR : c.R = 50) :
    let k := wave c 1
    let s := spectrum 1 k
    let f := fun r => modeNL c r s k / √(c.α*c.D)
    let r := Neutral.matching s
    k = 11/5 ∧ r ∈ Ioo (0:ℝ) 1 ∧
    (∀ w ∈ Ioo (0:ℝ) 1, f w ≤ f r ∧ (f w = f r ↔ w = r)) ∧
    f (6/13) ∈ Ioc (31962760/1000000:ℝ) (31962761/1000000) ∧
    f r ∈ Ioc (31963880/1000000:ℝ) (31963881/1000000) := by
  intro k s f r
  have hk : k = 11/5 := by unfold k wave; rw [hL]; push_cast; field_simp; norm_num
  have hs : s = π^2+(11/5)^2 := by simp [s,spectrum,hk]
  have hl : 14709604401/1000000000 ≤ s := by rw [hs]; linarith only [pi_lower]
  have hu : s ≤ 14709604402/1000000000 := by rw [hs]; linarith only [pi_upper]
  have hp : 1 < s := by linarith
  refine ⟨hk, matching_range hp, fun w hw => optimum he ha (by linarith : 0 < k) hp hw, ?_, ?_⟩
  · unfold f
    rw [hk]
    exact fixed_interval he ha hR hl hu
  · unfold f
    rw [hk]
    exact best_interval he ha hR hl hu

end Transport.Proofs
end
