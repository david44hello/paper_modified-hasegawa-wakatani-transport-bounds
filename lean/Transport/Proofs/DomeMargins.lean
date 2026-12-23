/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeConvex
public import Transport.Proofs.Ray
public import Transport.Proofs.CoupledRate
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

lemma F_lower (ht : 0 < t) :
    minorant (493/50+t)/t ≤ Dome.F t := by
  have hπ : 493/50+t ≤ π^2+t := by nlinarith [pi_gt_d4]
  rw [F_eq ht]
  exact div_le_div_of_nonneg_right ((minorant_mono (by positivity) hπ).trans
    (minorant_bound (by positivity))) ht.le

lemma F_value : Dome.F 4 = (5+π^2)^3/4 := by
  rw [Dome.F, squareLimit, match_eq (by positivity), lead_at_sqrt (by norm_num)]
  ring

lemma F_radial (hj : 2 ≤ j) (hk : 0 < k) :
    Dome.F (k^2) < coupled (matching (π^2+4)) (spectrum j k) k ^ 2 := by
  rw [Dome.F, squareLimit, Real.sqrt_sq hk.le]
  have hs : 0 < π^2 + k^2 := by positivity
  have hle : π^2+k^2 < spectrum j k := by
    simpa only [spectrum,Nat.cast_one,one_mul] using radial_strict (by omega : 1 < j) k
  exact pow_lt_pow_left₀ (coupled_strict preferred_in hs hle hk)
    (mul_nonneg (lead_pos hs hk).le (sqrt_nonneg _)) (by decide)

lemma ray_eq (he : c.μ = c.D) (ha : 0 < c.α) (hk : 0 < k) (hs : 0 < s) :
    (modeNL c (6/13) s k / √(c.α*c.D))^2 =
      28*s*(13+6*s)*(1+s+s^2/c.R)/(169*k^2) := by
  rw [nl_scaled_square he ha (by constructor <;> norm_num) hs hk]
  ring

end Comparison
open Comparison Stability

theorem dome_discrete_margins :
    π^2 ∈ Ioo (986/100:ℝ) (988/100) ∧
    1400 < Dome.F 1 ∧ Dome.F 4 = (5+π^2)^3/4 ∧ Dome.F 4 < 830 ∧ 850 < Dome.F 9 ∧
    (∀ k : ℕ, 1 ≤ k → k ≠ 2 → Dome.F 4 < Dome.F ((k:ℝ)^2)) ∧
    ∀ j : ℕ, 2 ≤ j → ∀ k : ℝ, 0 < k → Dome.F (k^2) <
      Neutral.coupled (Neutral.matching (π^2+4)) (spectrum j k) k ^ 2 := by
  have hp : π^2 ∈ Ioo (986/100:ℝ) (988/100) :=
    ⟨by nlinarith [pi_gt_d4],by nlinarith [pi_lt_d4,pi_pos]⟩
  have h₁ : 1400 < Dome.F 1 := lt_of_lt_of_le (by norm_num [minorant])
    (F_lower (by norm_num : (0:ℝ) < 1))
  have h₉ : 850 < Dome.F 9 := lt_of_lt_of_le (by norm_num [minorant])
    (F_lower (by norm_num : (0:ℝ) < 9))
  have h₄ : Dome.F 4 < 830 := by
    rw [F_value]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 5+π^2)
      (add_le_add_right hp.2.le 5) 3
    linarith only [h]
  exact ⟨hp,h₁,F_value,h₄,h₉,minimum_four dome_convex.1 (by linarith) (by linarith),
    fun _ hj _ hk => F_radial hj hk⟩

theorem dome_ray_bound (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hR : c.R ≤ 50) (k : ℝ) (hk : 0 < k) :
    let Q := fun s => (modeNL c (6/13) s k / √(c.α*c.D))^2
    (6/13:ℝ)/(1-6/13) = 6/7 ∧ 197/20 < π^2 ∧
    StrictMonoOn Q (Ioi 0) ∧ ∀ j : ℕ, 1 ≤ j → Dome.H (k^2) ≤ Q (spectrum j k) := by
  intro Q
  have hπ : 197/20 < π^2 := by nlinarith [pi_gt_d4]
  have hp : 0 < c.R := div_pos ha c.visc_pos
  refine ⟨by norm_num, hπ, ?_, ?_⟩
  · intro s hs t ht hst
    have hs' : 0 < s := hs
    have ht' : 0 < t := ht
    unfold Q
    rw [ray_eq he ha hk hs', ray_eq he ha hk ht']
    gcongr
  · intro j hj
    have hs : 197/20+k^2 ≤ spectrum j k := by
      refine le_trans ?_ (radial_compare hj k)
      simpa only [spectrum,Nat.cast_one,one_mul] using add_le_add_left hπ.le (k^2)
    unfold Q
    have hsj := Near.spectral_pos hj k
    rw [ray_eq he ha hk hsj]
    dsimp only [Dome.H]
    gcongr

theorem dome_ray_decay (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) (hR : c.R ≤ 50)
    (hG : c.G = 32*√(c.α*c.D)) : Decay c u := by
  apply decay_nl c u hu he ha (6/13) (by constructor <;> norm_num)
  rw [hG]
  exact threshold_ray c he ha hL hR

end Transport.Proofs
end
