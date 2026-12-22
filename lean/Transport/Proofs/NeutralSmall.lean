/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralRatio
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

variable {F : ℝ → ℝ → ℝ}

lemma unique_criterion (hf : allModes c (fun s k => 0 ≤ F s k)) (hj : 1 ≤ j) (hm : 1 ≤ m)
    (h : ∀ i l : ℕ, 1 ≤ i → 1 ≤ l → (i ≠ j ∨ l ≠ m) →
      F (spectrum j (wave c m)) (wave c m) < F (spectrum i (wave c l)) (wave c l)) :
    UniqueMin c F j m := by
  have hmin : Minimum c F j m := by
    refine minimum_of_bound hf hj hm ?_
    intro i l hi hl
    by_cases he : i = j ∧ l = m
    · rw [he.1,he.2]
    exact (h i l hi hl (by tauto)).le
  refine ⟨hmin,fun i l hi => ?_⟩
  by_contra hn
  exact (h i l hi.1 hi.2.1 (by tauto)).ne (hmin.2.2.trans hi.2.2.symm)

lemma scaled_small (he : c.μ = c.D) (ha : 0 < c.α) (hs : 0 < s) (k : ℝ) :
    c.α/c.D^2*modeLinear c s k =
      (c.R*(1+s)+2*s^2)*√(c.R*(1+s)+s^2)/k := by
  have hD := c.diff_pos
  have hR := div_pos ha c.visc_pos
  change 0 < c.R at hR
  have h1 : √(c.α*c.D)*√(1+s+s^2/c.R) = c.D*√(c.R*(1+s)+s^2) := by
    conv_rhs => lhs; rw [← Real.sqrt_sq hD.le]
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    rw [Params.R,he]
    field_simp
  rw [modeLinear]
  calc
    _ = (c.α/c.D^2*(1+s+2*s^2/c.R))*(√(c.α*c.D)*√(1+s+s^2/c.R))/k := by ring
    _ = _ := by rw [h1,Params.R,he]; field_simp

lemma small_lattice (hm : 2 ≤ m) :
    (π^2+1)^3*(m:ℝ) < (π^2+(m:ℝ)^2)^3 := by
  have hπ : π^2 ≤ 10 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : 1 ≤ (m:ℝ)^2 := by nlinarith
  have hcomp : (π^2+1) * ((10+(m:ℝ)^2)/11) ≤ π^2+(m:ℝ)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hπ) (sub_nonneg.mpr hmp)]
  have hx : (m:ℝ) < ((10+(m:ℝ)^2)/11)^3 := by
    let t := (m:ℝ)-2
    have ht : 0 ≤ t := sub_nonneg.mpr hm'
    rw [show (m:ℝ) = t+2 by unfold t; ring,← sub_pos]
    ring_nf
    positivity
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hcomp 3)
  rw [mul_pow]
  exact mul_lt_mul_of_pos_left hx (by positivity)

lemma small_minimum (hL : c.Ly = 2*π) : UniqueMin c small 1 1 := by
  apply unique_criterion (by intros j m _ hm; have := Near.wave_pos c hm; unfold small spectrum; positivity)
    le_rfl le_rfl
  intro i l hi hl h
  rw [lattice_integer hL,lattice_integer hL]
  simp only [small,spectrum,Nat.cast_one,one_mul,one_pow,div_one]
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l from hl)
  rw [lt_div_iff₀ hl']
  by_cases he : l = 1
  · subst l
    have hi' : 1 < i := by omega
    simp only [Nat.cast_one,one_pow,mul_one]
    have hh : π^2 < ((i:ℝ)*π)^2 := by
      exact pow_lt_pow_left₀ (lt_mul_of_one_lt_left pi_pos (by exact_mod_cast hi')) pi_pos.le (by decide)
    gcongr
  · have h1 : π^2+(l:ℝ)^2 ≤ ((i:ℝ)*π)^2+(l:ℝ)^2 := by
      have hh : π ≤ (i:ℝ)*π := le_mul_of_one_le_left pi_pos.le (by exact_mod_cast hi)
      gcongr
    linarith only [small_lattice (by omega : 2 ≤ l),pow_le_pow_left₀ (by positivity) h1 3]

end Stability
open Stability

theorem small_linear_mode (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    Neutral.small s k ≤ c.α/c.D^2*modeLinear c s k := by
  rw [scaled_small he ha hs k,Neutral.small]
  have hR : 0 < c.R := div_pos ha c.visc_pos
  have h1 : s ≤ √(c.R*(1+s)+s^2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (by positivity))
  rw [show 2*s^3 = 2*s^2*s by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left (by positivity))
    h1 hs.le (by positivity)) hk.le

end Transport.Proofs
