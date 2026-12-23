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

lemma nl_scaled_square (he : c.μ = c.D) (ha : 0 < c.α)
    (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hk : 0 < k) :
    (modeNL c r s k/√(c.α*c.D))^2 =
      4*(1-r)*s*(1+r*s)*(1+s+s^2/c.R)/k^2 := by
  have hD := c.diff_pos
  have h := determinant_threshold c he ha r s k hr hs hk
  rw [determinant_factor] at h
  rw [div_pow,Real.sq_sqrt (by positivity),Params.R,he]
  field_simp
  linarith only [h]

lemma first_short (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 10*π/11) (hR : c.R = 50) (hr : r ∈ Ioo (0:ℝ) 1) :
    let s : ℝ := 14709604402/1000000000
    (Neutral.energy c r/√(c.α*c.D))^2 ≤
      (4*(1-r)*s*(1+r*s)*(1+s+s^2/50))/((11:ℝ)/5)^2 := by
  have hw : wave c 1 = 11/5 := by rw [wave,hL]; push_cast; field_simp; norm_num
  have hs := Near.spectral_pos le_rfl (wave c 1)
  have hd := Near.critical_pos he ha hr
  have hm := Near.critical_le c r le_rfl le_rfl
  have hD := c.diff_pos
  refine (pow_le_pow_left₀ (div_nonneg hd.le (sqrt_nonneg _))
    (div_le_div_of_nonneg_right hm (sqrt_nonneg (c.α*c.D))) 2).trans ?_
  rw [Onset.modeDrive,nl_scaled_square he ha hr hs (Near.wave_pos c le_rfl),hw,hR]
  have hπ : π^2 ≤ 9869604402/1000000000 := by nlinarith only [pi_lt_d20,pi_pos]
  have hu : spectrum 1 (11/5) ≤ 14709604402/1000000000 := by
    simp only [spectrum,Nat.cast_one,one_mul]
    linarith only [hπ]
  rw [hw] at hs
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  gcongr

end Stability
open Stability

theorem noninteger_period (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 10*π/11) (hR : c.R = 50) :
    wave c 1 = 11/5 ∧
    Neutral.energy c (6/13) / √(c.α*c.D) ≤ 31962761/1000000 ∧
    (∀ r ∈ Ioo (0:ℝ) 1, Neutral.energy c r / √(c.α*c.D) < 31963881/1000000) ∧
    (31963881:ℝ)/1000000 < 32 := by
  refine ⟨by rw [wave,hL]; push_cast; field_simp; norm_num,?_,fun r hr => ?_,by norm_num⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    exact (first_short he ha hL hR (by constructor <;> norm_num : (6/13:ℝ) ∈ Ioo 0 1)).trans
      (by norm_num)
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 31963881/1000000)
    refine (first_short he ha hL hR hr).trans_lt ?_
    let s : ℝ := 14709604402/1000000000
    have h : 4*(1-r)*s*(1+r*s) ≤ (1+s)^2 := by
      rw [← shape_identity]; exact sub_le_self _ (sq_nonneg _)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (by unfold s; positivity : 0 ≤ 1+s+s^2/50)) (sq_nonneg ((11:ℝ)/5))).trans_lt
      (by unfold s; norm_num)

end Transport.Proofs
