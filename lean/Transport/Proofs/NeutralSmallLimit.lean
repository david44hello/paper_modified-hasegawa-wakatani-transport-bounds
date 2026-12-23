/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralSmall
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

lemma small_lower (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) :
    2*(1+π^2)^3 ≤ c.α/c.D^2 * linear c := by
  obtain ⟨m,_,hm,h⟩ := linear_minimum ha
  have hu := threshold_upper (F := small)
    (c := c) (fun j m hj hm => by
      have := Near.wave_pos c hm
      unfold small spectrum
      positivity) le_rfl hm
  have hz : small (spectrum 1 (wave c 1)) (wave c 1) = 2*(1+π^2)^3 := by
    simp [lattice_integer hL,small,spectrum,add_comm]
  rw [← (small_minimum hL).1.2.2,hz] at hu
  rw [linear,← h]
  exact hu.trans (small_linear_mode c he ha _ _ (Near.spectral_pos le_rfl _) (Near.wave_pos c hm))

def smallCap (s R : ℝ) := (R*(1+s)+2*s^2)*√(R*(1+s)+s^2)

lemma small_sandwich (he : c.μ = c.D) (hL : c.Ly = 2*π) (hR : 0 < R) :
    2*(1+π^2)^3 ≤ R/c.D * linear (atRatio c R) ∧
      R/c.D * linear (atRatio c R) ≤ smallCap (1+π^2) R := by
  let C := atRatio c R
  have hD := c.diff_pos
  have hα : 0 < C.α := by unfold C; rw [family_alpha he hR]; positivity
  have hν : C.μ = C.D := he
  have heq : R/c.D = C.α/C.D^2 := by
    change R/c.D = (atRatio c R).α/c.D^2
    rw [family_alpha he hR]
    field_simp
  rw [heq]
  refine ⟨small_lower hν hα hL,?_⟩
  have h1 : wave C 1 = 1 := by simpa using lattice_integer (c := C) hL 1
  have hw := threshold_upper (linear_nonneg hα) le_rfl le_rfl
  rw [h1,show spectrum 1 1 = 1+π^2 by simp [spectrum,add_comm]] at hw
  refine (mul_le_mul_of_nonneg_left hw (by have hd := C.diff_pos; positivity)).trans_eq ?_
  rw [scaled_small hν hα (by positivity) 1,show C.R = R from family_ratio c hR,div_one]
  rfl

end Stability
open Stability

theorem small_linear_limit (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    Neutral.UniqueMin c Neutral.small 1 1 ∧
    Tendsto (fun R => R/c.D * Neutral.linear (Neutral.atRatio c R))
      (𝓝[>] 0) (𝓝 (2*(1+π^2)^3)) := by
  refine ⟨small_minimum hL,?_⟩
  have hf : Continuous (smallCap (1+π^2)) := by unfold smallCap; fun_prop
  have h0 : smallCap (1+π^2) 0 = 2*(1+π^2)^3 := by
    simp only [smallCap,zero_mul,zero_add,Real.sqrt_sq (by positivity : 0 ≤ 1+π^2)]
    ring
  have hu : Tendsto (smallCap (1+π^2)) (𝓝[>] 0) (𝓝 (2*(1+π^2)^3)) :=
    h0 ▸ hf.continuousWithinAt (x := 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with R hR using (small_sandwich he hL hR).1
  · filter_upwards [self_mem_nhdsWithin] with R hR using (small_sandwich he hL hR).2

end Transport.Proofs
