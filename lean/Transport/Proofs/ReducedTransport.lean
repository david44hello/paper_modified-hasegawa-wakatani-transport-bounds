/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ReducedFinite
public import Transport.Proofs.MasterExtension
public import Transport.Defs.Reduced
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


open Reduced Finset

namespace Elimination

lemma reduced_nonneg (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 36) (q : ℕ → ℂ) :
    0 ≤ augmented k q := by
  by_cases h : ∃ i < 96, q i ≠ 0
  · exact (reduced_finite k hk hu q h).le
  push Not at h
  have hz : Reduced.mass 96 q = 0 :=
    sum_eq_zero (fun i hi => by simp [h i (mem_range.mp hi)])
  rw [high_only (q := q) (fun i hi => h i (by omega)),hz,mul_zero]

lemma h_positive (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : 96 ≤ N) (q : ℕ → ℂ) :
    0 ≤ H k N q := by
  by_cases hu : k ≤ 36
  · have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hu' : (k:ℝ) ≤ 36 := by exact_mod_cast hu
    have h := reduced_nonneg k hk hu q
    rw [← reduced_band k N hN q] at h
    obtain ⟨hp,he⟩ := reduced_radial k hk' hu' N q
    have hm : Reduced.mass 96 (high 64 q) ≤ Reduced.mass N (high 64 q) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun _ _ _ => sq_nonneg _)
    linarith only [h,he,mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ radial k)]
  · obtain ⟨hp,he⟩ := reduced_outer k (by exact_mod_cast (show 37 ≤ k by omega)) N q
    exact (mul_nonneg hp.le (mass_nn N q)).trans he

end Elimination
open Elimination

/-- All modes by the reduced test with poloidal cutoff 36. -/
theorem reduced_blocks (c : Params) (hc : B5.At c 2) :
    (Archive.reduced.profile 1).BlocksPositive c := by
  intro k hk N n q
  rw [wave_integer c hc.2.2.2.1 k]
  let M := max 96 N
  rw [← Tail.block_pad _ c k (le_max_right 96 N) n q]
  exact (h_positive k hk M (le_max_left 96 N) _).trans
    (reduced_minimum c hc k M _ _).2.2

/-- The common rational objective via the reduced B5 certificate. -/
theorem reduced_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B5.At c 2) :
    Upper (c.nu (avg (flux c u))) (16507070211357/2000000000000) := by
  have hG : (B5.G:ℝ) = 2 := by norm_num [B5]
  have hc' : B5.At c (1*(B5.G:ℝ)) := by rwa [one_mul,hG]
  have hf : B5 ∈ [B1,B2,B3,B4,B5] := by simp
  obtain ⟨hd,ho⟩ := scaled_objective B5 (stored_arithmetic _ hf) c 1 zero_lt_one hc'
  have hpos : 0 < (B5.profile 1).den c := hd.symm ▸ c.drop_pos
  have he := master_blocks c u hu (hc.1.trans hc.2.1.symm) (B5.profile 1)
    (fixture_valid B5 hf 1).1 hpos (reduced_blocks c hc)
  rw [ho,show (B5.exactValue:ℝ) = 16507070211357/2000000000000 by norm_num [B5]] at he
  exact he

end Transport.Proofs
end
