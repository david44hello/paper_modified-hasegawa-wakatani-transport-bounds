/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ReducedTail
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

open Elimination

namespace Elimination

lemma radial_data (k : ℝ) (hk : 0 < k) (hu : k ≤ 36) :
    40 < radial k ∧ 1/40 + b*(k/spectrum 49 k) ≤ 1/10 ∧
    41000 ≤ spectrum 65 k ∧ spectrum 65 k ≤ 43100 := by
  have hp : 98/10 ≤ π^2 ∧ π^2 ≤ 987/100 := by
    constructor <;> nlinarith [Real.pi_gt_d4,Real.pi_lt_d4,Real.pi_pos]
  have hq : 41000 ≤ spectrum 65 k ∧ spectrum 65 k ≤ 43100 := by
    norm_num [spectrum,mul_pow]
    constructor <;> nlinarith [hp.1,hp.2]
  have hz : 23000 ≤ spectrum 49 k := by
    norm_num [spectrum,mul_pow]
    nlinarith [hp.1]
  have ht : 0 < k/spectrum 49 k := div_pos hk (sp _ 48)
  have hb : 1/40 + b*(k/spectrum 49 k) ≤ 1/10 := by
    have he : k/spectrum 49 k ≤ 1/500 := (div_le_iff₀ (sp k 48)).mpr (by linarith)
    rw [coeff]
    linarith
  refine ⟨?_,hb,hq⟩
  have he : (1/40 + b*(k/spectrum 49 k))^2 ≤ (1/10:ℝ)^2 :=
    pow_le_pow_left₀ (by rw [coeff]; positivity) hb 2
  have hd : 0 < (spectrum 49 k/1000 + 1/10)/2 := by linarith
  have hl : (1/40 + b*(k/spectrum 49 k))^2 / ((spectrum 49 k/1000 + 1/10)/2) ≤ 1 :=
    (div_le_iff₀ hd).mpr (by linarith)
  rw [radial,Reduced.margin,Dq]
  linarith only [hl,hq.1]

end Elimination

/-- Uniform positive lower bound starting at poloidal frequency 37. -/
theorem reduced_outer (k : ℝ) (hk : 37 ≤ k) (N : ℕ) (q : ℕ → ℂ) :
    0 < Reduced.outer ∧ Reduced.outer * Reduced.mass N q ≤ Reduced.H k N q := by
  have hc : 0 < (spectrum 1 37/1000 + 1/10)/2 := by unfold spectrum; positivity
  have hp : 0 < outer := by
    rw [outer,Reduced.margin,sub_pos,div_lt_iff₀ hc,coeff,Dq]
    have hl : 1370 < spectrum 1 37 := by
      simp only [spectrum,Nat.cast_one,one_mul]
      nlinarith [Real.pi_gt_three]
    nlinarith only [hl,sq_nonneg (spectrum 1 37 - 1370)]
  have hk' : 0 < k := by linarith
  have hspec (i : ℕ) : spectrum 1 37 ≤ spectrum (i+1) k := by
    unfold spectrum
    gcongr
    omega
  have he (i : ℕ) : k / spectrum (i+1) k ≤ 1/37 := by
    rw [div_le_div_iff₀ (sp _ _) (by norm_num),one_mul]
    refine (mul_le_mul_of_nonneg_left hk hk'.le).trans ?_
    rw [← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h := (reduced_tail k (spectrum 1 37) (spectrum 1 37) (1/37) hk'
    (sp 37 0) (by norm_num) 0 N q (fun i _ _ => hspec i)
    (fun i _ _ => ⟨hspec i,he i⟩)).2
  rw [show high 0 q = q by funext i; simp [high]] at h
  exact ⟨hp,h⟩

/-- At the retained frequencies the radial tail starts at 65 for q and 49 for z. -/
theorem reduced_radial (k : ℝ) (hk : 0 < k) (hu : k ≤ 36) (N : ℕ) (q : ℕ → ℂ) :
    40 < Reduced.radial k ∧
    Reduced.radial k * Reduced.mass N (high 64 q) ≤ Reduced.H k N (high 64 q) := by
  have hs (i j : ℕ) (h : j ≤ i+1) : spectrum j k ≤ spectrum (i+1) k := by
    unfold spectrum
    gcongr
  have hr := radial_data k hk hu
  refine ⟨hr.1,?_⟩
  exact (reduced_tail k (spectrum 65 k) (spectrum 49 k) (k/spectrum 49 k)
    hk (sp k 48) (div_pos hk (sp k 48)).le 64 N q
    (fun i hi _ => hs i 65 (by omega))
    (fun i hi _ => ⟨hs i 49 (by omega),
      div_le_div_of_nonneg_left hk.le (sp k 48) (hs i 49 (by omega))⟩)).2

end Transport.Proofs
end
