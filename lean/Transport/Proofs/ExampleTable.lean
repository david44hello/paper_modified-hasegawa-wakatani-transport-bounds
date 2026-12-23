/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExamplePrice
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
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory

open Numerical

set_option maxHeartbeats 2000000

theorem analytical_1 (c : Params) (hc : B1.At c (√(512/5))) :
    Example.upward (Example.weighted c) (5832968/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (5832968/1000000)) := by
  obtain ⟨hm,hd,ha,hL,hg⟩ := hc
  have he := hm.trans hd.symm
  norm_num [B1] at hd ha
  have hG : c.G^2 = 512/5 := by rw [hg,Real.sq_sqrt (by norm_num)]
  have ht : Example.upward (Example.weighted c) (5832968/1000000) := by
    apply above hd ha hG (by norm_num)
    all_goals norm_num [value,largest,entry,lo,hi,max_def]
  exact ⟨ht,physical he (by rw [ha]; norm_num) hL ht⟩

theorem analytical_2 (c : Params) (hc : B2.At c (16/5)) :
    Example.upward (Example.weighted c) (5825187/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (5825187/1000000)) := by
  obtain ⟨hm,hd,ha,hL,hg⟩ := hc
  have he := hm.trans hd.symm
  norm_num [B2] at hd ha
  have hG : c.G^2 = 256/25 := by rw [hg]; norm_num
  have ht : Example.upward (Example.weighted c) (5825187/1000000) := by
    apply above hd ha hG (by norm_num)
    all_goals norm_num [value,largest,entry,lo,hi,max_def]
  exact ⟨ht,physical he (by rw [ha]; norm_num) hL ht⟩

theorem analytical_3 (c : Params) (hc : B3.At c 10) :
    Example.upward (Example.weighted c) (48120966/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (48120966/1000000)) := by
  obtain ⟨hm,hd,ha,hL,hg⟩ := hc
  have he := hm.trans hd.symm
  norm_num [B3] at hd ha
  have hG : c.G^2 = 100 := by rw [hg]; norm_num
  have ht : Example.upward (Example.weighted c) (48120966/1000000) := by
    apply above hd ha hG (by norm_num)
    all_goals norm_num [value,largest,entry,lo,hi,max_def]
  exact ⟨ht,physical he (by rw [ha]; norm_num) hL ht⟩

theorem analytical_4 (c : Params) (hc : B4.At c 2) :
    Example.upward (Example.weighted c) (19549753/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (19549753/1000000)) := by
  obtain ⟨hm,hd,ha,hL,hg⟩ := hc
  have he := hm.trans hd.symm
  norm_num [B4] at hd ha
  have hG : c.G^2 = 4 := by rw [hg]; norm_num
  have ht : Example.upward (Example.weighted c) (19549753/1000000) := by
    apply above hd ha hG (by norm_num)
    all_goals norm_num [value,largest,entry,lo,hi,max_def]
  exact ⟨ht,physical he (by rw [ha]; norm_num) hL ht⟩

theorem analytical_ray_weight (c : Params) (hc : B1.At c (√1000)) :
    Example.upward (Example.weighted c) (48196949/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (48196949/1000000)) := by
  obtain ⟨hm,hd,ha,hL,hg⟩ := hc
  have he := hm.trans hd.symm
  norm_num [B1] at hd ha
  have hG : c.G^2 = 1000 := by rw [hg,Real.sq_sqrt (by norm_num)]
  have ht : Example.upward (Example.weighted c) (48196949/1000000) := by
    apply above hd ha hG (by norm_num)
    all_goals norm_num [value,largest,entry,lo,hi,max_def]
  exact ⟨ht,physical he (by rw [ha]; norm_num) hL ht⟩

end Transport.Proofs
end
