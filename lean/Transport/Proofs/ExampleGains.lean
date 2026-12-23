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

namespace Numerical

lemma gain_checked (f : Fixture) (b r : ℝ) (hp : 0 < (f.exactValue:ℝ))
    (hl : r-1/200 ≤ (b-1/1000000)/(f.exactValue:ℝ))
    (hu : b/(f.exactValue:ℝ) < r+1/200)
    (hd : b/(f.ceiling:ℝ) ∈ Ioo (r-1/200) (r+1/200)) :
    Example.gain f b r := by
  refine ⟨fun x hx => ⟨?_,?_⟩,hd⟩
  · exact hl.trans_lt ((div_lt_div_iff_of_pos_right hp).mpr hx.1)
  · exact (div_le_div_of_nonneg_right hx.2 hp.le).trans_lt hu

end Numerical

theorem analytical_gains :
    Example.gain B1 (5832968/1000000) (405/100) ∧
    Example.gain B2 (5825187/1000000) (430/100) ∧
    Example.gain B3 (48120966/1000000) (286/100) ∧
    Example.gain B4 (19549753/1000000) (363/100) ∧
    Example.gain B5 (17015941/1000000) (206/100) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply gain_checked
    all_goals norm_num [B1,B2,B3,B4,B5,mem_Ioo]

theorem analytical_unweighted (c : Params) (hc : B5.At c 2) :
    Weight.B c = Weight.d c 1 3 ∧
    1+c.G^2/(16*(1+π^2)*c.α*c.D) ∈ Ioo (230995/1000:ℝ) (231005/1000) ∧
    1+c.G^2*Weight.B c/(4*c.D) ∈ Ioo (19431995/100000:ℝ) (19432005/100000) := by
  obtain ⟨_,hd,ha,_,hg⟩ := hc
  norm_num [B5] at hd ha
  have h (k : ℝ) : entry (1/10) hi k ≤ Weight.d c 1 k ∧ Weight.d c 1 k ≤ entry (1/10) lo k := by
    rw [first_eq hd,ha]
    exact ⟨entry_anti (by norm_num) (sq_nonneg _) pi_bounds.2 k,
      entry_anti (by norm_num) (by norm_num [lo]) pi_bounds.1 k⟩
  have h3 (k : ℝ) (hk : entry (1/10) lo k ≤ entry (1/10) hi 3) :
      Weight.d c 1 k ≤ Weight.d c 1 3 := (h k).2.trans (hk.trans (h 3).1)
  have hb : Weight.B c = Weight.d c 1 3 := by
    unfold Weight.B
    rw [max_eq_left (h3 4 (by norm_num [entry,hi,lo])),
      max_eq_right (max_le (h3 1 (by norm_num [entry,hi,lo])) (h3 2 (by norm_num [entry,hi,lo])))]
  refine ⟨hb,?_,?_⟩
  · rw [hg,ha,hd]
    constructor
    · refine lt_of_lt_of_le (b := 1+(2:ℝ)^2/(16*(1+hi)*(1/10)*(1/1000))) (by norm_num [hi]) ?_
      have := pi_bounds.2
      gcongr
    · refine lt_of_le_of_lt (b := 1+(2:ℝ)^2/(16*(1+lo)*(1/10)*(1/1000))) ?_ (by norm_num [lo])
      have := pi_bounds.1
      have hl : 0 < lo := by norm_num [lo]
      gcongr
  · rw [hg,hb,hd]
    constructor
    · refine lt_of_lt_of_le (b := 1+(2:ℝ)^2*entry (1/10) hi 3/(4*(1/1000)))
        (by norm_num [hi,entry]) ?_
      have := (h 3).1
      gcongr
    · refine lt_of_le_of_lt (b := 1+(2:ℝ)^2*entry (1/10) lo 3/(4*(1/1000)))
        ?_ (by norm_num [lo,entry])
      have := (h 3).2
      gcongr

end Transport.Proofs
end
