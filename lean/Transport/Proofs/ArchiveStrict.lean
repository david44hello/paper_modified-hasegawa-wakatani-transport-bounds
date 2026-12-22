/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrictPlan
public import Transport.Proofs.ApplyB1
public import Transport.Proofs.ApplyB2
public import Transport.Proofs.ApplyB3
public import Transport.Proofs.ApplyB4
public import Transport.Proofs.ApplyB5
public import Transport.Proofs.Earlier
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


open Finset

open RationalTest

/-- Strict augmented tests at the full radial cutoffs. The stronger
finite claim includes vectors supported entirely in the coupling band. -/
theorem archive_strict (f : Fixture) (J d : ℕ)
    (hf : (f ∈ [B1,B2,B3,B4,Archive.earlier] ∧ J = 32 ∧ d = 8) ∨
      (f = B5 ∧ J = 64 ∧ d = 16)) (c : Params) (hc : f.At c f.G)
    (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 64) (n q : ℕ → ℂ)
    (hz : ∃ i < J+d, n i ≠ 0 ∨ q i ≠ 0) :
    let s := spectrum (J+1) k
    let P := f.profile 1
    0 < P.augmented c k J d (P.tailMargin c s (k/s)) n q := by
  intro s P
  change 0 < (f.profile 1).augmented c k J d (Tail.margin (f.profile 1) c k J) n q
  rcases hf with ⟨hf,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · refine strict_plan planB1 c hc (fixture_valid B1 (by simp) 1).1 ?_ ?_ (by decide)
        checkedB1 Grid.readyB1 Grid.successB1 extraB1 k hk hu n q hz
      all_goals norm_num [planB1,B1,Profile.Band,Parity.evenHarmonics,
        Fixture.profile,scaleHarmonics]
    · refine strict_plan planB2 c hc (fixture_valid B2 (by simp) 1).1 ?_ ?_ (by decide)
        checkedB2 Grid.readyB2 Grid.successB2 extraB2 k hk hu n q hz
      all_goals norm_num [planB2,B2,Profile.Band,Parity.evenHarmonics,
        Fixture.profile,scaleHarmonics]
    · refine strict_plan planB3 c hc (fixture_valid B3 (by simp) 1).1 ?_ ?_ (by decide)
        checkedB3 Grid.readyB3 Grid.successB3 extraB3 k hk hu n q hz
      all_goals norm_num [planB3,B3,Profile.Band,Parity.evenHarmonics,
        Fixture.profile,scaleHarmonics]
    · refine strict_plan planB4 c hc (fixture_valid B4 (by simp) 1).1 ?_ ?_ (by decide)
        checkedB4 Grid.readyB4 Grid.successB4 extraB4 k hk hu n q hz
      all_goals norm_num [planB4,B4,Profile.Band,Parity.evenHarmonics,
        Fixture.profile,scaleHarmonics]
    · refine strict_plan planEarlier c hc earlier_valid.1 ?_ ?_ (by decide)
        checkedEarlier Grid.readyEarlier Grid.successEarlier extraEarlier k hk hu n q hz
      all_goals norm_num [planEarlier,Archive.earlier,Profile.Band,Parity.evenHarmonics,
        Fixture.profile,scaleHarmonics]
  · refine strict_plan planB5 c hc (fixture_valid B5 (by simp) 1).1 ?_ ?_ (by decide)
      checkedB5 Grid.readyB5 Grid.successB5 extraB5 k hk hu n q hz
    all_goals norm_num [planB5,B5,Profile.Band,Parity.evenHarmonics,
      Fixture.profile,scaleHarmonics]

end Transport.Proofs
end
