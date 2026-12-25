/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Benchmarks
public import Transport.Proofs.MatrixB4
public import Transport.Proofs.CheckedB4
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real
namespace Transport.Proofs
open RationalTest

theorem finite_B4 (c : Params) (hc : B4.At c B4.G) :
    (B4.profile 1).FiniteTests c 32 64 8 := by
  refine from_plan planB4 ?_ ?_ ?_ (by decide) checkedB4 Grid.readyB4 Grid.successB4 c hc
  all_goals norm_num [planB4,B4,Profile.Band,Parity.evenHarmonics,Fixture.profile,scaleHarmonics]

theorem blocks_B4 (c : Params) (hc : B4.At c B4.G) :
    (B4.profile 1).BlocksPositive c :=
  blocks_at B4 (by simp) c hc (finite_B4 c hc)

theorem benchmark_4 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B4.At c (2)) : Upper (c.nu (avg (flux c u))) B4.ceiling := by
  refine numerical_bound B4 (by simp) blocks_B4 c u hu (2) hc ?_
  norm_num [B4]

end Transport.Proofs
end
