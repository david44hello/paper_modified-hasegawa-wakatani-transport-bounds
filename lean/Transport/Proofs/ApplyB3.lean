/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Benchmarks
public import Transport.Proofs.MatrixB3
public import Transport.Proofs.CheckedB3
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real
namespace Transport.Proofs
open RationalTest

theorem finite_B3 (c : Params) (hc : B3.At c B3.G) :
    (B3.profile 1).FiniteTests c 32 64 8 := by
  refine from_plan planB3 ?_ ?_ ?_ (by decide) checkedB3 Grid.readyB3 Grid.successB3 c hc
  all_goals norm_num [planB3,B3,Profile.Band,Parity.evenHarmonics,Fixture.profile,scaleHarmonics]

theorem blocks_B3 (c : Params) (hc : B3.At c B3.G) :
    (B3.profile 1).BlocksPositive c :=
  blocks_at B3 (by simp) c hc (finite_B3 c hc)

theorem benchmark_3 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B3.At c (10)) : Upper (c.nu (avg (flux c u))) B3.ceiling := by
  refine numerical_bound B3 (by simp) blocks_B3 c u hu (10) hc ?_
  norm_num [B3]

end Transport.Proofs
end
