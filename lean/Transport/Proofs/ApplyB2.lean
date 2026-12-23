/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Benchmarks
public import Transport.Proofs.MatrixB2
public import Transport.Proofs.CheckedB2
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real
namespace Transport.Proofs
open RationalTest

theorem finite_B2 (c : Params) (hc : B2.At c B2.G) :
    (B2.profile 1).FiniteTests c 32 64 8 := by
  refine from_plan planB2 ?_ ?_ ?_ (by decide) checkedB2 Grid.readyB2 Grid.successB2 c hc
  all_goals norm_num [planB2,B2,Profile.Band,Parity.evenHarmonics,Fixture.profile,scaleHarmonics]

theorem blocks_B2 (c : Params) (hc : B2.At c B2.G) :
    (B2.profile 1).BlocksPositive c :=
  blocks_at B2 (by simp) c hc (finite_B2 c hc)

theorem benchmark_2 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B2.At c (16/5)) : Upper (c.nu (avg (flux c u))) B2.ceiling := by
  refine numerical_bound B2 (by simp) blocks_B2 c u hu (16/5) hc ?_
  norm_num [B2]

end Transport.Proofs
end
