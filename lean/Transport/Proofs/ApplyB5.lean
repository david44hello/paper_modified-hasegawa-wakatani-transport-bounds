/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Benchmarks
public import Transport.Proofs.MatrixB5
public import Transport.Proofs.CheckedB5
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real
namespace Transport.Proofs
open RationalTest

theorem finite_B5 (c : Params) (hc : B5.At c B5.G) :
    (B5.profile 1).FiniteTests c 64 64 16 := by
  refine from_plan planB5 ?_ ?_ ?_ (by decide) checkedB5 Grid.readyB5 Grid.successB5 c hc
  all_goals norm_num [planB5,B5,Profile.Band,Parity.evenHarmonics,Fixture.profile,scaleHarmonics]

theorem blocks_B5 (c : Params) (hc : B5.At c B5.G) :
    (B5.profile 1).BlocksPositive c :=
  blocks_at B5 (by simp) c hc (finite_B5 c hc)

theorem benchmark_5 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B5.At c (2)) : Upper (c.nu (avg (flux c u))) B5.ceiling := by
  refine numerical_bound B5 (by simp) blocks_B5 c u hu (2) hc ?_
  norm_num [B5]

end Transport.Proofs
end
