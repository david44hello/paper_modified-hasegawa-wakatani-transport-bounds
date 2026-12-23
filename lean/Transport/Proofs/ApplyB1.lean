/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Benchmarks
public import Transport.Proofs.MatrixB1
public import Transport.Proofs.CheckedB1
import Transport.Proofs.Arithmetic
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real
namespace Transport.Proofs
open RationalTest

theorem finite_B1 (c : Params) (hc : B1.At c B1.G) :
    (B1.profile 1).FiniteTests c 32 64 8 := by
  refine from_plan planB1 ?_ ?_ ?_ (by decide) checkedB1 Grid.readyB1 Grid.successB1 c hc
  all_goals norm_num [planB1,B1,Profile.Band,Parity.evenHarmonics,Fixture.profile,scaleHarmonics]

theorem blocks_B1 (c : Params) (hc : B1.At c B1.G) :
    (B1.profile 1).BlocksPositive c :=
  blocks_at B1 (by simp) c hc (finite_B1 c hc)

theorem benchmark_1 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B1.At c (√(512/5))) : Upper (c.nu (avg (flux c u))) B1.ceiling := by
  refine numerical_bound B1 (by simp) blocks_B1 c u hu (√(512/5)) hc ?_
  exact ((div_lt_one (show 0 < (B1.G:ℝ) by norm_num [B1])).mp first_drive.2.2).le

end Transport.Proofs
end
