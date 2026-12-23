/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ShortPlan
public import Transport.Defs.Archive

@[expose] public section
namespace Transport.Proofs.RationalTest

def planEarlier : Plan where
  f := Archive.earlier
  J := 32
  d := 8
  cuts := [10,10,10,10,10,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,
    8,8,6,6,6,6,6,6,6,4,4,4,2,2]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem outer : planEarlier.outer = true := by decide +kernel

private theorem modes0 : planEarlier.batch 0 = true := by decide +kernel

private theorem modes1 : planEarlier.batch 1 = true := by decide +kernel

private theorem modes2 : planEarlier.batch 2 = true := by decide +kernel

private theorem modes3 : planEarlier.batch 3 = true := by decide +kernel

theorem checkedEarlier : planEarlier.Checked :=
  ⟨outer,modes0,modes1,modes2,modes3⟩

end Transport.Proofs.RationalTest
