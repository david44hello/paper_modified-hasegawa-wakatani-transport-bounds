/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ShortPlan

public section
namespace Transport.Proofs.RationalTest

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem outer : planB4.outer = true := by decide +kernel

private theorem modes0 : planB4.batch 0 = true := by decide +kernel

private theorem modes1 : planB4.batch 1 = true := by decide +kernel

private theorem modes2 : planB4.batch 2 = true := by decide +kernel

private theorem modes3 : planB4.batch 3 = true := by decide +kernel

theorem checkedB4 : planB4.Checked :=
  ⟨outer,modes0,modes1,modes2,modes3⟩

end Transport.Proofs.RationalTest
