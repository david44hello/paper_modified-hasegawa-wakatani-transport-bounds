/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridBatches

public section
namespace Transport.Proofs.Grid
open RationalTest

set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

theorem readyB1 : Ready B1 := by
  unfold Ready
  decide +kernel

private theorem start1 : waves planB1 1 4 = true := by decide +kernel

private theorem start5 : waves planB1 5 4 = true := by decide +kernel

private theorem start9 : waves planB1 9 4 = true := by decide +kernel

private theorem start13 : waves planB1 13 52 = true := by decide +kernel

theorem successB1 : Success planB1 := by
  intro k hk hu
  by_cases h1 : k < 5
  · exact waves_at start1 (by omega) h1
  by_cases h5 : k < 9
  · exact waves_at start5 (by omega) h5
  by_cases h9 : k < 13
  · exact waves_at start9 (by omega) h9
  exact waves_at start13 (by omega) (by omega)

end Transport.Proofs.Grid
