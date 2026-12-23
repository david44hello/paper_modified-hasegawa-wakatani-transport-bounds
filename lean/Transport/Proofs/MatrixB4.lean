/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridBatches

public section
namespace Transport.Proofs.Grid
open RationalTest

set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

theorem readyB4 : Ready B4 := by
  unfold Ready
  decide +kernel

private theorem start1 : waves planB4 1 4 = true := by decide +kernel

private theorem start5 : waves planB4 5 4 = true := by decide +kernel

private theorem start9 : waves planB4 9 4 = true := by decide +kernel

private theorem start13 : waves planB4 13 4 = true := by decide +kernel

private theorem start17 : waves planB4 17 4 = true := by decide +kernel

private theorem start21 : waves planB4 21 3 = true := by decide +kernel

private theorem start24 : waves planB4 24 41 = true := by decide +kernel

theorem successB4 : Success planB4 := by
  intro k hk hu
  by_cases h1 : k < 5
  · exact waves_at start1 (by omega) h1
  by_cases h5 : k < 9
  · exact waves_at start5 (by omega) h5
  by_cases h9 : k < 13
  · exact waves_at start9 (by omega) h9
  by_cases h13 : k < 17
  · exact waves_at start13 (by omega) h13
  by_cases h17 : k < 21
  · exact waves_at start17 (by omega) h17
  by_cases h21 : k < 24
  · exact waves_at start21 (by omega) h21
  exact waves_at start24 (by omega) (by omega)

end Transport.Proofs.Grid
