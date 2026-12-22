/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridBatches
public import Transport.Proofs.CheckedEarlier

public section
namespace Transport.Proofs.Grid
open RationalTest

set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

theorem readyEarlier : Ready Archive.earlier := by
  unfold Ready
  decide +kernel

private theorem start1 : waves planEarlier 1 4 = true := by decide +kernel

private theorem start5 : waves planEarlier 5 4 = true := by decide +kernel

private theorem start9 : waves planEarlier 9 4 = true := by decide +kernel

private theorem start13 : waves planEarlier 13 4 = true := by decide +kernel

private theorem start17 : waves planEarlier 17 4 = true := by decide +kernel

private theorem start21 : waves planEarlier 21 4 = true := by decide +kernel

private theorem start25 : waves planEarlier 25 4 = true := by decide +kernel

private theorem start29 : waves planEarlier 29 4 = true := by decide +kernel

private theorem start33 : waves planEarlier 33 2 = true := by decide +kernel

private theorem start35 : waves planEarlier 35 30 = true := by decide +kernel

theorem successEarlier : Success planEarlier := by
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
  by_cases h21 : k < 25
  · exact waves_at start21 (by omega) h21
  by_cases h25 : k < 29
  · exact waves_at start25 (by omega) h25
  by_cases h29 : k < 33
  · exact waves_at start29 (by omega) h29
  by_cases h33 : k < 35
  · exact waves_at start33 (by omega) h33
  exact waves_at start35 (by omega) (by omega)

end Transport.Proofs.Grid
end
