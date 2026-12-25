/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridBatches

public section
namespace Transport.Proofs.Grid
open RationalTest

set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

theorem readyB3 : Ready B3 := by
  unfold Ready
  decide +kernel

private theorem start1 : waves planB3 1 2 = true := by decide +kernel

private theorem start3 : waves planB3 3 2 = true := by decide +kernel

private theorem start5 : waves planB3 5 2 = true := by decide +kernel

private theorem start7 : waves planB3 7 2 = true := by decide +kernel

private theorem start9 : waves planB3 9 2 = true := by decide +kernel

private theorem start11 : waves planB3 11 2 = true := by decide +kernel

private theorem start13 : waves planB3 13 2 = true := by decide +kernel

private theorem start15 : waves planB3 15 2 = true := by decide +kernel

private theorem start17 : waves planB3 17 2 = true := by decide +kernel

private theorem start19 : waves planB3 19 2 = true := by decide +kernel

private theorem start21 : waves planB3 21 2 = true := by decide +kernel

private theorem start23 : waves planB3 23 2 = true := by decide +kernel

private theorem start25 : waves planB3 25 2 = true := by decide +kernel

private theorem start27 : waves planB3 27 2 = true := by decide +kernel

private theorem start29 : waves planB3 29 2 = true := by decide +kernel

private theorem start31 : waves planB3 31 2 = true := by decide +kernel

private theorem start33 : waves planB3 33 2 = true := by decide +kernel

private theorem start35 : waves planB3 35 2 = true := by decide +kernel

private theorem start37 : waves planB3 37 2 = true := by decide +kernel

private theorem start39 : waves planB3 39 2 = true := by decide +kernel

private theorem start41 : waves planB3 41 2 = true := by decide +kernel

private theorem start43 : waves planB3 43 2 = true := by decide +kernel

private theorem start45 : waves planB3 45 2 = true := by decide +kernel

private theorem start47 : waves planB3 47 2 = true := by decide +kernel

private theorem start49 : waves planB3 49 2 = true := by decide +kernel

private theorem start51 : waves planB3 51 2 = true := by decide +kernel

private theorem start53 : waves planB3 53 2 = true := by decide +kernel

private theorem start55 : waves planB3 55 2 = true := by decide +kernel

private theorem start57 : waves planB3 57 2 = true := by decide +kernel

private theorem start59 : waves planB3 59 2 = true := by decide +kernel

private theorem start61 : waves planB3 61 2 = true := by decide +kernel

private theorem start63 : waves planB3 63 2 = true := by decide +kernel

theorem successB3 : Success planB3 := by
  intro k hk hu
  by_cases h1 : k < 3
  · exact waves_at start1 (by omega) h1
  by_cases h3 : k < 5
  · exact waves_at start3 (by omega) h3
  by_cases h5 : k < 7
  · exact waves_at start5 (by omega) h5
  by_cases h7 : k < 9
  · exact waves_at start7 (by omega) h7
  by_cases h9 : k < 11
  · exact waves_at start9 (by omega) h9
  by_cases h11 : k < 13
  · exact waves_at start11 (by omega) h11
  by_cases h13 : k < 15
  · exact waves_at start13 (by omega) h13
  by_cases h15 : k < 17
  · exact waves_at start15 (by omega) h15
  by_cases h17 : k < 19
  · exact waves_at start17 (by omega) h17
  by_cases h19 : k < 21
  · exact waves_at start19 (by omega) h19
  by_cases h21 : k < 23
  · exact waves_at start21 (by omega) h21
  by_cases h23 : k < 25
  · exact waves_at start23 (by omega) h23
  by_cases h25 : k < 27
  · exact waves_at start25 (by omega) h25
  by_cases h27 : k < 29
  · exact waves_at start27 (by omega) h27
  by_cases h29 : k < 31
  · exact waves_at start29 (by omega) h29
  by_cases h31 : k < 33
  · exact waves_at start31 (by omega) h31
  by_cases h33 : k < 35
  · exact waves_at start33 (by omega) h33
  by_cases h35 : k < 37
  · exact waves_at start35 (by omega) h35
  by_cases h37 : k < 39
  · exact waves_at start37 (by omega) h37
  by_cases h39 : k < 41
  · exact waves_at start39 (by omega) h39
  by_cases h41 : k < 43
  · exact waves_at start41 (by omega) h41
  by_cases h43 : k < 45
  · exact waves_at start43 (by omega) h43
  by_cases h45 : k < 47
  · exact waves_at start45 (by omega) h45
  by_cases h47 : k < 49
  · exact waves_at start47 (by omega) h47
  by_cases h49 : k < 51
  · exact waves_at start49 (by omega) h49
  by_cases h51 : k < 53
  · exact waves_at start51 (by omega) h51
  by_cases h53 : k < 55
  · exact waves_at start53 (by omega) h53
  by_cases h55 : k < 57
  · exact waves_at start55 (by omega) h55
  by_cases h57 : k < 59
  · exact waves_at start57 (by omega) h57
  by_cases h59 : k < 61
  · exact waves_at start59 (by omega) h59
  by_cases h61 : k < 63
  · exact waves_at start61 (by omega) h61
  exact waves_at start63 (by omega) (by omega)

end Transport.Proofs.Grid
