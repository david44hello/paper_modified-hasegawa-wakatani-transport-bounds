/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridBatches

public section
namespace Transport.Proofs.Grid
open RationalTest

set_option maxRecDepth 12288
set_option maxHeartbeats 12000000

theorem readyB5 : Ready B5 := by
  unfold Ready
  decide +kernel

private theorem start1 : waves planB5 1 1 = true := by decide +kernel

private theorem start2 : waves planB5 2 1 = true := by decide +kernel

private theorem start3 : waves planB5 3 1 = true := by decide +kernel

private theorem start4 : waves planB5 4 1 = true := by decide +kernel

private theorem start5 : waves planB5 5 1 = true := by decide +kernel

private theorem start6 : waves planB5 6 1 = true := by decide +kernel

private theorem start7 : waves planB5 7 1 = true := by decide +kernel

private theorem start8 : waves planB5 8 1 = true := by decide +kernel

private theorem start9 : waves planB5 9 1 = true := by decide +kernel

private theorem start10 : waves planB5 10 1 = true := by decide +kernel

private theorem start11 : waves planB5 11 1 = true := by decide +kernel

private theorem start12 : waves planB5 12 1 = true := by decide +kernel

private theorem start13 : waves planB5 13 1 = true := by decide +kernel

private theorem start14 : waves planB5 14 1 = true := by decide +kernel

private theorem start15 : waves planB5 15 1 = true := by decide +kernel

private theorem start16 : waves planB5 16 1 = true := by decide +kernel

private theorem start17 : waves planB5 17 1 = true := by decide +kernel

private theorem start18 : waves planB5 18 1 = true := by decide +kernel

private theorem start19 : waves planB5 19 1 = true := by decide +kernel

private theorem start20 : waves planB5 20 1 = true := by decide +kernel

private theorem start21 : waves planB5 21 1 = true := by decide +kernel

private theorem start22 : waves planB5 22 1 = true := by decide +kernel

private theorem start23 : waves planB5 23 1 = true := by decide +kernel

private theorem start24 : waves planB5 24 1 = true := by decide +kernel

private theorem start25 : waves planB5 25 1 = true := by decide +kernel

private theorem start26 : waves planB5 26 1 = true := by decide +kernel

private theorem start27 : waves planB5 27 1 = true := by decide +kernel

private theorem start28 : waves planB5 28 1 = true := by decide +kernel

private theorem start29 : waves planB5 29 1 = true := by decide +kernel

private theorem start30 : waves planB5 30 1 = true := by decide +kernel

private theorem start31 : waves planB5 31 1 = true := by decide +kernel

private theorem start32 : waves planB5 32 1 = true := by decide +kernel

private theorem start33 : waves planB5 33 1 = true := by decide +kernel

private theorem start34 : waves planB5 34 1 = true := by decide +kernel

private theorem start35 : waves planB5 35 1 = true := by decide +kernel

private theorem start36 : waves planB5 36 1 = true := by decide +kernel

private theorem start37 : waves planB5 37 1 = true := by decide +kernel

private theorem start38 : waves planB5 38 1 = true := by decide +kernel

private theorem start39 : waves planB5 39 1 = true := by decide +kernel

private theorem start40 : waves planB5 40 1 = true := by decide +kernel

private theorem start41 : waves planB5 41 1 = true := by decide +kernel

private theorem start42 : waves planB5 42 1 = true := by decide +kernel

private theorem start43 : waves planB5 43 22 = true := by decide +kernel

theorem successB5 : Success planB5 := by
  intro k hk hu
  by_cases h1 : k < 2
  · exact waves_at start1 (by omega) h1
  by_cases h2 : k < 3
  · exact waves_at start2 (by omega) h2
  by_cases h3 : k < 4
  · exact waves_at start3 (by omega) h3
  by_cases h4 : k < 5
  · exact waves_at start4 (by omega) h4
  by_cases h5 : k < 6
  · exact waves_at start5 (by omega) h5
  by_cases h6 : k < 7
  · exact waves_at start6 (by omega) h6
  by_cases h7 : k < 8
  · exact waves_at start7 (by omega) h7
  by_cases h8 : k < 9
  · exact waves_at start8 (by omega) h8
  by_cases h9 : k < 10
  · exact waves_at start9 (by omega) h9
  by_cases h10 : k < 11
  · exact waves_at start10 (by omega) h10
  by_cases h11 : k < 12
  · exact waves_at start11 (by omega) h11
  by_cases h12 : k < 13
  · exact waves_at start12 (by omega) h12
  by_cases h13 : k < 14
  · exact waves_at start13 (by omega) h13
  by_cases h14 : k < 15
  · exact waves_at start14 (by omega) h14
  by_cases h15 : k < 16
  · exact waves_at start15 (by omega) h15
  by_cases h16 : k < 17
  · exact waves_at start16 (by omega) h16
  by_cases h17 : k < 18
  · exact waves_at start17 (by omega) h17
  by_cases h18 : k < 19
  · exact waves_at start18 (by omega) h18
  by_cases h19 : k < 20
  · exact waves_at start19 (by omega) h19
  by_cases h20 : k < 21
  · exact waves_at start20 (by omega) h20
  by_cases h21 : k < 22
  · exact waves_at start21 (by omega) h21
  by_cases h22 : k < 23
  · exact waves_at start22 (by omega) h22
  by_cases h23 : k < 24
  · exact waves_at start23 (by omega) h23
  by_cases h24 : k < 25
  · exact waves_at start24 (by omega) h24
  by_cases h25 : k < 26
  · exact waves_at start25 (by omega) h25
  by_cases h26 : k < 27
  · exact waves_at start26 (by omega) h26
  by_cases h27 : k < 28
  · exact waves_at start27 (by omega) h27
  by_cases h28 : k < 29
  · exact waves_at start28 (by omega) h28
  by_cases h29 : k < 30
  · exact waves_at start29 (by omega) h29
  by_cases h30 : k < 31
  · exact waves_at start30 (by omega) h30
  by_cases h31 : k < 32
  · exact waves_at start31 (by omega) h31
  by_cases h32 : k < 33
  · exact waves_at start32 (by omega) h32
  by_cases h33 : k < 34
  · exact waves_at start33 (by omega) h33
  by_cases h34 : k < 35
  · exact waves_at start34 (by omega) h34
  by_cases h35 : k < 36
  · exact waves_at start35 (by omega) h35
  by_cases h36 : k < 37
  · exact waves_at start36 (by omega) h36
  by_cases h37 : k < 38
  · exact waves_at start37 (by omega) h37
  by_cases h38 : k < 39
  · exact waves_at start38 (by omega) h38
  by_cases h39 : k < 40
  · exact waves_at start39 (by omega) h39
  by_cases h40 : k < 41
  · exact waves_at start40 (by omega) h40
  by_cases h41 : k < 42
  · exact waves_at start41 (by omega) h41
  by_cases h42 : k < 43
  · exact waves_at start42 (by omega) h42
  exact waves_at start43 (by omega) (by omega)

end Transport.Proofs.Grid
