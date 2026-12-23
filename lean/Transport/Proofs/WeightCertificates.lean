/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrictBlocks
import Mathlib.Tactic.NormNum

public section
namespace Transport.Proofs
open Weight Weighted

/-- Diagonal scalings for the first forty indices. These integers are
witnesses for strict inequalities checked below by exact arithmetic. -/
private def oneVector : List ℕ :=
  [10622,38,4963,41,2054,40,835,38,348,37,
  157,37,83,36,54,36,43,36,38,36,
  37,36,36,36,36,36,36,35,35,35,
  35,35,35,35,35,35,35,35,35,35]
private def eightVector : List ℕ :=
  [418872,71,175315,92,109786,110,80546,125,64277,138,
  54046,149,47089,159,42073,167,38175,173,32482,179,
  27807,183,24022,187,20981,190,18500,192,16465,194,
  14794,196,13433,197,12344,198,11516,198,10955,199]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private theorem one_pass : allRows 1 (17/20) oneVector = true := by decide +kernel

private theorem eight_pass : allRows 8 (8283/10000) eightVector = true := by decide +kernel

noncomputable section
theorem weight_one : Weight.Dominates (Weight.cosine 1) (17/20) Weight.envelope := by
  simpa using bound_of_test (by decide) (by norm_num) one_pass
    (by norm_num [amplitude,coefficients])

theorem weight_eight : Weight.Dominates (Weight.cosine 8) (8283/10000) Weight.envelope := by
  simpa using bound_of_test (by decide) (by norm_num) eight_pass (by rw [mass_eight]; norm_num)

theorem weight_eight_blocks (par : ℕ) (hp : par < 2) (v : ℕ → ℂ)
    (hv : ∃ i < 20, v i ≠ 0) : 0 < Weight.charged par v :=
  blocks_of_test eight_pass par hp v hv

end
end Transport.Proofs
