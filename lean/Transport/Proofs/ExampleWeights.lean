/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Fixtures

public section
namespace Transport.Proofs

/-- Table of normalized coefficients. The rational pre-transfer drive is used. -/
theorem weights_B1 :
    B1.den = 253/25 ∧ B1.cφ = 1 ∧ B1.floor = 689/703 ∧
    |B1.aE/B1.den - 674/1000| < 1/2000 ∧ |B1.aQ/B1.den - 498/1000| < 1/2000 ∧
    |B1.cζ/B1.den - 323/1000000| < 1/2000000 ∧
    |B1.γ/B1.den - 278/100000000000| < 1/200000000000 := by
  decide +kernel

/-- Normalized coefficients at B2. The enstrophy coefficient vanishes. -/
theorem weights_B2 :
    B2.den = 16/5 ∧ B2.cφ = 1 ∧ B2.floor = 10/101 ∧
    |B2.aE/B2.den - 2074/1000| < 1/2000 ∧ |B2.aQ/B2.den - 1662/1000| < 1/2000 ∧
    B2.cζ/B2.den = 0 ∧ |B2.γ/B2.den - 126/100000000000| < 1/200000000000 := by
  decide +kernel

/-- Normalized coefficients and certified lower bound on the variance weight at B3. -/
theorem weights_B3 :
    B3.den = 10 ∧ B3.cφ = 1 ∧ |B3.floor - 50/1000| < 1/2000 ∧
    |B3.aE/B3.den - 110/1000| < 1/2000 ∧ |B3.aQ/B3.den - 674/100000| < 1/200000 ∧
    |B3.cζ/B3.den - 262/100000| < 1/200000 ∧
    |B3.γ/B3.den - 559/100000| < 1/200000 := by
  decide +kernel

/-- Normalized coefficients at B4. All five balance coefficients are positive. -/
theorem weights_B4 :
    B4.den = 2 ∧ B4.cφ = 1 ∧ |B4.floor - 252/1000| < 1/2000 ∧
    |B4.aE/B4.den - 936/1000| < 1/2000 ∧ |B4.aQ/B4.den - 646/1000| < 1/2000 ∧
    |B4.cζ/B4.den - 606/10000| < 1/20000 ∧ |B4.γ/B4.den - 235/100000| < 1/200000 ∧
    0 < B4.aE ∧ 0 < B4.aE*B4.cφ ∧ 0 < B4.aQ ∧ 0 < B4.cζ ∧ 0 < B4.γ := by
  decide +kernel

/-- Normalized coefficients at B5. Both the density and kinetic coefficients vanish. -/
theorem weights_B5 :
    B5.den = 2 ∧ B5.cφ = 0 ∧ B5.floor = 1 ∧ B5.aE = 0 ∧ B5.aE*B5.cφ = 0 ∧
    B5.aE/B5.den = 0 ∧ B5.aQ/B5.den = 500/1000 ∧ B5.cζ/B5.den = 250/1000 ∧
    B5.γ/B5.den = 3213/1000000 ∧
    B5.objective = 16507070211357/2000000000000 ∧ B5.objective ≤ 8253536/1000000 := by
  decide +kernel

/-- Energy and PV are the two largest listed multipliers at B1 and B2. -/
theorem weights_order :
    (B1.cζ/B1.den < B1.aQ/B1.den ∧ B1.γ/B1.den < B1.aQ/B1.den ∧
      B1.aQ/B1.den < B1.aE/B1.den) ∧
    (B2.cζ/B2.den < B2.aQ/B2.den ∧ B2.γ/B2.den < B2.aQ/B2.den ∧
      B2.aQ/B2.den < B2.aE/B2.den) := by
  decide +kernel

end Transport.Proofs
