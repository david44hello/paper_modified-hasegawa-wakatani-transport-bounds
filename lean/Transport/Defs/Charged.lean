/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.WeightedBounds

@[expose] public section
noncomputable section
open Real Finset
namespace Transport.Weight

/-- The first eight even harmonics in the normalized sine majorant. -/
def eightTerms : Harmonics :=
  (List.range 8).reverse.map fun i => (2*(i+1),-(2/(4*((i:ℝ)+1)^2-1)))

/-- Mode i has physical radial index i+1. The last sixteen possible
neighbours above the cutoff are charged to the retained diagonal. -/
def crossingFee (i : ℕ) :=
  ∑ j ∈ Finset.range 16, |cosEntry eightTerms i (40+j)|

/-- The lower matrix after paying the crossing loss, extended by zero
on the opposite parity. Each parity has twenty free coordinates. -/
def charged (par : ℕ) (v : ℕ → ℂ) :=
  let x := fun i : ℕ => if i%2 = par then v (i/2) else 0
  ∑ i ∈ Finset.range 40, ((8283/10000*(1 - crossingFee i) - envelope (i+1))*‖x i‖^2 +
    8283/10000 * ∑ j ∈ Finset.range 40, cosEntry eightTerms i j * realPair (x i) (x j))

end Transport.Weight
end
