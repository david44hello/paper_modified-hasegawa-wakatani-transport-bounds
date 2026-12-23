/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Tails

@[expose] public section
namespace Transport.Archive

/-- Exact support in positive frequencies, listed in increasing order. -/
def support (xs : List (ℕ × ℚ)) (indices : List ℕ) : Prop :=
  xs.map Prod.fst = indices ∧ ∀ u ∈ xs, u.2 ≠ 0

/-- The data in P33427c4af154 at J = 64, K = 36. The ceiling field
uses the displayed upper bound, which is below the input ceiling 8.254. -/
def reduced : Fixture where
  G := 2
  α := 1/10
  ν := 1/1000
  aE := 0
  aQ := 1
  cφ := 0
  cζ := 1/2
  lam := 0
  γ := 6426/1000000
  a := []
  b := [(2,3870138/1000000), (4,3500607/1000000), (6,2947446/1000000),
    (8,2291267/1000000), (10,1621272/1000000), (12,1018408/1000000),
    (14,541439/1000000), (16,218831/1000000)]
  p := []
  floor := 1
  exactValue := 16507070211357/2000000000000
  ceiling := 8253536/1000000

/-- The superseded B5 profile Pebf45aa59451 at J = 32, K = 64. -/
def earlier : Fixture where
  G := 2
  α := 1/10
  ν := 1/1000
  aE := 1007/100000000
  aQ := 32372041/12500000
  cφ := 1
  cζ := 138615511/100000000
  lam := 31795467/10000000
  γ := 261009767919/25000000000000
  a := [(2,-3502/1007), (4,-136/53), (6,-1820/1007), (8,-1038/1007)]
  b := [(2,88461772/32372041), (4,81691581/32372041),
    (6,262432971/129488164), (8,150193271/129488164)]
  p := [(2,-152959277471/261009767919)]
  floor := 108050490448/261009767919
  exactValue := 4015416774096689964891/407483066087500000000
  ceiling := 9854193/1000000

end Transport.Archive
end
