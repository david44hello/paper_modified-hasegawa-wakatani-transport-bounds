/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.FixtureData
public import Transport.Defs.Archive
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


/-- The rational profiles B1 to B4 have the indicated exact even supports.
The two slopes have degree eight and the variance weights have degree two or eight. -/
theorem archive_support (f : Fixture) (hf : f ∈ [B1,B2,B3,B4]) :
    Archive.support f.a [2,4,6,8] ∧ Archive.support f.b [2,4,6,8] ∧
    Archive.support f.p (if f.G = 10 then [2,4,6,8] else [2]) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;>
    norm_num [Archive.support,B1,B2,B3,B4]

/-- The denominator is the drive. The stated variance floor is exactly
one minus the sum of absolute harmonics, with no rounding. -/
theorem archive_floor (f : Fixture) (hf : f ∈ [B1,B2,B3,B4,B5,Archive.reduced]) :
    f.den = f.G ∧ 0 < f.floor ∧ f.floor = 1-(f.p.map (fun u => |u.2|)).sum := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- The two B5 certificates share all the mathematical data. -/
theorem archive_B5 :
    Archive.reduced = B5 ∧
    ∀ f ∈ [B5,Archive.reduced], f.aE = 0 ∧ f.cφ = 0 ∧ f.aQ = 1 ∧ f.cζ = 1/2 ∧
      f.lam = 0 ∧ f.a = [] ∧ Archive.support f.b [2,4,6,8,10,12,14,16] ∧
      (∀ x, (f.profile 1).weight x = 1) ∧
      f.objective = 16507070211357/2000000000000 ∧
      f.objective ≤ 8253536/1000000 ∧ f.objective < 8254/1000 := by
  refine ⟨rfl, fun f hf => ?_⟩
  have h : f = B5 := by simpa [show Archive.reduced = B5 from rfl] using hf
  subst f
  norm_num [B5,Archive.support,Fixture.profile,Profile.weight,cosSeries,scaleHarmonics,
    Fixture.objective,Fixture.den,slopeCost]

/-- The earlier B5 profile gives a larger objective and uses the energy term. -/
theorem archive_earlier :
    Archive.earlier.Arithmetic ∧ Archive.earlier.cφ = 1 ∧ 0 < Archive.earlier.aE ∧
    Archive.earlier.objective = 4015416774096689964891/407483066087500000000 ∧
    B5.objective < Archive.earlier.objective ∧
    Archive.earlier.objective ≤ 9854193/1000000 := by
  unfold Fixture.Arithmetic
  decide +kernel

/-- Failure of the full determinant test at K = 36. The enstrophy-free
test also lacks a positive first diagonal. Neither implies indefiniteness. -/
theorem archive_diagnostic (c : Params) (hc : B5.At c 2) :
    let P := B5.profile 1
    let s := spectrum 1 37
    let t := (1:ℝ)/37
    P.tailA c s t * P.tailB c s t < P.tailC c s t ^ 2 ∧
      P.tailA c s t - P.cζ*(c.D*s+c.α) = 0 := by
  intro P s t
  have hD : c.D = 1/1000 := by norm_num [hc.2.1,B5]
  have ha : c.α = 1/10 := by norm_num [hc.2.2.1,B5]
  have hG := hc.2.2.2.2
  have hs : 1378 < s ∧ s < 1379 := by
    simp only [s,spectrum,Nat.cast_one,one_mul]
    constructor <;> nlinarith [Real.pi_gt_three,Real.pi_lt_d4,Real.pi_pos]
  have hA : P.tailA c s t = s/2000 + 1/20 := by
    norm_num [Profile.tailA,Profile.commonLoss,P,Fixture.profile,B5,hD,ha]
    ring
  have hB : P.tailB c s t = 3*s/2000 + 6426/1000000 - 2/37*(16009408/1000000) := by
    norm_num [Profile.tailB,Profile.commonLoss,P,Fixture.profile,B5,hD,amplitude,scaleHarmonics,t]
    ring
  have hC : P.tailC c s t = s/2000 + 1/40 + 1/37*(2+16009408/1000000) := by
    norm_num [Profile.tailC,Profile.commonLoss,P,Fixture.profile,B5,hD,ha,hG,
      amplitude,scaleHarmonics,t]
    ring
  constructor
  · rw [hA,hB,hC]
    refine lt_trans (b := (74/100:ℝ)*(121/100)) ?_ ?_
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : 3*s/2000 + 6426/1000000 - 2/37*(16009408/1000000) ≤ 121/100) (by linarith)) (mul_lt_mul_of_pos_right (by linarith) (by norm_num))
    · exact lt_trans (by norm_num : (74/100:ℝ)*(121/100) < (12/10)^2)
        (pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide))
  · rw [hA,hD,ha]
    norm_num [P,B5,Fixture.profile]
    ring

end Transport.Proofs
end
