/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ReducedBand
public import Transport.Proofs.ShortCut
public import Transport.Defs.Reduced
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
open Real Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


open Reduced Finset

namespace Elimination

lemma full_margin (c : Params) (hc : B5.At c 2) (k : ℝ) (hk : 0 < k) (hu : k ≤ 36) :
    Tail.margin (Archive.reduced.profile 1) c k 64 ≤ 11 := by
  let P := Archive.reduced.profile 1
  let s := spectrum 65 k
  let t := k/s
  let a := P.tailA c s t
  let d := P.tailB c s t
  let g := P.tailC c s t
  have hD : c.D = 1/1000 := by norm_num [hc.2.1,B5]
  have ha : c.α = 1/10 := by norm_num [hc.2.2.1,B5]
  obtain ⟨_,_,hl,hh⟩ := radial_data k hk hu
  change 41000 ≤ s at hl
  change s ≤ 43100 at hh
  have ht : t ≤ 1/1000 := (div_le_iff₀ (by linarith : 0 < s)).mpr (by linarith)
  have ht' : 0 ≤ t := div_nonneg hk.le (by linarith)
  have hA : a = s/2000+1/20 := by
    norm_num [a,P,Profile.tailA,Profile.commonLoss,Fixture.profile,Archive.reduced,hD,ha]
    ring
  have hB : d = 3*s/2000 + 6426/1000000 - 2*t*(16009408/1000000) := by
    norm_num [d,P,Profile.tailB,Profile.commonLoss,Fixture.profile,Archive.reduced,hD,amplitude,
      scaleHarmonics]
    ring
  have hC : g = s/2000 + 1/40 + t*(2+16009408/1000000) := by
    norm_num [g,P,Profile.tailC,Profile.commonLoss,Fixture.profile,Archive.reduced,hD,ha,
      hc.2.2.2.2,amplitude,scaleHarmonics]
    ring
  change (a*d-g^2)/(a+d) ≤ 11
  apply (div_le_iff₀ (by linarith : 0 < a+d)).mpr
  have h₁ : 0 ≤ (a-11)*(3*a-d) := mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ (108/5-a)*a := mul_nonneg (by linarith) (by linarith)
  have h₃ : (a-1/40)^2 ≤ g^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith only [h₁,h₂,h₃,show 0 ≤ a by linarith]

lemma charge_entry (s : ℝ) (hs : 20 ≤ C s) (n q r : ℂ) :
    11*(‖n‖^2+‖q‖^2)+‖q‖^2 ≤
      (C s*‖n+q‖^2 + 2*realPair r (n+q)) + 40*‖q‖^2 + ‖r‖^2 := by
  have hn : ‖n‖ ≤ ‖n+q‖ + ‖q‖ := by simpa using norm_sub_le (n+q) q
  have hm : 11*‖n‖^2 ≤ 19*‖n+q‖^2+28*‖q‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,
      sq_nonneg (2*‖n+q‖ - 3*‖q‖),sq_nonneg ‖n+q‖,sq_nonneg ‖q‖]
  have hb := (abs_le.mp (Tail.pair_bound r (n+q))).1
  linarith only [hm,hb,sq_nonneg (‖r‖ - ‖n+q‖),
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖n+q‖)]

lemma high_charge (k : ℝ) (hk : 0 < k) (hu : k ≤ 36) (n q : ℕ → ℂ) :
    let u := high 64 n
    let x := high 64 q
    let r := adjoint k 96 x
    11*modeMass 96 u x + Reduced.mass 96 x ≤
      (∑ i ∈ range 96, (C (spectrum (i+1) k)*‖u i+x i‖^2 +
        2*realPair (r i) (u i+x i))) + 40*Reduced.mass 96 x + Reduced.mass 96 r := by
  intro u x r
  rw [modeMass,Reduced.mass,Reduced.mass,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i < 64
  · simp [u,x,high,hi,realPair]
  have hspec : spectrum 65 k ≤ spectrum (i+1) k := by unfold spectrum; gcongr; omega
  apply charge_entry
  unfold C
  linarith only [hspec,(radial_data k hk hu).2.2.1,one_div_pos.mpr (sp k i)]

end Elimination

end Transport.Proofs
end
