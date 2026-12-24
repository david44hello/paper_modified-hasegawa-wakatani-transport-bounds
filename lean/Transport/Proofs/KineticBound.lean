/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ThinPrice
public import Transport.Proofs.WeightedPolynomial
public import Transport.Proofs.RadialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open Weight

namespace Kinetic
open Finset

lemma viscous (c : Params) {t : ℝ} (ht : 0 ≤ t) :
    factor c t ≤ 9/(16*√3*π^3*c.D) := by
  have hd := c.diff_pos
  have ha := c.coupling_nonneg
  let u := √3*√t
  have hu : 0 ≤ u := by unfold u; positivity
  have hs : u^2 = 3*t := by
    unfold u
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt ht]
  have hh : 16*π^3*u ≤ 9*(π^2+t)^2 := by
    have he : 9*(π^2+t)^2 = (3*π^2+u^2)^2 := by rw [hs]; ring
    rw [he]
    linarith only [mul_nonneg (sq_nonneg (u-π))
      (show 0 ≤ u^2 + 2*π*u + 9*π^2 by positivity)]
  rw [factor,div_le_div_iff₀ (objective_pos c ht) (by positivity),M]
  unfold u at hh
  linarith only [mul_le_mul_of_nonneg_right hh hd.le, mul_nonneg ha
    (show 0 ≤ 1+(π^2+t) by positivity)]

lemma resistive (c : Params) (ha : 0 < c.α) {t : ℝ} (ht : 0 ≤ t) :
    factor c t ≤ 1/(2*√(1+π^2)*c.α) := by
  have hd := c.diff_pos
  have hs : 2*√(1+π^2)*√t ≤ 1+π^2+t := by
    linarith only [sq_nonneg (√(1+π^2)-√t), Real.sq_sqrt (by positivity : 0 ≤ 1+π^2),
      Real.sq_sqrt ht]
  rw [factor,div_le_div_iff₀ (objective_pos c ht) (by positivity),M]
  linarith only [mul_le_mul_of_nonneg_right hs ha.le,mul_nonneg hd.le (sq_nonneg (π^2+t))]

end Kinetic
open Kinetic

theorem kinetic_bound (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    let C := c.α*c.G^2/8 * Weight.factor c (Weight.maximumAt c)
    Upper (avg (flux c u)) C ∧
    C ≤ min (9*c.α*c.G^2/(128*√3*π^3*c.D)) (c.G^2/(16*√(1+π^2))) := by
  let t := maximumAt c
  have ht : 0 < t := at_pos c
  have hn : 0 ≤ factor c t := div_nonneg (Real.sqrt_nonneg _) (objective_pos c ht.le).le
  have hb := kinetic_weight c u hu he ha _ plain (√t/c.α) (c.α/2*factor c t)
    (by positivity) (by positivity) (fun _ _ => constant_test (price_optimal c ha _))
  have hw : 0 ≤ c.α*c.G^2/8 := by positivity
  refine ⟨?_,le_min ?_ ?_⟩
  · rwa [show c.α/2*factor c t*c.G^2/4 = c.α*c.G^2/8*factor c t by ring] at hb
  · exact (mul_le_mul_of_nonneg_left (viscous c ht.le) hw).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (resistive c ha ht.le) hw).trans_eq (by field_simp; ring)

theorem kinetic_example (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hg : c.G = 2) (ha : c.α = 1/10) (hd : c.D = 1/1000) :
    limsup (c.nu (avg (flux c u))) atTop < 67/2 := by
  have hα : 0 < c.α := by rw [ha]; norm_num
  let t := maximumAt c
  have ht : 0 < t := at_pos c
  have hp : 49/5 < π^2 := by nlinarith [Real.pi_gt_d2]
  have hh : 5/39*(t+9) < M c (π^2+t) := by
    have hs : (49/5+t)^2 ≤ (π^2+t)^2 := by gcongr
    rw [M,hd,ha]
    linarith only [sq_nonneg (t-9/2),hs,hp,ht]
  have hf : factor c t < 13/10 := by
    rw [factor,div_lt_iff₀ (objective_pos c ht.le)]
    linarith only [hh,sq_nonneg (√t-3),Real.sq_sqrt ht.le]
  obtain ⟨hb,hl,hu'⟩ := (kinetic_bound c u hu he hα).1
  let g := fun x : ℝ => 1 + x/(c.D*c.G)
  have hm : Monotone g := fun _ _ h => add_le_add le_rfl
    (div_le_div_of_nonneg_right h (mul_pos c.diff_pos c.drop_pos).le)
  have hc : Continuous g := by unfold g; fun_prop
  change limsup (g ∘ avg (flux c u)) atTop < _
  rw [← hm.map_limsup_of_continuousAt _ hc.continuousAt hb hl.isCoboundedUnder_le]
  refine lt_of_le_of_lt (hm hu') ?_
  unfold g
  rw [hg,ha,hd]
  change 1+(1/10*2^2/8*factor c t)/(1/1000*2) < 67/2
  field_simp
  linarith only [hf]

end Transport.Proofs
end
