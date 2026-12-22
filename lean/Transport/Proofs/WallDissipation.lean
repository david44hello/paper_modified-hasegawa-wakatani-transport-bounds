/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallEqualLimit
public import Transport.Proofs.WallCommon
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



namespace WallLimits
variable {c : Params} {u : Fields}

lemma dissipation_limit (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α) :
    let Z := limsup (avg (normSq c (fluct c u.ζ))) atTop
    let P := limsup (avg (gradSq c u.ζ)) atTop
    let L := limsup (avg (flux c u)) atTop
    c.D*P ≤ √(c.α*c.G*L*Z) := by
  intro Z P L
  have hg := c.drop_pos
  have hd := c.diff_pos
  obtain ⟨_,hb,_,hl⟩ := from_lift c _ (channel_lift c u _ hu)
  obtain ⟨hz,hp⟩ := strain_equal_moments c u hu he ha
  have hE := ((majorant hb).const_mul c.G).add (zero (energy c u 0))
  have hB := (hE.sqrt.const_mul (√c.α)).mul (majorant hz.1).sqrt
  have hU := (hB.add ((zero (normSq c u.ζ 0)).div_const 2)).div_const c.D
  simp only [add_zero,zero_div] at hU
  have hx : √(c.α*c.G*L*Z) = √c.α * √(c.G*L) * √Z := by
    have hn : 0 ≤ L := hl
    rw [Real.sqrt_mul (by positivity : 0 ≤ c.α*c.G*L),mul_assoc,Real.sqrt_mul ha.le]
  rw [hx,← le_div_iff₀' hd]
  refine (limsup_le_limsup ?_ hp.2.1.isCoboundedUnder_le hU.isBoundedUnder_le).trans_eq hU.limsup_eq
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [le_div_iff₀' hd]
  obtain ⟨_,hp',hB'⟩ := strain_coupled_window c u hu he ha T hT
  refine hp'.trans (add_le_add (hB'.trans ?_) (le_of_eq (by ring)))
  gcongr <;> exact le_max_left _ _

lemma moment_root {Z L : ℝ} (ha : 0 < c.α) (hl : 0 ≤ L) (hz : Z ≤ c.G^2/4) :
    √(c.α*c.G*L*Z) ≤ 1/2*√c.α*c.G^((3:ℝ)/2)*√L := by
  have hg := c.drop_pos
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ c.α*c.G*L)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hl,
    ← Real.rpow_mul_natCast hg.le]
  norm_num
  ring

lemma normalized_limsup {F : ℝ → ℝ} (c : Params) (hb : IsBoundedUnder (· ≤ ·) atTop F)
    (hl : IsBoundedUnder (· ≥ ·) atTop F) :
    1 + limsup F atTop / (c.D*c.G) = limsup (c.nu F) atTop := by
  let g := fun x : ℝ => 1 + x/(c.D*c.G)
  have hm : Monotone g :=
    fun _ _ h => add_le_add_right (div_le_div_of_nonneg_right h
      (mul_pos c.diff_pos c.drop_pos).le) _
  have hc : Continuous g := continuous_const.add (continuous_id.div_const _)
  exact hm.map_limsup_of_continuousAt F hc.continuousAt hb hl.isCoboundedUnder_le

lemma coupled_product {Z P L : ℝ} (hz : 0 ≤ Z) (hp : 0 ≤ P)
    (h : ∀ δ, layer δ → 1+L/(c.D*c.G) ≤
      1/(2*δ)+δ^3*((√(2/(3*π))*(Z*P)^((1:ℝ)/4))/c.D)^2/15) :
    L ≤ layerConstant * (2/(3*π))^((1:ℝ)/4)*c.G*√c.D*(Z*P)^((1:ℝ)/8) := by
  have hs : √(√(2/(3*π))*(Z*P)^((1:ℝ)/4)) =
      (2/(3*π))^((1:ℝ)/4)*(Z*P)^((1:ℝ)/8) := by
    rw [Real.sqrt_mul (by positivity)]
    simp only [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : 0 ≤ 2/(3*π)),
      ← Real.rpow_mul (mul_nonneg hz hp)]
    norm_num
  refine (optimized (by positivity) h).trans_eq ?_
  rw [Real.sqrt_mul c.diff_pos.le,hs]
  ring

end WallLimits

end Transport.Proofs
end
