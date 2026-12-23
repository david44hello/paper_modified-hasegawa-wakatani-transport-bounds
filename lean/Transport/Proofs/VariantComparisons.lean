/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Variant
public import Transport.Proofs.KineticOptimum
public import Transport.Proofs.PriceObstruction
public import Transport.Proofs.KineticEnvelope
public import Transport.Proofs.RadialMeasure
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
open Weight Variant

open MeasureTheory Radial

theorem kinetic_l2_test (c : Params) (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (γ : ℝ) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m →
      Weight.Dominates p γ (Weight.thinPrice c (√(1+π^2)/c.α) (wave c m)))
    (v : ℝ → ℂ) (hv : IntegrableOn (fun x => ‖v x‖^2) (Icc 0 1)) :
    IntegrableOn (fun x => p x * ‖v x‖^2) (Icc 0 1) ∧
      (1/(4*√(1+π^2)))*(∫ x in (0:ℝ)..1, ‖v x‖^2) ≤
        γ*(∫ x in (0:ℝ)..1, p x * ‖v x‖^2) := by
  obtain ⟨B,_,hB⟩ := upper_bound hp
  have hh := ((kinetic_obstruction c ha p hp γ hg).2 hd).1
  have hi : IntegrableOn (fun x => p x * ‖v x‖^2) (Icc 0 1) := by
    refine (hv.const_mul B).mono' (hp.1.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
    filter_upwards [hB] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  refine ⟨hi,?_⟩
  rw [interval_eq,interval_eq,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (hv.const_mul _) (hi.const_mul _)
  filter_upwards [hh] with x hx
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hx (sq_nonneg ‖v x‖)

theorem kinetic_first_equality (c : Params) (ha : 0 < c.α) (k : ℝ) :
    let u := √(1+π^2)
    Weight.thinPrice c (u/c.α) k 1 = 1/(4*u) := by
  intro u
  have hu : 0 < u := by unfold u; positivity
  have hh : u^2 = 1+π^2 := Real.sq_sqrt (by positivity)
  simp only [thinPrice,spectrum,Nat.cast_one,one_mul,div_pow,div_mul_cancel₀ _ (by positivity : c.α^2 ≠ 0)]
  field_simp
  linarith only [hh]

theorem kinetic_majorant (c : Params) (ha : 0 < c.α) (j : ℕ) (hj : 1 ≤ j) :
    let t := ((j:ℝ)^2-2/3)*π^2
    (∀ k : ℝ, Weight.price c (π/(√3*c.α)) k j < Variant.majorant c j (k^2)) ∧
      0 ≤ t ∧ IsGreatest (Variant.majorant c j '' Ici 0) (Variant.majorant c j t) ∧
      Variant.majorant c j t = 2/(3*(j:ℝ)^2-1)*Weight.kineticCost c := by
  have hd := c.diff_pos
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hpi := pi_pos
  have hs := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
  have hj2 : 1 ≤ (j:ℝ)^2 := one_le_pow₀ hj'
  have hj0 : 0 < (j:ℝ) := zero_lt_one.trans_le hj'
  have hb : 0 < 3*(j:ℝ)^2-1 := by linarith
  intro t
  have ht : 0 < t := mul_pos (by linarith) (by positivity)
  refine ⟨fun k => ?_,ht.le,⟨⟨t,ht.le,rfl⟩,?_⟩,?_⟩
  · let β := π/(√3*c.α)
    let s := spectrum j k
    have hβ : 0 < β := by unfold β; positivity
    have hs' : 0 < s := by unfold s spectrum; positivity
    have hx : β^2*c.α^2 = π^2/3 := by
      unfold β
      rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
      field_simp
    have hm : c.D*s^2 < M c s := lt_add_of_pos_right _ (by positivity)
    change (β^2*c.α^2+k^2)/(4*β*M c s) < _
    rw [hx]
    refine lt_of_lt_of_eq (div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left hm (by positivity : 0 < 4*β))) ?_
    unfold majorant β s spectrum
    field_simp
  · rintro _ ⟨y,hy,rfl⟩
    have hy' : 0 ≤ y := hy
    unfold majorant
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold t
    linarith only [mul_nonneg (show 0 ≤ ((j:ℝ)^2-1/3)*π^2 by
      exact mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg (y-((j:ℝ)^2-2/3)*π^2))]
  · unfold majorant kineticCost
    field_simp
    unfold t
    ring

theorem kinetic_example_margin (c : Params) (ha : c.α = 1/10) (hd : c.D = 1/1000)
    (t : ℝ) (ht : 0 ≤ t) :
    1/1000*((t-9/2)^2+7/4) < Weight.M c (π^2+t) - 5/39*(t+9) ∧
      √t/(t+9) ≤ 1/6 ∧ Weight.factor c t < 13/10 := by
  have hp : 49/5 < π^2 := by nlinarith [Real.pi_gt_d2]
  have hs : (49/5+t)^2 ≤ (π^2+t)^2 := by gcongr
  have hh : 1/1000*((t-9/2)^2+7/4) < M c (π^2+t) - 5/39*(t+9) := by
    rw [M,hd,ha]
    linarith only [hs,hp,ht]
  have hu : √t/(t+9) ≤ 1/6 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (√t-3),Real.sq_sqrt ht]
  refine ⟨hh,hu,?_⟩
  rw [div_le_iff₀ (by positivity)] at hu
  rw [factor,div_lt_iff₀ (Kinetic.objective_pos c ht)]
  linarith only [hu,hh,sq_nonneg (t-9/2)]

end Transport.Proofs
end
