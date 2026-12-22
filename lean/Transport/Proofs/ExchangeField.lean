/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Green
public import Transport.Defs.Exchange
public import Transport.Proofs.Centering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set
open scoped Topology
namespace Transport.Proofs

namespace ExchangeWork
open Exchange

lemma potential_smooth : smooth potential := by unfold smooth potential; fun_prop
lemma low_smooth : smooth low := by unfold smooth low; fun_prop
lemma high_smooth : smooth Exchange.high := by unfold smooth Exchange.high; fun_prop

lemma potential_period (c : Params) (hL : c.Ly = 2*π) : PeriodicY c potential := by
  intro t _ x _ y
  simp [potential,hL]

lemma high_period (c : Params) (hL : c.Ly = 2*π) : PeriodicY c Exchange.high := by
  intro t _ x _ y
  simp [Exchange.high,hL]

lemma high_zero : WallZero Exchange.high := by
  intro t _ x hx y
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl <;> simp [Exchange.high]

lemma low_zero : WallZero low := by
  intro t _ x hx y
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl <;> simp [low]

lemma potential_lap (t x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    lap potential t x y = -(π^2+1)*potential t x y := by
  have h₁ (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      dx potential t r y = Real.cos (π*r)*π*Real.cos y :=
    (((hasDerivAt_id' r).const_mul π).sin.mul_const (Real.cos y)
      |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one r hr)).trans (by ring)
  have h₂ := ((((hasDerivAt_id' x).const_mul π).cos.mul_const π).mul_const
    (Real.cos y)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  have h₃ : dy potential t x = fun v => Real.sin (π*x)*(-Real.sin v) :=
    funext fun v => ((Real.hasDerivAt_cos v).const_mul _).deriv
  have hr := derivWithin_congr (s := Icc (0:ℝ) 1) (x := x)
    (f₁ := fun r => dx potential t r y) (f := fun r => Real.cos (π*r)*π*Real.cos y)
    (fun r h => h₁ r h) (h₁ x hx)
  rw [lap, show dx (dx potential) t x y = _ from hr.trans h₂]
  change _ + deriv (dy potential t x) y = _
  rw [h₃, show deriv (fun v => Real.sin (π*x)*(-Real.sin v)) y =
    Real.sin (π*x)*(-Real.cos y) from ((Real.hasDerivAt_sin y).neg.const_mul _).deriv]
  unfold potential
  ring

lemma density_mean (c : Params) (hL : c.Ly = 2*π) (t x y : ℝ) :
    zonal c sample.n t x = low t x y := by
  have hi : IntervalIntegrable (fun v => Real.sin (2*π*x)*Real.sin v)
      MeasureTheory.volume 0 (2*π) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  simp only [sample, zonal, low, Exchange.high, Pi.add_apply, hL]
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const_mul,integral_sin,intervalIntegral.integral_const]
  simp only [Real.cos_zero, Real.cos_two_pi, smul_eq_mul, sub_zero]
  field_simp
  ring

end ExchangeWork
open ExchangeWork

theorem exchange_spatial (c : Params) (hL : c.Ly = 2*π) :
    let u := Exchange.sample
    SpatialTest c u ∧ fluct c u.n = Exchange.high ∧ u.n - fluct c u.n = Exchange.low ∧
    (∀ t x y, zonal c u.n t x = Exchange.low t x y) ∧
    (∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.ζ t x y = -(π^2+1)*u.φ t x y) := by
  intro u
  have h : fluct c u.n = Exchange.high := by
    funext t x y
    rw [fluct, show zonal c u.n t x = _ from density_mean c hL t x y]
    exact add_sub_cancel_left _ _
  refine ⟨⟨potential_smooth,low_smooth.add high_smooth,?_,?_⟩,h,?_,
    density_mean c hL,fun t _ x hx y => potential_lap t x y hx⟩
  · intro t ht x hx
    refine ⟨potential_period c hL t ht x hx,?_⟩
    intro y
    simp [u,Exchange.sample,Exchange.low,Exchange.high,hL]
  · intro t ht x hx y
    have hx' : x ∈ Icc (0:ℝ) 1 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl <;> simp
    have hl := low_zero t ht x hx y
    have hp : u.φ t x y = 0 := by
      change Exchange.low t x y * Real.cos y = 0
      rw [hl,zero_mul]
    refine ⟨hp,?_,?_⟩
    · exact add_eq_zero_iff_eq_neg.mpr (by rw [hl,high_zero t ht x hx y,neg_zero])
    · rw [show u.ζ t x y = -(π^2+1)*u.φ t x y from potential_lap t x y hx',hp,mul_zero]
  · rw [h]
    exact add_sub_cancel_right _ _

namespace ExchangeWork
open Exchange

lemma high_norm (c : Params) (hL : c.Ly = 2*π) : normSq c Exchange.high 0 = 1/4 := by
  have hz (x : ℝ) : zonal c (Exchange.high*Exchange.high) 0 x =
      Real.sin (2*π*x)^2 / 2 := by
    have hh (y : ℝ) : (Exchange.high*Exchange.high) 0 x y =
        Real.sin (2*π*x)^2 * Real.sin y^2 := by
      simp only [Pi.mul_apply, Exchange.high]
      ring
    simp_rw [zonal,hh,hL]
    rw [intervalIntegral.integral_const_mul,integral_sin_sq]
    simp only [Real.sin_zero,Real.sin_two_pi,zero_mul,sub_zero,zero_add]
    field_simp
  unfold normSq mean
  simp_rw [hz]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left
    (fun v => Real.sin v^2) (by positivity : 2*π ≠ 0), integral_sin_sq]
  simp only [mul_zero,mul_one,Real.sin_zero,Real.sin_two_pi,zero_mul,sub_zero,zero_add,smul_eq_mul]
  field_simp
  ring

lemma advect_low (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    jac potential low 0 x y = π/2 * Exchange.high 0 x y := by
  have hd : dx low 0 x y = Real.cos (π*x)*π :=
    (((hasDerivAt_id' x).const_mul π).sin.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one x hx)).trans (by ring)
  have hl : dy low 0 x y = 0 := (hasDerivAt_const y (Real.sin (π*x))).deriv
  have hp : dy potential 0 x y = Real.sin (π*x)*(-Real.sin y) :=
    ((Real.hasDerivAt_cos y).const_mul _).deriv
  rw [jac,hd,hl,hp,Exchange.high,mul_assoc 2 π x,Real.sin_two_mul]
  ring

end ExchangeWork

end Transport.Proofs
end
