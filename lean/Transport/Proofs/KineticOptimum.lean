/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.WeightedBounds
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

private lemma stationary {D a b : ℝ} (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) :
    let t := 2*a/(b+√(b^2+12*D*a))
    3*D*t^2 + b*t = a := by
  dsimp only
  have hs := Real.sq_sqrt (show 0 ≤ b^2+D*a*12 by positivity)
  field_simp
  linarith only [hs]

lemma at_pos (c : Params) : 0 < maximumAt c := by
  have hd := c.diff_pos
  have ha := c.coupling_nonneg
  unfold maximumAt
  dsimp only
  positivity

lemma cost_pos (c : Params) {s : ℝ} (hs : 0 < s) : 0 < M c s := by
  have hd := c.diff_pos
  have ha := c.coupling_nonneg
  unfold M
  positivity

lemma objective_pos (c : Params) {t : ℝ} (ht : 0 ≤ t) : 0 < M c (π^2+t) :=
  cost_pos c (by positivity)

/-- The tangent line at the maximizing frequency is known exactly. -/
lemma tangent (c : Params) (t : ℝ) :
    let a := maximumAt c
    2*a*M c (π^2+t) = M c (π^2+a)*(t+a) + 2*a*c.D*(t-a)^2 := by
  intro a
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have h : 3*c.D*a^2 + (2*c.D*π^2+c.α)*a = c.D*π^4+c.α*(1+π^2) :=
    stationary hD (by positivity) (by positivity)
  unfold M
  linear_combination (t-a) * h

lemma price_optimal (c : Params) (ha : 0 < c.α) (k : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    price c (√(maximumAt c)/c.α) k j ≤ c.α/2 * factor c (maximumAt c) := by
  let a := maximumAt c
  have hap : 0 < a := at_pos c
  have hD := c.diff_pos
  have hi : π^2+k^2 ≤ spectrum j k := by
    unfold spectrum
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact add_le_add (pow_le_pow_left₀ pi_pos.le (le_mul_of_one_le_left pi_pos.le hj') _) le_rfl
  have hm : M c (π^2+k^2) ≤ M c (spectrum j k) := by unfold M; gcongr
  have hs := (objective_pos c (sq_nonneg k)).trans_le hm
  have ht := objective_pos c hap.le
  have he : 2*a*M c (π^2+k^2) = M c (π^2+a)*(k^2+a) + 2*a*c.D*(k^2-a)^2 :=
    tangent c (k^2)
  change ((√a/c.α)^2*c.α^2+k^2)/(4*(√a/c.α)*M c (spectrum j k)) ≤
    c.α/2*(√a/M c (π^2+a))
  rw [div_pow,div_mul_cancel₀ _ (by positivity),Real.sq_sqrt hap.le]
  field_simp
  rw [Real.sq_sqrt hap.le]
  linarith only [he, mul_le_mul_of_nonneg_left hm hap.le,
    mul_nonneg (mul_nonneg hap.le hD.le) (sq_nonneg (k^2-a))]

end Kinetic
open Kinetic

theorem kinetic_maximum (c : Params) (_ha : 0 < c.α) :
    0 < Weight.maximumAt c ∧ ∀ t ≥ 0, t ≠ Weight.maximumAt c →
      Weight.factor c t < Weight.factor c (Weight.maximumAt c) := by
  let a := maximumAt c
  have hp : 0 < a := at_pos c
  refine ⟨hp,fun t ht hne => ?_⟩
  have hc := objective_pos c hp.le
  have hD := c.diff_pos
  have h₁ : 2*√a*√t ≤ t+a := by
    linarith only [sq_nonneg (√a-√t), Real.sq_sqrt hp.le, Real.sq_sqrt ht]
  have h₂ : M c (π^2+a)*(t+a) < 2*a*M c (π^2+t) := by
    rw [show 2*a*M c (π^2+t) = _ from tangent c t]
    exact lt_add_of_pos_right _ (by have : t-a ≠ 0 := sub_ne_zero.mpr hne; positivity)
  rw [factor,factor,div_lt_div_iff₀ (objective_pos c ht) hc]
  change √t * M c (π^2+a) < √a * M c (π^2+t)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*√a)
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,h₂,
    congrArg (fun u => u * M c (π^2+t)) (Real.sq_sqrt hp.le)]

end Transport.Proofs
end
