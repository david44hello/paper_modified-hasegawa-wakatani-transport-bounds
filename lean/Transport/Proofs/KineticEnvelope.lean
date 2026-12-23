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

lemma price_scaled (c : Params) (ha : 0 < c.α) (k : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    price c (π/(√3*c.α)) k j ≤ 2/(3*(j:ℝ)^2-1)*kineticCost c := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hden : 0 < 3*(j:ℝ)^2-1 := by nlinarith only [hj']
  have hd := c.diff_pos
  have hπ := pi_pos
  have hs : 0 < spectrum j k := by unfold spectrum; positivity
  have hβ : 0 < π/(√3*c.α) := by positivity
  have he : (π/(√3*c.α))^2*c.α^2 = π^2/3 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    field_simp
  have hM : c.D*spectrum j k^2 ≤ M c (spectrum j k) :=
    le_add_of_nonneg_right (by positivity)
  rw [price,he]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hM (show 0 ≤ 4*(π/(√3*c.α)) by positivity))).trans ?_
  unfold kineticCost
  field_simp
  unfold spectrum
  linarith only [sq_nonneg (3*(j:ℝ)^2*π^2 - 2*π^2 - 3*k^2)]

end Kinetic

theorem kinetic_envelope (c : Params) (ha : 0 < c.α) (k : ℝ) (_hk : 0 < k) :
    let e := Weight.price c (π/(√3*c.α)) k
    e 1 ≤ Weight.kineticCost c ∧ ∀ j : ℕ, 2 ≤ j →
      e j / Weight.kineticCost c ≤ 2/(3*(j:ℝ)^2-1) ∧
      2/(3*(j:ℝ)^2-1) < 10/(1+9*(j:ℝ)^2) ∧ 10/(1+9*(j:ℝ)^2) < Weight.envelope j := by
  have hD := c.diff_pos
  have hC : 0 < kineticCost c := by unfold kineticCost; positivity
  have h1 := Kinetic.price_scaled c ha k 1 le_rfl
  norm_num at h1
  refine ⟨h1,fun j hj => ?_⟩
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨(div_le_iff₀ hC).mpr (Kinetic.price_scaled c ha k j (by omega)),?_,?_⟩
  · rw [div_lt_div_iff₀ (by nlinarith only [hj']) (by positivity)]
    nlinarith only [hj']
  · rw [Weight.envelope,ite_eq_right (by omega),div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (j:ℝ)]

end Transport.Proofs
end
