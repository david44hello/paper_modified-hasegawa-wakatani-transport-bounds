/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.KineticOptimum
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

lemma plain : Admissible (fun _ => 1) := by
  rw [show (fun _ : ℝ => (1:ℝ)) = cosine 0 by funext x; simp [cosine]]
  exact (weight_minima 0).1

lemma constant_test {D : ℕ → ℝ} {γ : ℝ} (h : ∀ j : ℕ, 1 ≤ j → D j ≤ γ) :
    Dominates (fun _ => 1) γ D := by
  intro N v
  simp only [one_mul,Weighted.norm_poly,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h (i+1) (by omega)) (sq_nonneg _)

lemma first_spectral (k : ℝ) (j : ℕ) (hj : 1 ≤ j) : π^2 + k^2 ≤ spectrum j k := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact add_le_add (pow_le_pow_left₀ pi_pos.le (le_mul_of_one_le_left pi_pos.le h) _) le_rfl

lemma thin_bound (c : Params) (ha : 0 < c.α) {w : ℝ} (hw : 0 < w) (k : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    thinPrice c (w/c.α) k j ≤ (w^2+k^2)/(4*w*(1+π^2+k^2)) := by
  have he : (w/c.α)^2*c.α^2 = w^2 := by field_simp
  rw [thinPrice,he,mul_assoc 4 _ c.α,div_mul_cancel₀ _ ha.ne']
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [add_assoc 1]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (first_spectral _ _ hj)) (by positivity)

lemma thin_equality (c : Params) (ha : 0 < c.α) (k : ℝ) :
    thinPrice c (√(1+π^2)/c.α) k 1 = 1/(4*√(1+π^2)) := by
  unfold thinPrice spectrum
  rw [div_pow,div_mul_cancel₀ _ (by positivity),Real.sq_sqrt (by positivity),Nat.cast_one,one_mul,
    mul_assoc 4 _ c.α,div_mul_cancel₀ _ ha.ne',← add_assoc 1]
  field_simp

end Kinetic
open Kinetic

theorem kinetic_attained (c : Params) (ha : 0 < c.α) :
    let u := √(1+π^2)
    ∀ k : ℝ, 0 < k →
      Weight.Dominates (fun _ => 1) (1/(4*u)) (Weight.thinPrice c (u/c.α) k) := by
  intro u k _
  apply constant_test
  intro j hj
  refine (thin_bound c ha (show 0 < u by unfold u; positivity) k j hj).trans_eq ?_
  unfold u
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem kinetic_short (c : Params) (ha : 0 < c.α) (hl : c.Ly = π / √(1+π^2)) :
    let u := √(1+π^2)
    1/(5*u) < 1/(4*u) ∧ ∀ m : ℕ, 1 ≤ m →
      Weight.Dominates (fun _ => 1) (1/(5*u)) (Weight.thinPrice c (2*u/c.α) (wave c m)) := by
  intro u
  have hu : 0 < u := by unfold u; positivity
  refine ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),fun m hm => ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 2*u ≤ wave c m := by
    rw [wave,hl,div_div_eq_mul_div]
    unfold u
    field_simp
    exact hm'
  have hd : (2*u)^2 ≤ wave c m ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
  apply constant_test
  intro j hj
  refine (thin_bound c ha (show 0 < 2*u by positivity) (wave c m) j hj).trans ?_
  have hs : u^2 = 1+π^2 := Real.sq_sqrt (by positivity)
  field_simp
  linarith only [hd,hs]

end Transport.Proofs
end
