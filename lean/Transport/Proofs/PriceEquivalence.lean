/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailAssembly
public import Transport.Proofs.KineticBound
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


/-- Exact minimum of the potential terms in the kinetic comparison. -/
theorem kinetic_price_minimum (c : Params) (β k : ℝ) (hβ : 0 < β) (j : ℕ) (hj : 1 ≤ j)
    (q φ : ℂ) :
    let a := β*Weight.M c (spectrum j k)
    let r := (↑(β*c.α) + Complex.I*(k:ℂ))*q
    let z := -r/(↑(2*a):ℂ)
    0 < a ∧
    a*‖φ‖^2 + realPair r φ =
      a*‖φ-z‖^2 - Weight.price c β k j*‖q‖^2 := by
  intro a r z
  have hM : 0 < Weight.M c (spectrum j k) := Kinetic.cost_pos c (by
    have h : 0 < (j:ℝ) := by exact_mod_cast hj
    unfold spectrum
    positivity)
  have ha : 0 < a := mul_pos hβ hM
  have e := tail_enstrophy_square a 1 1 r φ zero_lt_one ha
  have hz : φ-z = φ + (↑(1/(2*a)):ℂ)*r := by
    unfold z
    push_cast
    ring
  have hnorm : ‖r‖^2 = (β^2*c.α^2 + k^2)*‖q‖^2 := by
    rw [show r = (↑(β*c.α)+Complex.I*(k:ℂ))*q from rfl,norm_mul,mul_pow]
    congr 1
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  refine ⟨ha,?_⟩
  simp only [mul_one,one_mul,one_pow,hnorm] at e
  rw [hz,e,Weight.price]
  unfold a
  ring

/-- The Schur test in Appendix A.4 is equivalent to nonnegativity of
the original form on all finite sine polynomials. -/
theorem kinetic_schur_iff (c : Params) (β γ k : ℝ) (hβ : 0 < β) (p : ℝ → ℝ) :
    Weight.Dominates p γ (Weight.price c β k) ↔
      ∀ (N : ℕ) (q φ : ℕ → ℂ),
      0 ≤ (∑ i ∈ Finset.range N,
        (β*Weight.M c (spectrum (i+1) k)*‖φ i‖^2 +
          realPair ((↑(β*c.α)+Complex.I*(k:ℂ))*q i) (φ i))) +
        γ * ∫ x in (0:ℝ)..1, p x * ‖Weight.polynomial N q x‖^2 := by
  let a := fun i : ℕ => β*Weight.M c (spectrum (i+1) k)
  let r := fun (q : ℕ → ℂ) i => (↑(β*c.α)+Complex.I*(k:ℂ))*q i
  let z := fun (q : ℕ → ℂ) i => -r q i / (↑(2*a i):ℂ)
  have he (N : ℕ) (q φ : ℕ → ℂ) :
      (∑ i ∈ Finset.range N, (a i*‖φ i‖^2 + realPair (r q i) (φ i))) =
        (∑ i ∈ Finset.range N, a i*‖φ i-z q i‖^2) -
        ∑ i ∈ Finset.range N, Weight.price c β k (i+1)*‖q i‖^2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (kinetic_price_minimum c β k hβ (i+1) (by omega) (q i) (φ i)).2
  constructor
  · intro h N q φ
    rw [he,sub_add_eq_add_sub]
    exact sub_nonneg.mpr (le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun i _ => mul_nonneg
        (kinetic_price_minimum c β k hβ (i+1) (by omega) (q i) (φ i)).1.le (sq_nonneg _))
      (h N q))
  · intro h N q
    specialize h N q (z q)
    rw [he,sub_add_eq_add_sub] at h
    simpa using sub_nonneg.mp h

end Transport.Proofs
end
