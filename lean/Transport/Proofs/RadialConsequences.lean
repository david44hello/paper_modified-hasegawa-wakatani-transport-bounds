/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialComparison
public import Transport.Proofs.WeightCertificates
public import Transport.Proofs.WeightEnvelope
public import Transport.Proofs.CosineWeights
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs

theorem radial_cosines :
    RadialL2.Comparison (Weight.cosine 1) (17/20) Weight.envelope ∧
    RadialL2.Comparison (Weight.cosine 8) (8283/10000) Weight.envelope := by
  exact ⟨RadialForm.envelope_test (weight_minima 1).1 weight_one,
    RadialForm.envelope_test (weight_minima 8).1 weight_eight⟩

theorem radial_prices (c : Params) (ha : 0 < c.α) (p : ℝ → ℝ)
    (hp : Weight.Admissible p) (f : ℝ) (hd : Weight.Dominates p f Weight.envelope)
    (k : ℕ) (hk : 1 ≤ k) :
    RadialL2.Comparison p (f * Weight.B c) (fun j => Weight.d c j k) := by
  have hB := (weight_maximum c ha).1
  have hnonneg (j : ℕ) (_ : 1 ≤ j) : 0 ≤ Weight.d c j k := by
    have := c.diff_pos
    unfold Weight.d Weight.H spectrum
    positivity
  apply RadialForm.comparison hp hnonneg
  intro N a
  calc
    _ ≤ ∑ i ∈ Finset.range N, Weight.B c * (Weight.envelope (i+1)*‖a i‖^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hB).mp
        (weight_envelope c ha (i+1) k (by omega) hk)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_comm f, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hd N a) hB.le

end Transport.Proofs
end
