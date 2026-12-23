/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.LayerCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section
noncomputable section
open Set MeasureTheory Real
namespace Transport.Proofs.Layers

/-- A free multiplier permits integration in the other coordinates before
optimizing the Cauchy inequality. -/
theorem radial_pair {n g v w : ℝ → ℝ} {δ : ℝ} (h : layer δ)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt n (g x) (Icc 0 1) x)
    (hg : ContinuousOn g (Icc 0 1)) (hn0 : n 0 = 0) (hn1 : n 1 = 0)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt v (w x) (Icc 0 1) x)
    (hw : ContinuousOn w (Icc 0 1)) (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (G k : ℝ) :
    2*k * band δ (fun x => v x * (n x - bias G δ x)) ≤ 4*δ^2/π^2 *
      (k^2 * (∫ x in (0:ℝ)..1, w x^2) + (∫ x in (0:ℝ)..1, g x^2) +
         G^2*(1/(2*δ)-1) + G/δ * band δ g) := by
  have hc : ContinuousOn v (Icc 0 1) := fun x hx => (hv x hx).continuousWithinAt
  have hq : ContinuousOn n (Icc 0 1) := fun x hx => (hn x hx).continuousWithinAt
  have hb := bias_cont G δ
  have hcs : 2*k * band δ (fun x => v x * (n x - bias G δ x)) ≤
      k^2 * band δ (fun x => v x^2) + band δ (fun x => (n x - bias G δ x)^2) := by
    rw [← band_mul, ← band_mul, ← band_add h (by fun_prop) (by fun_prop)]
    apply band_mono h (by fun_prop) (by fun_prop)
    intro x _
    linarith only [sq_nonneg (k*v x - (n x - bias G δ x))]
  have hz := layer_norm 0 h hv hw hv0 hv1
  simp only [bias, zero_mul, sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, add_zero] at hz
  linarith only [hcs, mul_le_mul_of_nonneg_left hz (sq_nonneg k), layer_norm G h hn hg hn0 hn1]

/-- Deduce the norm inequality from the integrated family, including cases
where one of the energies vanishes. -/
theorem optimize_pair {Z H J : ℝ} (hz : 0 ≤ Z) (hh : 0 ≤ H)
    (h : ∀ k : ℝ, 2*k*J ≤ k^2*Z + H) : J ≤ √Z * √H := by
  by_cases he : Z = 0
  · rw [he, Real.sqrt_zero, zero_mul]
    by_contra! hp
    have hk := h ((H+1)/J)
    rw [he, mul_zero, zero_add, mul_assoc, div_mul_cancel₀ _ hp.ne'] at hk
    linarith
  · have hp : 0 < Z := lt_of_le_of_ne hz (Ne.symm he)
    have hk := h (J/Z)
    field_simp at hk
    apply Real.le_sqrt_of_sq_le _ |>.trans_eq (Real.sqrt_mul hz H)
    nlinarith

end Transport.Proofs.Layers
end
