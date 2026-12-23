/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Green
public import Transport.Proofs.Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport

namespace Proofs

variable {c : Params} {t : ℝ} {f g h : Field} {u : Fields} {wall : Wall}

theorem poincare_x (hf : smooth f) (h0 : WallZero f) (c : Params) (ht : 0 ≤ t) :
    π^2 * normSq c f t ≤ normSq c (dx f) t := by
  have step (g : Field) (hg : smooth g) :
      Integrable (fun y => ∫ x in (0:ℝ)..1, g t x y) (volume.restrict (Icc 0 c.Ly)) := by
    have h := hg.integrable c ht
    rw [Measure.volume_eq_prod, cell, IntegrableOn, ← Measure.prod_restrict] at h
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact h.integral_prod_right
  have h1 := step _ (hf.mul hf)
  have h2 := step _ (hf.dx.mul hf.dx)
  unfold normSq
  rw [(hf.mul hf).mean_rev c ht, (hf.dx.mul hf.dx).mean_rev c ht, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ c.period_pos.le
  rw [intervalIntegral.integral_of_le c.period_pos.le,
    intervalIntegral.integral_of_le c.period_pos.le, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  apply integral_mono (h1.const_mul _) h2
  intro y
  have hb := radial_both zero_lt_one (f := fun x => f t x y) (g := fun x => dx f t x y)
    (fun _ hx => hf.hasDx ht hx y) (hf.dx.radial ht y)
    (h0 t ht 0 (by simp) y) (h0 t ht 1 (by simp) y)
  simp only [Pi.mul_apply,← sq, sub_zero,one_pow] at hb ⊢
  have hp := Real.pi_pos
  field_simp at hb ⊢
  linarith

theorem poincare (hf : smooth f) (h0 : WallZero f) (c : Params) (ht : 0 ≤ t) :
    π^2 * normSq c f t ≤ gradSq c f t := by
  exact (poincare_x hf h0 c ht).trans (le_add_of_nonneg_right (normSq_nonneg _ _ _))

theorem grad_cs (hf : smooth f) (h0 : WallZero f) (hp : PeriodicY c f) (ht : 0 ≤ t) :
    gradSq c f t ^ 2 ≤ normSq c f t * normSq c (lap f) t := by
  have h := mean_cs hf hf.lap c ht
  rwa [green_self hf hp h0 ht, neg_sq] at h

theorem poincare_lap (hf : smooth f) (h0 : WallZero f) (hp : PeriodicY c f) (ht : 0 ≤ t) :
    π^2 * gradSq c f t ≤ normSq c (lap f) t := by
  rcases (gradSq_nonneg c f t).eq_or_lt with h|h
  · rw [← h, mul_zero]; exact normSq_nonneg _ _ _
  apply le_of_mul_le_mul_left _ h
  calc
    _ = π^2 * gradSq c f t ^ 2 := by ring
    _ ≤ π^2 * (normSq c f t * normSq c (lap f) t) :=
      mul_le_mul_of_nonneg_left (grad_cs hf h0 hp ht) (sq_nonneg _)
    _ = π^2 * normSq c f t * normSq c (lap f) t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (poincare hf h0 c ht) (normSq_nonneg _ _ _)

private lemma flux_algebra (A B N H V Z P F : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (_hn : 0 ≤ N) (hv : 0 ≤ V) (hz : 0 ≤ Z) (_hp : 0 ≤ P)
    (h1 : F^2 ≤ N*B) (h2 : F^2 ≤ H*A)
    (h3 : π^2*N + H ≤ V) (h4 : π^2*A + B ≤ P) (h5 : P^2 ≤ A*Z) :
    F^2 ≤ (2/(5*π^2))^2 * V * Z := by
  have hπ := Real.pi_pos
  rcases ha.eq_or_lt with heq|ha'
  · rw [← heq, mul_zero] at h2
    exact h2.trans (by positivity)
  rcases hb.eq_or_lt with heq|hb'
  · rw [← heq, mul_zero] at h1
    exact h1.trans (by positivity)
  have h6 : F^2 * (π^2*A+B) ≤ V*B*A := by
    nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ π^2*A by positivity),
      mul_le_mul_of_nonneg_right h2 hb,
      mul_le_mul_of_nonneg_right h3 (show 0 ≤ B*A by positivity)]
  have h7 : (π^2*A+B)^2 ≤ A*Z :=
    (pow_le_pow_left₀ (by positivity) h4 2).trans h5
  have h8 : 25*π^4*A^2*B ≤ 4*(π^2*A+B)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (π^2*A-2*B)) (show 0 ≤ 4*π^2*A+B by positivity),
      show 0 ≤ π^4*A^2*B by positivity]
  have h9 := mul_le_mul h6 h7 (sq_nonneg _) (by positivity)
  have h10 := (mul_le_mul_of_nonneg_left h8 (sq_nonneg F)).trans (show
    F^2*(4*(π^2*A+B)^3) ≤ 4*(V*B*A*(A*Z)) by linarith only [h9])
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < A^2*B by positivity)
  linarith only [h10]

/-- Combine the two representations of the flux before estimating the
two gradient moments. This avoids a Fourier expansion of the channel fields. -/
theorem flux_pointwise (hu : Solution c u wall) (ht : 0 ≤ t) :
    |flux c u t| ≤ 2/(5*π^2) * (√(gradSq c u.n t) * √(normSq c u.ζ t)) := by
  have hφ := hu.potential_smooth
  have hn := hu.density_smooth
  have hv := gradSq_nonneg c u.n t
  have hz := normSq_nonneg c u.ζ t
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hv,Real.sq_sqrt hz,← mul_assoc]
  refine flux_algebra (normSq c u.φ t) (normSq c (dy u.φ) t) (normSq c u.n t)
    (normSq c (dy u.n) t) _ _ (gradSq c u.φ t) _
    (normSq_nonneg _ _ _) (normSq_nonneg _ _ _) (normSq_nonneg _ _ _) hv hz
    (gradSq_nonneg _ _ _) ?_ ?_ ?_ ?_ (grad_cs hφ hu.zeroφ hu.periodicφ ht)
  · rw [flux,mean_neg,neg_sq]
    exact mean_cs hn hφ.dy c ht
  · have he := parts_y hn hφ hu.periodicN hu.periodicφ ht
    rw [flux,mean_neg,← eq_neg_of_add_eq_zero_left he]
    exact mean_cs hn.dy hφ c ht
  · exact add_le_add_left (poincare_x hn hu.zeroN c ht) _
  · exact add_le_add_left (poincare_x hφ hu.zeroφ c ht) _

theorem moments_pointwise (hu : Solution c u wall) (ht : 0 ≤ t) :
    √(normSq c u.n t) * √(normSq c u.φ t) ≤
      1/π^3 * (√(gradSq c u.n t) * √(normSq c u.ζ t)) := by
  have hn := poincare hu.density_smooth hu.zeroN c ht
  have hφ : π^4*normSq c u.φ t ≤ normSq c u.ζ t := by
    calc
      _ = π^2*(π^2*normSq c u.φ t) := by ring
      _ ≤ π^2*gradSq c u.φ t := mul_le_mul_of_nonneg_left
        (poincare hu.potential_smooth hu.zeroφ c ht) (sq_nonneg _)
      _ ≤ _ := poincare_lap hu.potential_smooth hu.zeroφ hu.periodicφ ht
  have hv := gradSq_nonneg c u.n t
  have hz := normSq_nonneg c u.ζ t
  have hp := Real.pi_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (normSq_nonneg _ _ _), Real.sq_sqrt (normSq_nonneg _ _ _),
    mul_pow,mul_pow,Real.sq_sqrt hv,Real.sq_sqrt hz]
  field_simp
  linarith only [mul_le_mul hn hφ (mul_nonneg (by positivity) (normSq_nonneg _ _ _)) hv]

end Proofs
end Transport
