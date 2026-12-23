/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Radial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.Proofs

private def halfShift (p s : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x + s*f (x+p/2)

variable {p : ℝ} {f g : ℝ → ℝ}

private lemma half_squares (hp : Function.Periodic f p) {s : ℝ} (hs : s^2 = 1) :
    Function.Periodic (fun x => halfShift p s f x ^ 2) (p/2) := by
  intro x
  dsimp only [halfShift]
  rw [show x+p/2+p/2 = x+p by ring, hp x, show f (x+p/2)+s*f x = s*(f x+s*f (x+p/2)) by
    linear_combination -f (x+p/2) * hs, mul_pow, hs, one_mul]

private lemma half_cont (p s : ℝ) (hf : Continuous f) : Continuous (halfShift p s f) := by
  unfold halfShift
  fun_prop

private lemma half_gap (hp : 0 < p) (pf : Function.Periodic f p) (pg : Function.Periodic g p)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hzero : (∫ x in (0:ℝ)..p, f x) = 0) {s : ℝ} (hs : s^2 = 1) :
    (∫ x in (0:ℝ)..p/2, halfShift p s f x ^ 2) ≤
      (p/2)^2/π^2 * (∫ x in (0:ℝ)..p/2, halfShift p s g x ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hmean : (∫ x in (0:ℝ)..p, halfShift p s f x) = 0 := by
    have htr : Continuous (fun x => s*f (x+p/2)) := by fun_prop
    unfold halfShift
    rw [intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (htr.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right, zero_add,
      add_comm p (p/2), pf.intervalIntegral_add_eq (p/2) 0, zero_add, hzero, mul_zero,add_zero]
  obtain ⟨a,_,ha⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (a := 0) (b := p) (μ := volume) (g := fun _ => 1)
    (half_cont p s hfc).continuousOn intervalIntegrable_const (fun _ _ => zero_le_one)
  simp only [mul_one, hmean, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ha
  have hfa : halfShift p s f a = 0 := (mul_eq_zero.mp ha.symm).resolve_right hp.ne'
  have hfb : halfShift p s f (a+p/2) = 0 := by
    have h := half_squares pf hs a
    dsimp only at h
    rw [hfa, zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact sq_eq_zero_iff.mp h
  have hd (x : ℝ) : HasDerivAt (halfShift p s f) (halfShift p s g x) x := by
    have he := (hf (x+p/2)).comp x ((hasDerivAt_id' x).add_const (p/2))
    simpa [halfShift,Function.comp_def] using! (hf x).add (he.const_mul s)
  have hh := radial_both (by linarith : a < a+p/2) (fun x _ => (hd x).hasDerivWithinAt)
    (half_cont p s hg).continuousOn hfa hfb
  rw [(half_squares pf hs).intervalIntegral_add_eq a 0,
    (half_squares pg hs).intervalIntegral_add_eq a 0, zero_add,add_sub_cancel_left] at hh
  exact hh

private lemma add_halves (_hp : 0 < p) (hf : Continuous f) :
    (∫ x in (0:ℝ)..p/2, halfShift p 1 f x ^ 2) +
    (∫ x in (0:ℝ)..p/2, halfShift p (-1) f x ^ 2) = 2 * ∫ x in (0:ℝ)..p, f x^2 := by
  have h1 : Continuous (fun x => halfShift p 1 f x ^ 2) := (half_cont _ _ hf).pow _
  have h2 : Continuous (fun x => halfShift p (-1) f x ^ 2) := (half_cont _ _ hf).pow _
  have hf2 : Continuous (fun x => f x ^ 2) := hf.pow _
  have htr : Continuous (fun x => f (x+p/2)^2) := by fun_prop
  rw [← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  simp_rw [show ∀ x, halfShift p 1 f x ^ 2 + halfShift p (-1) f x ^ 2 =
    2*(f x^2+f (x+p/2)^2) by intro; unfold halfShift; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hf2.intervalIntegrable _ _) (htr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (f := fun x => f x^2), zero_add,
    show p/2+p/2 = p by ring, intervalIntegral.integral_add_adjacent_intervals
      (hf2.intervalIntegrable _ _) (hf2.intervalIntegrable _ _)]

/-- The periodic zero-mean inequality follows from the two-ended inequality.
Both parts under half translation have a zero and their squares have half period. -/
theorem periodic_gap (hp : 0 < p) (pf : Function.Periodic f p) (pg : Function.Periodic g p)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hzero : (∫ x in (0:ℝ)..p, f x) = 0) :
    (2*π/p)^2 * (∫ x in (0:ℝ)..p, f x ^ 2) ≤ ∫ x in (0:ℝ)..p, g x ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h := add_le_add (half_gap hp pf pg hf hg hzero (s := 1) (by norm_num))
    (half_gap hp pf pg hf hg hzero (s := -1) (by norm_num))
  rw [add_halves hp hfc, ← mul_add, add_halves hp hg] at h
  have hπ := Real.pi_pos
  field_simp at h ⊢
  linarith only [h]

end Transport.Proofs
end
