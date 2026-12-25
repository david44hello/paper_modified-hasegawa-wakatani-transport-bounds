/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.EdgeNoSlip
public import Transport.Proofs.Decay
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

theorem energy_symbol (j : ℕ) (hj : 1 ≤ j) (k : ℝ) (hk : k ≠ 0) :
    let s := spectrum j k
    2*π^2 < 3*√3*π^2/2 ∧ 3*√3*π^2/2 ≤ s*√s/|k| := by
  intro s
  have hp := pi_pos
  have h0 : 0 < k^2 := sq_pos_of_ne_zero hk
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  let a := ((j:ℝ)*π)^2
  have ha : π^2 ≤ a := pow_le_pow_left₀ hp.le (le_mul_of_one_le_left hp.le hj') _
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : 0 < s := by unfold s spectrum; positivity
  constructor
  · have hlt : 4 < 3*√3 := by nlinarith only [h3,Real.sqrt_nonneg 3]
    linarith only [mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hp)]
  · rw [le_div_iff₀ (abs_pos.mpr hk)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,div_pow,mul_pow,mul_pow,h3,sq_abs,mul_pow,Real.sq_sqrt h.le]
    have he : 4*s^3-27*a^2*k^2 = (2*k^2-a)^2*(k^2+4*a) := by
      change 4*(a+k^2)^3-27*a^2*k^2 = _
      ring
    have ha' : 0 ≤ a := (sq_nonneg π).trans ha
    linarith only [he,mul_nonneg (sq_nonneg (2*k^2-a))
      (show 0 ≤ k^2+4*a by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg π) ha 2) h0.le]

namespace Walls
variable {c : Params} {u : Fields} {t : ℝ}

lemma flux_relaxed (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    |flux c u t| ≤ 1/(2*π^2)*√(gradSq c u.n t)*√(normSq c u.ζ t) ∧
    c.G*|flux c u t| ≤ c.G/(4*π^2)*(gradSq c u.n t+normSq c u.ζ t) := by
  have hh : 2/(5*π^2) ≤ 1/(2*π^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg π]
  have hf := (flux_pointwise hu ht).trans
    (mul_le_mul_of_nonneg_right hh (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [← mul_assoc] at hf
  refine ⟨hf,(mul_le_mul_of_nonneg_left hf c.drop_pos.le).trans ?_⟩
  have h := sq_nonneg (√(gradSq c u.n t)-√(normSq c u.ζ t))
  rw [sub_sq,Real.sq_sqrt (gradSq_nonneg _ _ _),Real.sq_sqrt (normSq_nonneg _ _ _)] at h
  have hg := c.drop_pos
  field_simp
  linarith only [h]

end Walls

theorem energy_envelope (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hG : c.G < 4*π^2*c.D) (t : ℝ) (ht : 0 ≤ t) :
    let γ := 2*c.D*π^2*(1-c.G/c.D/(4*π^2))
    0 < γ ∧
    |flux c u t| ≤ 1/(2*π^2)*√(gradSq c u.n t)*√(normSq c u.ζ t) ∧
    c.G*|flux c u t| ≤ c.G/(4*π^2)*(gradSq c u.n t+normSq c u.ζ t) ∧
    (0 < t → deriv (energy c u) t ≤ -γ*energy c u t) ∧
    energy c u t ≤ energy c u 0 * Real.exp (-γ*t) := by
  intro γ
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hw : 0 < γ := by
    apply mul_pos (by positivity)
    rw [sub_pos,div_lt_one (by positivity),div_lt_iff₀ hd]
    exact hG
  let H (t : ℝ) := c.G*flux c u t - c.D*gradSq c u.n t - c.μ*normSq c u.ζ t -
    c.α*normSq c (Lifted.w c u) t
  have h1 : ∀ s > 0, HasDerivAt (energy c u) (H s) s := perturbation_rate c u hu
  have h2 (s : ℝ) (hs : 0 < s) : H s + γ*energy c u s ≤ 0 := by
    have hgap : 0 < c.D-c.G/(4*π^2) := by
      rw [sub_pos,div_lt_iff₀' (by positivity)]
      exact hG
    have hγ : γ = (c.D-c.G/(4*π^2))*(2*π^2) := by unfold γ; field_simp
    have hh := mul_le_mul_of_nonneg_left (energy_coercive hu hs.le) hgap.le
    unfold H
    rw [he,hγ]
    linarith only [hh,(Walls.flux_relaxed hu hs.le).2,
      mul_le_mul_of_nonneg_left (le_abs_self (flux c u s)) hg.le,
      mul_nonneg c.coupling_nonneg (normSq_nonneg c (Lifted.w c u) s)]
  obtain ⟨hf,hg'⟩ := Walls.flux_relaxed hu ht
  refine ⟨hw,hf,hg',?_,exponential_of_rate (energy_cont hu) h1 h2 t ht⟩
  intro h
  rw [(h1 _ h).deriv]
  linarith only [h2 t h]

end Transport.Proofs
end
