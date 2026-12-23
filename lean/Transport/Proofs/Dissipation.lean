/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Modes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real Set
namespace Transport.Proofs

theorem orthogonal (ν α s : ℝ) (hs : 0 < s) (n φ : ℂ) :
    ν*s*‖n‖^2 + ν*s^2*‖φ‖^2 + α*‖n - φ‖^2 =
      ν*s/(1+s)*‖-(s:ℂ)*φ - n‖^2 + (α + ν*s^2/(1+s))*‖n - φ‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

theorem determinant_factor (ν α r s : ℝ) :
    dissDet ν α r s = (1-r)*ν*s*(1+r*s)*(ν*s^2+α*(1+s)) := by
  unfold dissDet
  ring

theorem determinant_threshold (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r s k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hk : 0 < k) :
    dissDet c.D c.α r s = k^2/4 * modeNL c r s k ^ 2 := by
  have hD := c.diff_pos
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have h : 1 - ((1 + (2*r-1)*s)/(1+s))^2 = 4*s*(1-r)*(1+r*s)/(1+s)^2 := by
    field_simp
    ring
  have ht : ((1+s)^((3:ℝ)/2))^2 = (1+s)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [determinant_factor, modeNL, h, Params.R, he, mul_pow, mul_pow, div_pow,
    mul_pow, ht, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

end Transport.Proofs
