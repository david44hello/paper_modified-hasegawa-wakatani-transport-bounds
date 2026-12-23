/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Coefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real
namespace Transport.Proofs

private lemma power_correction (c : Params) :
    c.b ^ ((4:ℝ)/3) / (c.D*c.G) =
    mismatchConstant * c.R ^ ((1:ℝ)/6) * c.d ^ ((2:ℝ)/3) * (c.G/c.D) ^ ((2:ℝ)/3) := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hR : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  have hm := mismatch_nonneg c
  have hb := b_nonneg c
  have hgd := div_nonneg hg.le hd.le
  unfold mismatchConstant
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [div_pow, ← Real.rpow_mul_natCast hb, mul_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 32/(1215*π)),
    ← Real.rpow_mul_natCast hR, ← Real.rpow_mul_natCast hm, ← Real.rpow_mul_natCast hgd]
  norm_num only [Nat.cast_ofNat, show (4:ℝ)/3*3 = 4 by norm_num,
    show (1:ℝ)/3*3 = 1 by norm_num, show (2:ℝ)/3*3 = 2 by norm_num,
    show (1:ℝ)/6*3 = 1/2 by norm_num, Real.rpow_one, Real.rpow_ofNat,
    ← Real.sqrt_eq_rpow]
  rw [b_four]
  field_simp

private lemma correction_constant :
    layerConstant^4 = 32/405 := by
  unfold layerConstant
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private lemma linear_correction (c : Params) (ha : 0 < c.α) :
    c.b^2 / (2 * √c.a) / (c.D*c.G) =
    layerConstant^2 / (2 * √(3*π*wallConstant)) * c.R ^ ((3:ℝ)/16) * c.d *
      (c.G/c.D) ^ ((3:ℝ)/4) := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hr : 0 < c.R := div_pos ha c.visc_pos
  have hm := mismatch_nonneg c
  have hw := wall_pos
  have hgd := div_nonneg hg.le hd.le
  have hsa : 0 < c.a := by rw [a_eq]; exact mul_pos (scale_pos ha) (mul_pos hd hg)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, div_pow, ← pow_mul, b_four, mul_pow, Real.sq_sqrt hsa.le,
    mul_pow, mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul, correction_constant,
    mul_pow 2, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3*π*wallConstant),
    ← Real.rpow_mul_natCast hr.le, ← Real.rpow_mul_natCast hgd]
  rw [div_eq_iff (by positivity), div_eq_iff (by positivity), a_eq, scale]
  have hR : c.R ^ ((3:ℝ)/16 * (↑(2:ℕ):ℝ)) * c.R ^ ((1:ℝ)/8) = √c.R := by
    rw [← Real.rpow_add hr, Real.sqrt_eq_rpow]
    norm_num
  have hG : (c.G/c.D) ^ ((3:ℝ)/4 * (↑(2:ℕ):ℝ)) * √(c.G/c.D) = (c.G/c.D)^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (div_pos hg hd)]
    norm_num [Real.rpow_ofNat]
  calc
    _ = 32/(1215*π) * (c.D^3*c.G^3) *
        (c.R ^ ((3:ℝ)/16 * (↑(2:ℕ):ℝ)) * c.R ^ ((1:ℝ)/8)) * c.d^2 *
        ((c.G/c.D) ^ ((3:ℝ)/4 * (↑(2:ℕ):ℝ)) * √(c.G/c.D)) := by
      rw [hR, hG]
      field_simp
    _ = _ := by
      field_simp
      ring

lemma convert_flux (c : Params) (ha : 0 < c.α) :
    1 + c.fluxBound/(c.D*c.G) = c.generalBound := by
  rw [Params.fluxBound, add_div, ← min_div_div_right (mul_pos c.diff_pos c.drop_pos).le,
    linear_correction c ha, power_correction, a_eq, mul_div_cancel_right₀ _
      (mul_pos c.diff_pos c.drop_pos).ne', ← add_assoc]
  rfl

end Transport.Proofs
end
