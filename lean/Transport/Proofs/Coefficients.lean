/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real
namespace Transport.Proofs

/-- Scale of the equal-diffusivity wall bound, also used at unequal diffusivities. -/
def scale (c : Params) : ℝ := wallConstant * c.R ^ ((1:ℝ)/8) * √(c.G/c.D)

lemma wall_pos : 0 < wallConstant := by unfold wallConstant; positivity

lemma mismatch_nonneg (c : Params) : 0 ≤ c.d := by
  have hm := c.visc_pos
  unfold Params.d Params.κ
  positivity

lemma scale_pos {c : Params} (ha : 0 < c.α) : 0 < scale c := by
  have hR : 0 < c.R := div_pos ha c.visc_pos
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hw := wall_pos
  unfold scale
  positivity

private lemma wall_four : wallConstant ^ 4 = 8/(1215*π) := by
  unfold wallConstant
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num [Real.rpow_neg_one]
  ring

private lemma layer_four : layerConstant ^ 4 = 32/405 := by
  unfold layerConstant
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private lemma eighth_four {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1:ℝ)/8)) ^ 4 = √x := by
  rw [← Real.rpow_mul_natCast hx, Real.sqrt_eq_rpow]
  norm_num

lemma scale_four (c : Params) :
    scale c ^ 4 = 8/(1215*π) * √c.R * (c.G/c.D)^2 := by
  have hR : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  have hgd := div_nonneg c.drop_pos.le c.diff_pos.le
  unfold scale
  rw [mul_pow, mul_pow, wall_four, eighth_four hR, show (4:ℕ) = 2*2 from rfl,
    pow_mul, Real.sq_sqrt hgd]

lemma a_eq (c : Params) : c.a = scale c * (c.D*c.G) := by
  have hg := c.drop_pos
  have hd := c.diff_pos
  have hp : c.G ^ ((3:ℝ)/2) = c.G*√c.G := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hg, Real.rpow_one,
      Real.sqrt_eq_rpow]
  unfold Params.a scale
  rw [hp, Real.sqrt_div hg.le]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hd.le]
  ring

lemma b_nonneg (c : Params) : 0 ≤ c.b := by
  have hR : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  have hd := c.diff_pos
  have hg := c.drop_pos
  unfold Params.b layerConstant
  positivity

lemma b_four (c : Params) :
    c.b^4 = 32/(1215*π) * c.D * √c.R * c.d^2 * c.G^5 := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hR : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  have hh : (√c.d)^4 = c.d^2 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (mismatch_nonneg c)]
  unfold Params.b
  simp only [mul_pow, hh, eighth_four hR, layer_four]
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 3*π),
      ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hg.le]
  norm_num [Real.rpow_neg_one, Real.rpow_ofNat]
  ring_nf
  simp

/-- Dimensionless form of the coefficient in the flux inequality. -/
lemma b_sq (c : Params) :
    c.b^2 = 2 * scale c ^ 2 * c.d * (c.D*c.G) * √(c.D*c.G) := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hm := mismatch_nonneg c
  apply (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp
  rw [← pow_mul, b_four, mul_pow, Real.sq_sqrt (mul_pos hd hg).le,
    mul_pow, mul_pow, mul_pow, ← pow_mul, scale_four]
  field_simp
  ring

end Transport.Proofs
end
