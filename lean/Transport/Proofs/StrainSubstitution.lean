/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainWidth
public import Transport.Proofs.GrowthBranches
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



namespace StrainWidth

lemma quarter_sq {x : ℝ} (hx : 0 ≤ x) : (x^((1:ℝ)/4))^2 = √x := by
  rw [← Real.rpow_mul_natCast hx,Real.sqrt_eq_rpow]
  norm_num

lemma big_sq {g R : ℝ} (hr : 0 ≤ R) :
    (√(1/(3*π))/2*g*R^((1:ℝ)/4))^2 = g^2*√R/(12*π) := by
  rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity),quarter_sq hr]
  field_simp
  ring

lemma sqrt_four {x : ℝ} (hx : 0 ≤ x) : (√x)^4 = x^2 := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt hx]

lemma constant_eq : wallConstant = layerConstant * (2*√(3*π))^(-(1:ℝ)/2) := by
  have hw := wall_pos
  have hl := layer_pos
  apply (pow_left_inj₀ hw.le (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [Numerical.wall_pow,mul_pow,layer_power,← Real.rpow_mul_natCast (by positivity),
    show -(1:ℝ)/2*(↑(4:ℕ):ℝ) = -2 by norm_num,Real.rpow_neg (by positivity)]
  norm_num only [Real.rpow_ofNat,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3*π)]
  ring

end StrainWidth
open StrainWidth

theorem strain_substitution (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (Z P : ℝ) (hz : Z ∈ Icc (0:ℝ) (c.G^2/4))
    (hp : 0 ≤ P) (hP : c.D*P ≤ c.α*c.G^2/16) :
    let C := 1/(3*π)
    let m := √(2*C)*(Z*P)^((1:ℝ)/4)/c.D
    let M := √C/2*(c.G/c.D)*c.R^((1:ℝ)/4)
    m ≤ M ∧ layerConstant*√M = Growth.wall c ∧
    wallConstant = layerConstant * (2*√(3*π))^(-(1:ℝ)/2) := by
  intro C m M
  have hD := c.diff_pos
  have hG := c.drop_pos
  have hr : 0 < c.R := div_pos ha c.visc_pos
  have hC : 0 < C := by unfold C; positivity
  have hm : 0 ≤ m := by unfold m; have := hz.1; positivity
  have hM : 0 < M := by unfold M; positivity
  have h2 : M^2 = (c.G/c.D)^2*√c.R/(12*π) := big_sq hr.le
  have hl := layer_pos
  refine ⟨?_,?_,constant_eq⟩
  · apply (pow_le_pow_iff_left₀ hm hM.le (by decide : (4:ℕ) ≠ 0)).mp
    have h4 : m^4 = (2*C)^2 * (Z*P) / c.D^4 := by
      unfold m
      rw [div_pow,mul_pow,sqrt_four (by positivity),← Real.rpow_mul_natCast (mul_nonneg hz.1 hp)]
      norm_num
    rw [h4,show M^4 = (M^2)^2 by ring,h2,div_pow,mul_pow _ (√c.R),Real.sq_sqrt hr.le]
    have hZ := hz.2
    have hP' := (le_div_iff₀' hD).mpr hP
    refine le_trans (b := (2*C)^2*(c.G^2/4*(c.α*c.G^2/16/c.D))/c.D^4) (by gcongr) ?_
    unfold C
    rw [Params.R,he]
    field_simp
    norm_num
  · apply (pow_left_inj₀ (by positivity) (WallGrowth.wall_positive ha).le
      (by decide : (4:ℕ) ≠ 0)).mp
    change _ = scale c ^ 4
    rw [mul_pow,layer_power,sqrt_four hM.le,h2,scale_four]
    field_simp
    ring

theorem strain_threshold (c : Params) (ha : 0 < c.α) :
    let g := c.G/c.D
    let M := √(1/(3*π))/2*g*c.R^((1:ℝ)/4)
    (M < √40 ↔ lowDrive c) ∧
    (lowDrive c ↔ g*c.R^((1:ℝ)/4) < √(480*π)) ∧
    (lowDrive c → 1 < c.R → g < √(480*π)) ∧ √(480*π) < 4*π^2 := by
  intro g M
  have hr : 0 < c.R := div_pos ha c.visc_pos
  have hg : 0 < g := div_pos c.drop_pos c.diff_pos
  have hM : 0 < M := by unfold M; positivity
  have h2 : M^2 = g^2*√c.R/(12*π) := big_sq hr.le
  have he : lowDrive c ↔ g*c.R^((1:ℝ)/4) < √(480*π) := by
    rw [Real.lt_sqrt (by positivity),mul_pow,quarter_sq hr.le]
    rfl
  refine ⟨?_,he,?_,?_⟩
  · rw [Real.lt_sqrt hM.le,h2,div_lt_iff₀ (by positivity)]
    change _ ↔ g^2 * √c.R < 480*π
    constructor <;> intro h <;> linarith
  · intro h hl
    exact (le_mul_of_one_le_right hg.le (Real.one_le_rpow hl.le (by norm_num))).trans_lt (he.mp h)
  · rw [Real.sqrt_lt' (by positivity)]
    have ht : (31415/10000:ℝ)^3 ≤ π^3 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.pi_gt_d20]) 3
    linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le,Real.pi_pos]

end Transport.Proofs
end
