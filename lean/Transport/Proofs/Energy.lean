/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Balances
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

public section
noncomputable section
open Real Filter
open scoped Topology
namespace Transport.Proofs

private lemma coef : 2/(5*π^2) ≤ 2/45 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_gt_three]

/-- Take the square root of the density multiplier to be min(1,R). -/
private lemma energy_weight {c : Params} (he : c.μ = c.D) (ha : 0 < c.α)
    (hl : lowDrive c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      r^2*c.G*(2/(5*π^2)) + (if r = 1 then 0 else c.α*(1+r^2)/π^3)
        ≤ (19/10)*c.D*r := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hR : 0 < c.R := div_pos ha c.visc_pos
  let r := min 1 c.R
  have hr : 0 < r := lt_min zero_lt_one hR
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrR : r ≤ c.R := min_le_right _ _
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hsmall : r^2 ≤ √c.R := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg r)]
  have hdrive : r*c.G ≤ 40*c.D := by
    have hx : r*(c.G/c.D) ≤ 40 := by
      have h := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (c.G/c.D))
      unfold lowDrive at hl
      nlinarith only [h,hl,Real.pi_lt_d2,sq_nonneg (r*(c.G/c.D)-40)]
    rw [← mul_div_assoc, div_le_iff₀ hd] at hx
    exact hx
  have hfirst : r^2*c.G*(2/(5*π^2)) ≤ 40*c.D*r*(2/45) := by
    apply mul_le_mul _ coef (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hdrive hr.le]
  have hsecond : (if r = 1 then 0 else c.α*(1+r^2)/π^3) ≤ 2*c.D*r/27 := by
    split_ifs with h
    · positivity
    · have eq : r = c.R := min_eq_right (le_of_not_ge fun hR' => h (min_eq_left hR'))
      have hh : c.α = c.D*r := by rw [eq, Params.R, he]; field_simp
      rw [mul_assoc (2:ℝ) c.D r, ← hh]
      have hp : 27 ≤ π^3 := by
        exact (by norm_num : (27:ℝ) ≤ 3^3).trans
          (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le 3)
      exact div_le_div₀ (by positivity)
        (by linarith [mul_le_mul_of_nonneg_left hr2 ha.le]) (by norm_num) hp
  refine ⟨r,hr,hr1,?_⟩
  linarith only [hfirst,hsecond,mul_pos hd hr]

theorem from_energy (c : Params) (F : ℝ → ℝ) (he : c.μ = c.D) (ha : 0 < c.α)
    (hl : lowDrive c) (h : EnergyData c F) : Tendsto (c.nu F) atTop (𝓝 1) := by
  obtain ⟨r,hr,hr1,hcoef⟩ := energy_weight he ha hl
  obtain ⟨E,_,hE⟩ := h r hr hr1
  have hd := c.diff_pos
  have hu : ∀ᶠ T in atTop, |F T| ≤ E/T/(c.D*r/10) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    obtain ⟨v,z,hv,hz,hf,hb⟩ := hE T hT
    rw [he, show (if r = 1 then (0:ℝ) else c.α*(1+r^2)/π^3*v*z) =
      (if r = 1 then 0 else c.α*(1+r^2)/π^3)*v*z by split <;> simp] at hb
    have hg := c.drop_pos
    have hm := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hv hz)
    have hgF := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf)
      (by positivity : 0 ≤ r^2*c.G)
    have hs := mul_nonneg hd.le (sq_nonneg (r*v-z))
    have hvz : |F T| ≤ v*z := by
      rw [mul_assoc] at hf
      exact hf.trans (mul_le_of_le_one_left (by positivity) (by linarith [coef]))
    apply hvz.trans
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs,hgF,hm,hb]
  have hzero : Tendsto (fun T : ℝ => E/T/(c.D*r/10)) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun T : ℝ => E/T) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id).div_const (c.D*r/10)
  have hf : Tendsto F atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hu hzero
  unfold Params.nu
  simpa using (hf.div_const (c.D*c.G)).const_add 1

end Transport.Proofs
end
