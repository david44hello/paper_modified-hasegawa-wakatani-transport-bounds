/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Spatial
import Mathlib.Algebra.QuadraticDiscriminant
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

theorem smooth.smul {f : Field} (hf : smooth f) (a : ℝ) : smooth (a • f) :=
  ContDiffOn.const_smul a hf

namespace Proofs

variable {c : Params} {t : ℝ} {f g h : Field} {u : Fields} {wall : Wall}

theorem mean_congr (c : Params) (h : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, f t x y = g t x y) :
    mean c f t = mean c g t := by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  simp only [zonal, show f t x = g t x from funext (h x hx)]

theorem mean_add (hf : smooth f) (hg : smooth g) (c : Params) (ht : 0 ≤ t) :
    mean c (f+g) t = mean c f t + mean c g t := by
  rw [(hf.add hg).mean_eq c ht, hf.mean_eq c ht, hg.mean_eq c ht,
    ← add_div, ← integral_add (hf.integrable c ht) (hg.integrable c ht)]
  rfl

theorem mean_sub (hf : smooth f) (hg : smooth g) (c : Params) (ht : 0 ≤ t) :
    mean c (f-g) t = mean c f t - mean c g t := by
  rw [(hf.sub hg).mean_eq c ht, hf.mean_eq c ht, hg.mean_eq c ht,
    ← sub_div, ← integral_sub (hf.integrable c ht) (hg.integrable c ht)]
  rfl

theorem mean_neg (c : Params) (f : Field) (t : ℝ) : mean c (-f) t = -mean c f t := by
  simp [mean,zonal,intervalIntegral.integral_neg,neg_div]

theorem mean_smul (c : Params) (a : ℝ) (f : Field) (t : ℝ) :
    mean c (a • f) t = a * mean c f t := by
  simp only [mean,zonal,Pi.smul_apply,smul_eq_mul, intervalIntegral.integral_const_mul,
    mul_div_assoc]

theorem mean_nonneg (c : Params) (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, 0 ≤ f t x y) :
    0 ≤ mean c f t := by
  apply intervalIntegral.integral_nonneg zero_le_one
  exact fun x hx => div_nonneg (intervalIntegral.integral_nonneg c.period_pos.le
    (fun y _ => h x hx y)) c.period_pos.le

theorem normSq_nonneg (c : Params) (f : Field) (t : ℝ) : 0 ≤ normSq c f t :=
  mean_nonneg c fun _ _ _ => mul_self_nonneg _

theorem gradSq_nonneg (c : Params) (f : Field) (t : ℝ) : 0 ≤ gradSq c f t :=
  add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)

theorem mean_cs (hf : smooth f) (hg : smooth g) (c : Params) (ht : 0 ≤ t) :
    (mean c (f*g) t)^2 ≤ normSq c f t * normSq c g t := by
  have h (a : ℝ) : 0 ≤ normSq c f t * (a*a) + (2 * mean c (f*g) t)*a + normSq c g t := by
    let q := (a*a) • (f*f) + (2*a) • (f*g) + g*g
    have hp : 0 ≤ mean c q t := by
      apply mean_nonneg
      intro x _ y
      simp only [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
      nlinarith only [sq_nonneg (a*f t x y + g t x y)]
    unfold q at hp
    rw [mean_add (((hf.mul hf).smul _).add ((hf.mul hg).smul _)) (hg.mul hg) c ht,
        mean_add ((hf.mul hf).smul _) ((hf.mul hg).smul _) c ht, mean_smul, mean_smul] at hp
    unfold normSq
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

theorem mean_dx_zero (hf : smooth f) (hf0 : WallZero f) (c : Params) (ht : 0 ≤ t) :
    mean c (dx f) t = 0 := by
  have h (y : ℝ) : (∫ x in (0:ℝ)..1, dx f t x y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hf.radial ht y)
      (fun x hx => (hf.hasDx ht (Ioo_subset_Icc_self hx) y).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)) ((hf.dx.radial ht y).intervalIntegrable_of_Icc zero_le_one)]
    rw [hf0 t ht 1 (by simp),hf0 t ht 0 (by simp),sub_zero]
  rw [hf.dx.mean_rev c ht]
  simp_rw [h]
  simp

theorem mean_dy_zero (hf : smooth f) (hfp : PeriodicY c f) (ht : 0 ≤ t) :
    mean c (dy f) t = 0 := by
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : zonal c (dy f) t x = 0 := by
    unfold zonal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf.hasDy ht hx y)
      ((hf.dy.around ht hx).intervalIntegrable 0 c.Ly)]
    simp [show f t x c.Ly = f t x 0 by simpa using hfp t ht x hx 0]
  calc
    _ = ∫ _ in (0:ℝ)..1, (0:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun x hx => h x (Ioo_subset_Icc_self hx))
    _ = 0 := by simp

end Proofs
end Transport
