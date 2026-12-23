/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Correlation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Transport.Proofs

variable {f g : Field} {T t : ℝ}

def center (c : Params) (f : Field) : Field := fun t x _ => zonal c f t x

lemma Regular.project (hf : Regular f) (c : Params) : Regular (fluct c f) := fluct_regular hf c
lemma Regular.center (hf : Regular f) (c : Params) : Regular (Transport.Proofs.center c f) :=
  zonal_regular hf c

lemma fluct_integral (c : Params) {x : ℝ} (hf : Continuous (f t x)) :
    (∫ y in (0:ℝ)..c.Ly, fluct c f t x y) = 0 := by
  have hp := c.period_pos
  unfold fluct
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, zonal, mul_div_cancel₀ _ hp.ne',
    sub_self]

lemma projected_mean (c : Params) (hf : Regular f) (hg : Regular g) (ht : 0 ≤ t) :
    mean c (f * fluct c g) t = mean c (fluct c f * fluct c g) t := by
  have hz : mean c (center c f * fluct c g) t = 0 := by
    unfold mean
    calc
      _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro x hx
        have hi := fluct_integral c (regular_slice hg ht (Ioo_subset_Icc_self hx))
        simp only [zonal, Pi.mul_apply, center, intervalIntegral.integral_const_mul,
          hi,mul_zero,zero_div]
      _ = 0 := by simp
  change _ = mean c ((f - center c f) * fluct c g) t
  rw [sub_mul, regular_sub (hf.prod (hg.project c)) ((hf.center c).prod (hg.project c)) c ht,
    hz, sub_zero]

lemma projected_corr (c : Params) (hf : Regular f) (hg : Regular g) (ht : 0 < T) :
    corr c f (fluct c g) T = corr c (fluct c f) (fluct c g) T := by
  unfold corr avg
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le ht.le
    (fun _ hx => projected_mean c hf hg hx.1.le)

lemma projected_le (c : Params) (hf : Regular f) (ht : 0 ≤ t) :
    normSq c (fluct c f) t ≤ normSq c f t := by
  have hz := normSq_nonneg c (f - fluct c f) t
  have hp := hf.project c
  unfold normSq at *
  rw [sub_mul,regular_sub (hf.prod (hf.diff hp)) (hp.prod (hf.diff hp)) c ht,
    mul_sub, regular_sub (hf.prod hf) (hf.prod hp) c ht, mul_sub,
    regular_sub (hp.prod hf) (hp.prod hp) c ht, mul_comm (fluct c f) f,
    projected_mean c hf hf ht] at hz
  linarith only [hz]

lemma fluct_sub_eq (c : Params) (hf : Regular f) (hg : Regular g) (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    fluct c (f-g) t x y = fluct c f t x y - fluct c g t x y := by
  have h1 := (regular_slice hf ht hx).intervalIntegrable (μ := volume) 0 c.Ly
  have h2 := (regular_slice hg ht hx).intervalIntegrable (μ := volume) 0 c.Ly
  simp only [fluct, zonal, Pi.sub_apply, intervalIntegral.integral_sub h1 h2]
  ring

end Transport.Proofs
end
