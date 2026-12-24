/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Correlation
import Transport.Proofs.LayerPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Transport.Proofs

variable {f g : Field} {c : Params} {T : ℝ}

lemma avg_const (a : ℝ) (hT : 0 < T) : avg (fun _ => a) T = a := by
  rw [avg, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ hT.ne']

lemma rms_scale (c : Params) (f : Field) (T a : ℝ) :
    rms c (a • f) T = |a| * rms c f T := by
  unfold rms
  rw [corr_scale, corr_comm, corr_scale, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

lemma abs_corr_le (c : Params) (hf : Regular f) (hg : Regular g) (ht : 0 < T) :
    |corr c f g T| ≤ rms c f T * rms c g T := by
  have h := corr_le c (hf.scale (-1)) hg ht
  rw [corr_scale, rms_scale c f, abs_neg, abs_one, one_mul] at h
  exact abs_le.mpr ⟨by linarith only [h], corr_le c hf hg ht⟩

def gradRms (c : Params) (f : Field) (T : ℝ) := √(avg (gradSq c f) T)

lemma gradRms_sq (c : Params) (f : Field) (ht : 0 < T) :
    gradRms c f T ^ 2 = avg (gradSq c f) T :=
  Real.sq_sqrt (avg_nonneg (gradSq_nonneg c f) ht)

lemma gradRms_xy (c : Params) (hf : smooth f) (ht : 0 < T) :
    gradRms c f T ^ 2 = rms c (dx f) T ^ 2 + rms c (dy f) T ^ 2 := by
  rw [gradRms_sq c f ht, rms_sq c _ ht,rms_sq c _ ht]
  exact avg_add (norm_cont hf.dx c) (norm_cont hf.dy c) ht

theorem corr_lap (hf : smooth f) (hg : smooth g) (pf : PeriodicY c f)
    (pg : PeriodicY c g) (h0 : WallZero (f*dx g)) (ht : 0 < T) :
    corr c f (lap g) T = -(corr c (dx f) (dx g) T + corr c (dy f) (dy g) T) := by
  unfold corr
  rw [← avg_add ((hf.dx.mul hg.dx).mean_cont c) ((hf.dy.mul hg.dy).mean_cont c) ht,
      avg,avg,← neg_div,← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  exact fun _ hx => green hf hg pf pg h0 hx.1.le

theorem abs_lap_le (hf : smooth f) (hg : smooth g) (pf : PeriodicY c f)
    (pg : PeriodicY c g) (h0 : WallZero (f*dx g)) (ht : 0 < T) :
    |corr c f (lap g) T| ≤ gradRms c f T * gradRms c g T := by
  rw [corr_lap hf hg pf pg h0 ht, abs_neg]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_corr_le c hf.dx.cont hg.dx.cont ht)
    (abs_corr_le c hf.dy.cont hg.dy.cont ht)).trans
  have hp : 0 ≤ gradRms c f T * gradRms c g T := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  apply le_of_sq_le_sq _ hp
  rw [mul_pow, gradRms_xy c hf ht, gradRms_xy c hg ht]
  linarith only [sq_nonneg (rms c (dx f) T * rms c (dy g) T - rms c (dy f) T * rms c (dx g) T)]

end Transport.Proofs
end
