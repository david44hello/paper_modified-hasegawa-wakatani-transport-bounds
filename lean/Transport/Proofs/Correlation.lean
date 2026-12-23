/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Fluctuation
import Transport.Proofs.LayerPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Transport.Proofs

theorem Regular.prod {f g : Field} (hf : Regular f) (hg : Regular g) : Regular (f*g) :=
  ContinuousOn.mul hf hg

theorem Regular.scale {f : Field} (hf : Regular f) (r : ℝ) : Regular (r • f) :=
  ContinuousOn.const_smul hf r

theorem Regular.diff {f g : Field} (hf : Regular f) (hg : Regular g) : Regular (f-g) :=
  ContinuousOn.sub hf hg

def corr (c : Params) (f g : Field) (T : ℝ) := avg (mean c (f*g)) T
def rms (c : Params) (f : Field) (T : ℝ) := √(corr c f f T)

variable {c : Params} {T : ℝ} {f g v : Field}

lemma corr_comm (c : Params) (f g : Field) (T : ℝ) : corr c f g T = corr c g f T := by
  unfold corr
  rw [mul_comm f g]

lemma corr_sub (c : Params) (hf : Regular f) (hg : Regular g) (hv : Regular v) (ht : 0 < T) :
    corr c (f-g) v T = corr c f v T - corr c g v T := by
  unfold corr
  rw [sub_mul, ← avg_sub (regular_mean_cont (hf.prod hv) c) (regular_mean_cont (hg.prod hv) c) ht]
  unfold avg
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le ht.le
    (fun _ hx => regular_sub (hf.prod hv) (hg.prod hv) c hx.1.le)

lemma corr_scale (c : Params) (f g : Field) (a T : ℝ) :
    corr c (a • f) g T = a * corr c f g T := by
  unfold corr
  rw [smul_mul_assoc,← avg_mul]
  exact congrArg (fun h => avg h T) (funext fun t => mean_smul c a (f*g) t)

lemma corr_nonneg (c : Params) (f : Field) (hT : 0 < T) : 0 ≤ corr c f f T :=
  avg_nonneg (normSq_nonneg _ _) hT

lemma rms_nonneg (c : Params) (f : Field) (T : ℝ) : 0 ≤ rms c f T := sqrt_nonneg _

lemma rms_sq (c : Params) (f : Field) (ht : 0 < T) : rms c f T ^ 2 = corr c f f T :=
  Real.sq_sqrt (corr_nonneg c f ht)

lemma corr_le (c : Params) (hf : Regular f) (hg : Regular g) (ht : 0 < T) :
    corr c f g T ≤ rms c f T * rms c g T := by
  apply Layers.optimize_pair (corr_nonneg c f ht) (corr_nonneg c g ht)
  intro k
  have h := corr_nonneg c (k • f - g) ht
  have hk := hf.scale k
  rw [corr_sub c hk hg (hk.diff hg) ht, corr_comm c (k • f), corr_comm c g,
    corr_sub c hk hg hk ht, corr_sub c hk hg hg ht, corr_scale, corr_comm c g,
    corr_scale, corr_comm c f (k • f), corr_scale] at h
  linarith only [h]

lemma rms_triangle (c : Params) (hf : Regular f) (hg : Regular g) (ht : 0 < T) :
    rms c f T ≤ rms c (f-g) T + rms c g T := by
  have h := corr_le c (hf.diff hg) hf ht
  rw [corr_sub c hf hg hf ht] at h
  have h1 := rms_nonneg c f T
  rcases h1.eq_or_lt with hz|hp
  · rw [← hz]
    exact add_nonneg (rms_nonneg _ _ _) (rms_nonneg _ _ _)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,corr_le c hg hf ht,rms_sq c f ht]

end Transport.Proofs
end
