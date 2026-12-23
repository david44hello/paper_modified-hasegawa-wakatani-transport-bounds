/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralThreshold
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Proofs
namespace Stability
open Neutral

variable {c : Params} {r s t k R h : ℝ} {j m : ℕ}

def scale (c : Params) (R : ℝ) := √(R*c.D*c.D)

lemma scale_pos (c : Params) (hR : 0 < R) : 0 < scale c R := by
  have hD := c.diff_pos
  unfold scale
  positivity

lemma family_alpha (he : c.μ = c.D) (hR : 0 < R) :
    (atRatio c R).α = R*c.D := by simp [atRatio,max_eq_left hR.le,he]

lemma family_ratio (c : Params) (hR : 0 < R) : (atRatio c R).R = R := by
  simp [Params.R,atRatio,max_eq_left hR.le,mul_div_cancel_right₀ _ c.visc_pos.ne']

lemma lead_pos (hs : 0 < s) (hk : 0 < k) : 0 < lead s k := by unfold lead; positivity

lemma lead_nonneg (c : Params) : allModes c (fun s k => 0 ≤ lead s k) :=
  fun _ _ hj hm => (lead_pos (Near.spectral_pos hj _) (Near.wave_pos c hm)).le

lemma coupled_nonneg (c : Params) (r : ℝ) : allModes c (fun s k => 0 ≤ coupled r s k) :=
  fun j m hj hm => mul_nonneg (lead_nonneg c j m hj hm) (sqrt_nonneg _)

lemma lead_lower (c : Params) : 0 < threshold c lead := by
  refine (sq_pos_of_pos (Near.wave_pos c le_rfl)).trans_le (threshold_lower ?_)
  intro j m hj hm
  have hL := c.period_pos
  refine le_trans ?_ (lead_floor (Near.wave_pos c hm) (le_add_of_nonneg_left (sq_nonneg _)))
  unfold wave
  gcongr

lemma lin_normalized (he : c.μ = c.D) (hR : 0 < R) (s k : ℝ) :
    modeLinear (atRatio c R) s k / scale c R =
      (1+s+2*s^2/R)*√(1+s+s^2/R)/k := by
  rw [modeLinear,family_ratio c hR,family_alpha he hR]
  change scale c R * _ * _ / k / scale c R = _
  rw [mul_assoc,div_right_comm,mul_div_cancel_left₀ _ (scale_pos c hR).ne']

lemma nl_normalized (he : c.μ = c.D) (hR : 0 < R) (hs : 0 < s) (r k : ℝ) :
    modeNL (atRatio c R) r s k / scale c R =
      coupled r s k * √(1+(s^2/(1+s))/R) := by
  have hpow : (1+s)^((3:ℝ)/2) = (1+s)*√(1+s) := by
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [modeNL,family_ratio c hR,family_alpha he hR,hpow,div_mul_eq_div_div,coupled,lead]
  have hscale := scale_pos c hR
  change scale c R * _ / _ * _ * _ / scale c R = _
  simp only [div_eq_mul_inv]
  field_simp

lemma lin_lower (he : c.μ = c.D) (hR : 0 < R) (hs : 0 < s) (hk : 0 < k) :
    lead s k ≤ modeLinear (atRatio c R) s k / scale c R := by
  rw [lin_normalized he hR,lead]
  exact div_le_div_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right (by positivity))
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))) (sqrt_nonneg _) (by positivity)) hk.le

lemma nl_lower (he : c.μ = c.D) (hR : 0 < R) (hs : 0 < s) (hk : 0 < k) (r : ℝ) :
    coupled r s k ≤ modeNL (atRatio c R) r s k / scale c R := by
  rw [nl_normalized he hR hs]
  apply le_mul_of_one_le_right (mul_nonneg (lead_pos hs hk).le (sqrt_nonneg _))
  exact Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right (by positivity))

lemma lin_limit (he : c.μ = c.D) (s k : ℝ) :
    Tendsto (fun R => modeLinear (atRatio c R) s k / scale c R) atTop (𝓝 (lead s k)) := by
  have hz (B : ℝ) : Tendsto (fun R : ℝ => B/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (((hz (2*s^2)).const_add (1+s)).mul ((hz (s^2)).const_add (1+s)).sqrt).div_const k
  simp only [add_zero] at h
  exact h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun R hR => (lin_normalized he hR s k).symm)

lemma nl_limit (he : c.μ = c.D) (hs : 0 < s) (r k : ℝ) :
    Tendsto (fun R => modeNL (atRatio c R) r s k / scale c R) atTop (𝓝 (coupled r s k)) := by
  have hz : Tendsto (fun R : ℝ => s^2/(1+s)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (hz.const_add 1).sqrt.const_mul (coupled r s k)
  rw [add_zero,Real.sqrt_one,mul_one] at h
  exact h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun R hR => (nl_normalized he hR hs r k).symm)

end Stability
end Transport.Proofs
