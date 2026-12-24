/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Elliptic
public import Transport.Proofs.ChannelWall
public import Transport.Proofs.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set
namespace Transport.Proofs.Skew

variable {c : Params} {u : Fields} {T t : ℝ}

lemma q_norm (hu : Solution c u .stressFree) (ht : 0 < T) :
    rms c (Q c u) T = rms c (fluct c (u.pv c)) T := by
  unfold rms corr avg
  congr 2
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro r hr
  apply mean_congr
  intro x hx y
  simp only [Pi.mul_apply,Q,Pi.sub_apply,fluctuating_pv hu hr.1.le (Ioo_subset_Icc_self hx)]

lemma cost_eq (hu : Solution c u .stressFree) (ht : 0 < t) :
    work c u 1 t = -c.α * normSq c (W c u) t := by
  let f := u.φ-u.n
  have hf : smooth f := hu.potential_smooth.sub hu.density_smooth
  have hW (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
      fluct c f t x y = W c u t x y :=
    fluct_sub_eq c hu.potential_smooth.cont hu.density_smooth.cont ht.le hx y
  have hf' : mean c (f * force c u) t = c.α * mean c (f * fluct c f) t := by
    rw [← mean_smul]
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul,force_eq hu ht hx,f]
    ring
  have hn : mean c (fluct c f * fluct c f) t = normSq c (W c u) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,hW x (Ioo_subset_Icc_self hx) y]
  rw [projected_mean c hf.cont hf.cont ht.le,hn] at hf'
  unfold f at hf'
  rw [sub_mul, mean_sub (hu.potential_smooth.mul (force_smooth hu))
    (hu.density_smooth.mul (force_smooth hu)) c ht.le] at hf'
  unfold work
  linarith only [hf']

lemma joint_cost (hu : Solution c u .stressFree) (ht : 0 < T) :
    c.α*rms c (W c u) T ^ 2 + c.D*gradRms c u.n T ^ 2 ≤
      c.G*avg (flux c u) T + weighted c u 1 0/T := by
  have hw : avg (work c u 1) T = -c.α * corr c (W c u) (W c u) T := by
    unfold corr
    rw [← avg_mul]
    unfold avg
    congr 1
    exact intervalIntegral.integral_congr_Ioo_of_le ht.le (fun _ hr => cost_eq hu hr.1)
  have hb := averaged_balance hu 1 ht
  rw [hw,sub_div] at hb
  rw [rms_sq _ _ ht,gradRms_sq _ _ ht]
  linarith only [hb, mul_nonneg c.visc_pos.le (avg_nonneg (normSq_nonneg c u.ζ) ht),
    div_nonneg (weighted_nonneg c u 1 T) ht.le]

lemma q_ceiling (hu : Solution c u .stressFree) (ht : 0 < T) :
    rms c (Q c u) T ≤ c.G/2 + c.d*gradRms c u.n T +
        √(normSq c (u.pv c) 0/T/c.μ)/c.κ := by
  obtain ⟨x,hx,hb,hq⟩ := Clip.window_clip hu ht
  have hm := c.visc_pos
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  let a := |c.μ-c.D| * gradRms c u.n T / c.μ
  have ha : 0 ≤ a := by unfold a gradRms; positivity
  have hX : x ≤ a + √(normSq c (u.pv c) 0/T/c.μ) := by
    rw [← sub_le_iff_le_add']
    by_cases h : x ≤ a
    · exact (sub_nonpos.mpr h).trans (sqrt_nonneg _)
    apply Real.le_sqrt_of_sq_le
    have hd : x * (x-a) ≤ normSq c (u.pv c) 0/T/c.μ := by
      rw [le_div_iff₀ hm]
      unfold a
      rw [show x*(x-|c.μ-c.D| * gradRms c u.n T/c.μ)*c.μ =
        c.μ*x^2-|c.μ-c.D| * gradRms c u.n T*x by field_simp]
      linarith only [hb]
    linarith only [hd,mul_nonneg ha (sub_nonneg.mpr (le_of_not_ge h))]
  rw [q_norm hu ht]
  apply hq.trans
  apply (add_le_add_right (div_le_div_of_nonneg_right hX hk.le) (c.G/2)).trans_eq
  unfold a Params.d
  ring

end Transport.Proofs.Skew
end
