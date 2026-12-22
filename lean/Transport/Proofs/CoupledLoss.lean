/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ChannelWall
import Transport.Proofs.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Transport.Proofs.Coupled
variable {c : Params} {u : Fields} {T : ℝ}

def zUpper (c : Params) (u : Fields) (T : ℝ) :=
  c.G/2 + √(normSq c (u.pv c) 0 / T / c.μ)/c.κ + √((normSq c u.ζ 0/2)/T/c.α)

lemma zUpper_bound (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (ht : 0 < T) : rms c (fluct c u.ζ) T ≤ zUpper c u T := by
  obtain ⟨x,_,hx,hq⟩ := Clip.window_clip hu ht
  rw [he,sub_self,abs_zero,zero_mul,zero_mul,zero_add,← he] at hx
  have hx' : x ≤ √(normSq c (u.pv c) 0 / T / c.μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' c.visc_pos]
    exact hx
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  have hz := enstrophy_window hu ht
  have hpos := mul_nonneg c.visc_pos.le (sq_nonneg (gradRms c u.ζ T))
  have hq0 := rms_nonneg c (fluct c (u.pv c)) T
  have hm : rms c (fluct c u.ζ) T - rms c (fluct c (u.pv c)) T ≤
      √((normSq c u.ζ 0/2)/T/c.α) := by
    by_cases h : rms c (fluct c u.ζ) T ≤ rms c (fluct c (u.pv c)) T
    · exact (sub_nonpos.mpr h).trans (sqrt_nonneg _)
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' ha]
    linarith only [hz,hpos,mul_nonneg (mul_nonneg ha.le hq0) (sub_nonneg.mpr (le_of_not_ge h))]
  unfold zUpper
  linarith only [hq,hm,div_le_div_of_nonneg_right hx' hk.le]

lemma force_bound (hu : Solution c u .stressFree) (ht : 0 < T) :
    rms c (force c u) T ≤ √(c.α*(c.G*avg (flux c u) T+weighted c u 1 0/T)) := by
  have h := averaged_balance hu 1 ht
  simp only [one_pow,mul_one,one_mul,sub_div] at h
  have h0 := div_nonneg (weighted_nonneg c u 1 T) ht.le
  have h1 := mul_nonneg c.diff_pos.le (avg_nonneg (gradSq_nonneg c u.n) ht)
  have h2 := mul_nonneg c.visc_pos.le (avg_nonneg (normSq_nonneg c u.ζ) ht)
  have hb : -avg (work c u 1) T ≤ c.G*avg (flux c u) T + weighted c u 1 0/T := by
    linarith only [h,h0,h1,h2]
  apply Real.le_sqrt_of_sq_le
  rw [rms_sq c _ ht]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb c.coupling_nonneg)
  rw [mul_neg,← avg_mul, corr,avg,avg,← neg_div,← intervalIntegral.integral_neg]
  apply le_of_eq
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro t hT
  change normSq c (force c u) t = -(c.α * work c u 1 t)
  rw [projection hu hT.1, work]
  ring

lemma corr_force (hu : Solution c u .stressFree) (ht : 0 < T) :
    corr c u.ζ (force c u) T ≤ rms c (force c u) T * rms c (fluct c u.ζ) T := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have h := (hu.potential_smooth.sub hu.density_smooth).cont
  have hf := force_smooth hu
  rw [mul_comm]
  apply le_trans _ (corr_le c (fluct_regular hz.cont c) hf.cont ht)
  apply le_of_eq
  unfold corr avg
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro t ht'
  have aux (f : Field) : mean c (f * force c u) t =
      c.α * mean c (f * fluct c (u.φ - u.n)) t := by
    rw [← mean_smul]
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,force_eq hu ht'.1 hx]
    ring
  rw [aux,aux,projected_mean c hz.cont h ht'.1.le]

def pUpper (c : Params) (u : Fields) (T : ℝ) :=
  √((√(c.α*(c.G*avg (flux c u) T+weighted c u 1 0/T))*zUpper c u T +
    (normSq c u.ζ 0/2)/T)/c.μ)

lemma pUpper_bound (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (ht : 0 < T) : gradRms c u.ζ T ≤ pUpper c u T := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hw := (hz.mul (force_smooth hu)).mean_cont c
  have hd := (grad_cont hz c).const_mul c.μ
  have hl : ContinuousOn (fun t => mean c (u.ζ*force c u) t - c.μ * gradSq c u.ζ t) (Ici 0) :=
    hw.sub hd
  have hv : avg (fun t => 2 * (mean c (u.ζ*force c u) t - c.μ * gradSq c u.ζ t)) T =
      (normSq c u.ζ T - normSq c u.ζ 0)/T := by
    rw [avg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      ((norm_cont hz c).mono Icc_subset_Ici_self)
      (fun _ hx => enstrophy_rate hu hx.1) (time_int (hl.const_mul _) ht)]
  rw [avg_mul,avg_sub hw hd ht,avg_mul,sub_div] at hv
  have hh := (corr_force hu ht).trans (mul_le_mul (force_bound hu ht)
    (zUpper_bound hu he ha ht) (rms_nonneg _ _ _) (sqrt_nonneg _))
  unfold corr at hh
  apply Real.le_sqrt_of_sq_le
  rw [gradRms_sq c _ ht,le_div_iff₀' c.visc_pos,
    show (normSq c u.ζ 0/2)/T = normSq c u.ζ 0/T/2 by ring]
  linarith only [hh,hv,div_nonneg (normSq_nonneg c u.ζ T) ht.le]

end Transport.Proofs.Coupled
end
