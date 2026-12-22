/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallPair
public import Transport.Proofs.Centering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
noncomputable section
open Set Real
namespace Transport.Proofs.Layers

variable {c : Params} {u : Fields} {t δ T : ℝ}

lemma projected_mixed (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    4*normSq c (dx (dy u.φ)) t ≤ normSq c (fluct c u.ζ) t := by
  let Y := dy (dy u.φ)
  let Z := fluct c u.ζ
  have hp := hu.potential_smooth
  have hz : smooth u.ζ := hp.lap
  have hy : smooth Y := hp.dy.dy
  have hd : Regular Z := fluct_regular hz.cont c
  have aux (f : Field) : mean c (f*fluct c Y) t = mean c (f*Y) t := by
    apply mean_congr
    intro x hx y
    have h0 : zonal c Y t x = 0 := around_zero hp.dy hu.periodicφ.dy ht (Ioo_subset_Icc_self hx)
    simp only [Pi.mul_apply, fluct,h0,sub_zero]
  have he : mean c (u.ζ*Y) t = mean c (Z*Y) t := by
    rw [← aux u.ζ,projected_mean c hz.cont hy.cont ht,aux]
  have hm : mean c (u.ζ*Y) t = normSq c (dx (dy u.φ)) t + normSq c Y t := by
    change mean c ((dx (dx u.φ) + Y)*Y) t = _
    rw [add_mul,mean_add (hp.dx.dx.mul hy) (hy.mul hy) c ht]
    exact congrArg (· + normSq c Y t) (mixed_product hp hu.periodicφ hu.zeroφ ht)
  have hn := normSq_nonneg c (Z - (2:ℝ) • Y) t
  have hr : Regular Y := hy.cont
  have hv := hr.scale 2
  rw [normSq,sub_mul,regular_sub (hd.prod (hd.diff hv)) (hv.prod (hd.diff hv)) c ht,
    mul_sub,regular_sub (hd.prod hd) (hd.prod hv) c ht,
    mul_sub,regular_sub (hv.prod hd) (hv.prod hv) c ht,
    mul_comm ((2:ℝ) • Y) Z, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    mean_smul,mean_smul,mean_smul] at hn
  rw [he] at hm
  change 4*normSq c (dx (dy u.φ)) t ≤ normSq c Z t
  unfold normSq at hm ⊢
  linarith only [hn,hm]

lemma projected_pair (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 ≤ t) (k : ℝ) :
    2*k*wallWork c u δ t ≤ 2*c.G*δ/π^2 *
      (k^2 * normSq c (fluct c u.ζ) t + radialCost c u δ t) := by
  have hd := h.1
  have hg := c.drop_pos
  have hb := pointwise hu h ht (-2*k)
  have hf := mul_le_mul_of_nonneg_left (projected_mixed hu ht) (sq_nonneg k)
  rw [show 2*k*wallWork c u δ t =
      (c.G/(2*δ))*(2*(-2*k)*walls c δ (u.n*dy u.φ) t) by unfold wallWork; ring]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c.G/(2*δ))).trans
  rw [← mul_assoc, show c.G/(2*δ)*(4*δ^2/π^2) = 2*c.G*δ/π^2 by field_simp; norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hf]

lemma projected_work (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 < T) :
    avg (wallWork c u δ) T ≤ c.D*avg (radialCost c u δ) T +
      (c.G^2*δ^2/(π^4*c.D))*avg (normSq c (fluct c u.ζ)) T := by
  have hd := h.1
  have hg := c.drop_pos
  have hv := c.diff_pos
  let k := c.G*δ/(π^2*c.D)
  have hk : 0 < k := by unfold k; positivity
  have hz := fluct_norm_cont (f := u.ζ) hu.potential_smooth.lap c
  have hh := cost_continuous hu h
  rw [← avg_mul c.D, ← avg_mul (c.G^2*δ^2/(π^4*c.D)),
    ← avg_add (hh.const_mul _) (hz.const_mul _) ht]
  apply avg_mono (work_continuous hu h) ((hh.const_mul _).add (hz.const_mul _)) _ ht
  intro r hr
  have hx := projected_pair hu h hr.le k
  rw [show 2*c.G*δ/π^2 = 2*k*c.D by unfold k; field_simp] at hx
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*k)
  rw [show c.G^2*δ^2/(π^4*c.D) = k^2*c.D by unfold k; field_simp]
  rw [Pi.add_apply]
  linarith only [hx]

end Transport.Proofs.Layers
end
