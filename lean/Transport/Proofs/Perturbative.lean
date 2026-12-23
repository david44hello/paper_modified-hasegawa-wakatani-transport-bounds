/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.PerturbationEnergy
import Transport.Proofs.Lift
import Transport.Proofs.Coefficients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

public section
noncomputable section
open Real Filter
open scoped Topology
namespace Transport.Proofs.Skew

lemma product_cost {α D r v E : ℝ} (ha : 0 < α) (hd : 0 < D)
    (h : α*r^2 + D*v^2 ≤ E) : r*v ≤ E/(2*√(α*D)) := by
  rw [le_div_iff₀ (by positivity),Real.sqrt_mul ha.le]
  have hs := sq_nonneg (√α*r - √D*v)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hd.le] at hs
  linarith only [hs,h]

lemma finite_window {c : Params} {u : Fields}
    (hu : Solution c u .stressFree) (ha : 0 < c.α) {T : ℝ} (ht : 0 < T) :
    avg (flux c u) T ≤
    skewConstant * √((c.G*avg (flux c u) T + weighted c u 1 0/T)/c.α) *
      (c.G/2 + √(normSq c (u.pv c) 0/T/c.μ)/c.κ) +
    skewConstant*c.d*((c.G*avg (flux c u) T + weighted c u 1 0/T)/(2*√(c.α*c.D))) := by
  let E := c.G*avg (flux c u) T + weighted c u 1 0/T
  let r := rms c (W c u) T
  let v := gradRms c u.n T
  let m := √(normSq c (u.pv c) 0/T/c.μ)/c.κ
  have hk : 0 < skewConstant := by unfold skewConstant; positivity
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hr : 0 ≤ r := rms_nonneg _ _ _
  have hm : 0 ≤ m := by unfold m Params.κ; positivity
  have hδ := mismatch_nonneg c
  have hj : c.α*r^2 + c.D*v^2 ≤ E := joint_cost hu ht
  have hb : r ≤ √(E/c.α) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' ha]
    exact (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))).trans hj
  have hp := product_cost ha hd hj
  apply (flux_bound hu ht).trans
  calc
    _ ≤ skewConstant*r*(c.G/2+c.d*v+m) :=
      mul_le_mul_of_nonneg_left (q_ceiling hu ht) (mul_nonneg hk.le hr)
    _ = skewConstant*r*(c.G/2+m) + skewConstant*c.d*(r*v) := by ring
    _ ≤ skewConstant * √(E/c.α) * (c.G/2+m) + skewConstant*c.d*(E/(2*√(c.α*c.D))) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk.le) (by positivity))
        (mul_le_mul_of_nonneg_left hp (mul_nonneg hk.le hδ))

lemma limit_bound {c : Params} {u : Fields}
    (hu : Solution c u .stressFree) (ha : 0 < c.α)
    (hb : IsBoundedUnder (· ≤ ·) atTop (avg (flux c u)))
    (hl : IsBoundedUnder (· ≥ ·) atTop (avg (flux c u))) :
    (1-c.η)*limsup (avg (flux c u)) atTop ≤
      skewConstant*√((c.G*limsup (avg (flux c u)) atTop)/c.α)*(c.G/2) := by
  obtain ⟨t,ht,ht'⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hb
  have zero (E : ℝ) : Tendsto (fun n => E/t n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht'
  have hE := (ht.const_mul c.G).add (zero (weighted c u 1 0))
  have hleft := ((hE.div_const c.α).sqrt.const_mul skewConstant).mul
    ((((zero (normSq c (u.pv c) 0)).div_const c.μ).sqrt.div_const c.κ).const_add (c.G/2))
  have hright := (hE.div_const (2*√(c.α*c.D))).const_mul (skewConstant*c.d)
  have hmain := le_of_tendsto_of_tendsto ht (hleft.add hright)
    ((ht'.eventually (eventually_gt_atTop 0)).mono fun n hn => finite_window hu ha hn)
  simp only [add_zero,zero_div,Real.sqrt_zero] at hmain
  unfold Params.η
  simp only [div_eq_mul_inv] at hmain ⊢
  linarith only [hmain]

private lemma close {c : Params} {L : ℝ} (ha : 0 < c.α) (hη : c.η < 1)
    (hL : 0 ≤ L) (h : (1-c.η)*L ≤ skewConstant*√((c.G*L)/c.α)*(c.G/2)) :
    1+L/(c.D*c.G) ≤ c.perturbBound := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hp := sub_pos.mpr hη
  rw [Params.perturbBound]
  apply add_le_add_right
  rcases hL.eq_or_lt with hz|hl
  · rw [← hz, zero_div]
    positivity
  have hh := pow_le_pow_left₀ (mul_nonneg hp.le hl.le) h 2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hh
  field_simp at hh ⊢
  linarith only [hh]

end Transport.Proofs.Skew

namespace Transport.Proofs

theorem perturbative (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (hη : c.η < 1) :
    Upper (c.nu (avg (flux c u))) c.perturbBound := by
  obtain ⟨_,hb,hl,hn⟩ := from_lift c _ (channel_lift c u _ hu)
  exact upper_nu c _ hb hl (Skew.close ha hη hn (Skew.limit_bound hu ha hb hl))

end Transport.Proofs
end
