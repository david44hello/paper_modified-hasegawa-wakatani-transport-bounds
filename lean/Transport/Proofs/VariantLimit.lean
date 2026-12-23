/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.VariantKinetic
public import Transport.Proofs.Perturbative
public import Transport.Proofs.ChannelWall
public import Transport.Proofs.Lift
public import Transport.Proofs.Coefficients
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open Weight Variant

theorem variant_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    let L := limsup (avg (flux c u)) atTop
    0 ≤ L ∧ √L ≤ √(Variant.best c) * (c.G/2 + c.d*√(c.G*L/c.D)) := by
  obtain ⟨_,hb,hl,hn⟩ := from_lift c _ (channel_lift c u _ hu)
  intro L
  have hd := mismatch_nonneg c
  have hG := c.drop_pos
  have hK := (variant_maximum c).1
  refine ⟨hn,?_⟩
  rcases c.coupling_nonneg.eq_or_lt with ha|ha
  · rw [show L = 0 from (uncoupled_flux c u hu ha.symm).1.limsup_eq,Real.sqrt_zero]
    positivity
  obtain ⟨t,ht,hT⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hb
  have zero (a : ℝ) : Tendsto (fun i => a/t i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have h1 := (((ht.const_mul c.G).add (zero (energy c u 0))).div_const c.D).sqrt
  have h2 := ((zero (normSq c (u.pv c) 0)).div_const c.μ).sqrt.div_const c.κ
  have h3 := ((h1.const_mul c.d).const_add (c.G/2)).add h2
  let b := √(maximumAt (viscous c))/c.α * Variant.K c u 0
  have hi : L ≤ best c * (c.G/2 + c.d*√(c.G*L/c.D))^2 := by
    have he := ((h3.pow 2).const_mul (best c)).add (zero b)
    simp only [add_zero,zero_div,Real.sqrt_zero] at he
    apply le_of_tendsto_of_tendsto ht he
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with i hi
    have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (pv_mismatch c u hu _ hi).2 2
    rw [Real.sq_sqrt (avg_nonneg (normSq_nonneg _ _) hi)] at hq
    exact (le_abs_self _).trans ((variant_window c u hu ha _ hi).trans
      (add_le_add (mul_le_mul_of_nonneg_left hq hK) le_rfl))
  have h := Real.sqrt_le_sqrt hi
  rwa [Real.sqrt_mul hK,Real.sqrt_sq (by positivity)] at h

theorem kinetic_mismatch (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (h : Variant.eta c < 1) :
    Upper (c.nu (avg (flux c u))) (Variant.ceiling c) := by
  obtain ⟨_,hb,hl,_⟩ := from_lift c _ (channel_lift c u _ hu)
  apply upper_nu c _ hb hl
  let L := limsup (avg (flux c u)) atTop
  obtain ⟨hn,hbnd⟩ := variant_flux c u hu
  have hk := (variant_maximum c).1
  have ht := sub_pos.mpr h
  have hG := c.drop_pos
  have hD := c.diff_pos
  have he : √(best c)*(c.d*√(c.G*L/c.D)) = eta c*√L := by
    rw [eta,show c.G*L/c.D = c.G/c.D*L by ring,Real.sqrt_mul (by positivity),
      mul_div_assoc,Real.sqrt_mul hk]
    ring
  have hi : (1-eta c)*√L ≤ √(best c)*(c.G/2) := by
    rw [mul_add] at hbnd
    change √L ≤ √(best c)*(c.G/2) + √(best c)*(c.d*√(c.G*L/c.D)) at hbnd
    rw [he] at hbnd
    linarith only [hbnd]
  have hs := pow_le_pow_left₀ (mul_nonneg ht.le (sqrt_nonneg _)) hi 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hk] at hs
  change 1+L/(c.D*c.G) ≤ 1+best c*c.G/(4*c.D*(1-eta c)^2)
  apply add_le_add_right
  field_simp at hs ⊢
  linarith only [hs]

theorem combined_ceiling (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (hp : c.η < 1) (hk : Variant.eta c < 1) :
    Upper (c.nu (avg (flux c u)))
      (min (min c.linearBound c.perturbBound) (min c.generalBound (Variant.ceiling c))) := by
  obtain ⟨hb,hl,hw⟩ := global_cap c u .stressFree hu
  exact ⟨hb,hl,le_min (le_min hw (perturbative c u hu ha hp).2.2)
    (le_min (general_transport c u hu ha).2.2.2 (kinetic_mismatch c u hu hk).2.2)⟩

end Transport.Proofs
end
