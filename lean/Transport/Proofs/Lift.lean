/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Balances
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Filter
open scoped Topology
namespace Transport.Proofs

theorem upper_nu (c : Params) (F : ℝ → ℝ) {b : ℝ}
    (up : IsBoundedUnder (· ≤ ·) atTop F) (lo : IsBoundedUnder (· ≥ ·) atTop F)
    (h : 1 + limsup F atTop / (c.D*c.G) ≤ b) : Upper (c.nu F) b := by
  let g : ℝ → ℝ := fun t => 1 + t/(c.D*c.G)
  have hm : Monotone g :=
    fun _ _ hle => add_le_add_right (div_le_div_of_nonneg_right hle
      (mul_pos c.diff_pos c.drop_pos).le) _
  have hc : Continuous g := continuous_const.add (continuous_id.div_const _)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := up
    exact ⟨g a, (show ∀ᶠ t in atTop, F t ≤ a from ha).mono fun _ ht => hm ht⟩
  · obtain ⟨a, ha⟩ := lo
    exact ⟨g a, (show ∀ᶠ t in atTop, a ≤ F t from ha).mono fun _ ht => hm ht⟩
  · change limsup (g ∘ F) atTop ≤ b
    rw [← hm.map_limsup_of_continuousAt F hc.continuousAt up lo.isCoboundedUnder_le]
    exact h

private lemma optimal_layer (c : Params) :
    ∃ δ : ℝ, layer δ ∧ 1/(2*δ) = c.linearBound ∧ c.G*δ/π^2 ≤ √(c.D*c.μ) := by
  have hd := c.diff_pos
  have hv := c.visc_pos
  have hg := c.drop_pos
  have hb : 1 ≤ c.linearBound := le_max_left _ _
  have hp : 0 < c.linearBound := lt_of_lt_of_le zero_lt_one hb
  refine ⟨1/(2*c.linearBound), ⟨by positivity, ?_⟩, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by norm_num)
    linarith
  · field_simp
  · have he : c.G / (2*π^2*√(c.D*c.μ)) ≤ c.linearBound := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at he
    field_simp
    linarith

private lemma absorb {c : Params} {h z J δ : ℝ} (hh : 0 ≤ h) (hz : 0 ≤ z)
    (hs : c.G*δ/π^2 ≤ √(c.D*c.μ)) (hJ : J ≤ 2*c.G*δ/π^2*h*z) :
    J ≤ c.D*h^2 + c.μ*z^2 := by
  have hd := c.diff_pos
  have hv := c.visc_pos
  have hmul := mul_le_mul_of_nonneg_right hs (mul_nonneg hh hz)
  rw [Real.sqrt_mul hd.le] at hmul
  have hsq := sq_nonneg (√c.D*h - √c.μ*z)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hv.le] at hsq
  simp only [div_eq_mul_inv] at hJ hmul
  linarith only [hJ, hsq, hmul]

theorem from_lift (c : Params) (F : ℝ → ℝ) (h : Lift c F) :
    Upper (c.nu F) c.linearBound ∧ IsBoundedUnder (· ≤ ·) atTop F ∧
    IsBoundedUnder (· ≥ ·) atTop F ∧ 0 ≤ limsup F atTop := by
  obtain ⟨E, _, hE⟩ := h
  obtain ⟨δ, hδ, hval, hs⟩ := optimal_layer c
  let b := c.D*c.G*(c.linearBound-1)
  have hg := c.drop_pos
  have he : ∀ᶠ T in atTop, -(E/T/c.G) ≤ F T ∧ F T ≤ b + E/T/c.G := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    obtain ⟨v,z,J,hv,hz,hf,hJ,hl⟩ := hE δ hδ T hT
    have hc := absorb hv hz hs hJ
    rw [hval] at hf
    constructor
    · rw [← neg_div, div_le_iff₀ hg, ← neg_div, mul_comm]
      exact hl
    · rw [← sub_le_iff_le_add', le_div_iff₀ hg]
      unfold b
      linarith only [hc,hf]
  have hzero : Tendsto (fun T : ℝ => E/T/c.G) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun T : ℝ => E/T) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id).div_const c.G
  have hb : IsBoundedUnder (· ≤ ·) atTop F := by
    refine isBoundedUnder_of_eventually_le (a := b+1) ?_
    filter_upwards [he, hzero.eventually (gt_mem_nhds zero_lt_one)] with T hT h1
    exact hT.2.trans (add_le_add_right h1.le _)
  have hl : IsBoundedUnder (· ≥ ·) atTop F := by
    refine isBoundedUnder_of_eventually_ge (a := -1) ?_
    filter_upwards [he, hzero.eventually (gt_mem_nhds zero_lt_one)] with T hT h1
    exact (neg_le_neg h1.le).trans hT.1
  obtain ⟨t, ht, ht'⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hb
  have hz := hzero.comp ht'
  have hlow := le_of_tendsto_of_tendsto hz.neg ht ((ht'.eventually he).mono fun _ hT => hT.1)
  have hu := le_of_tendsto_of_tendsto ht (hz.const_add b) ((ht'.eventually he).mono fun _ hT => hT.2)
  rw [neg_zero] at hlow
  rw [add_zero] at hu
  refine ⟨upper_nu c F hb hl ?_, hb, hl, hlow⟩
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (mul_pos c.diff_pos hg)]
  exact hu.trans_eq (mul_comm _ _)

end Transport.Proofs
end
