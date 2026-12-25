/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExampleConstants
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
open MeasureTheory

open Numerical


namespace Numerical

lemma root_fifteen {x : ℝ} (hx : 0 ≤ x) : (x^((1:ℝ)/15))^15 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma scale_sixteen (c : Params) :
    scale c ^ 16 = (8/(1215*π))^4 * c.R^2 * (c.G/c.D)^8 := by
  have hr : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  have hr4 : (√c.R)^4 = c.R^2 := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt hr]
  rw [show (16:ℕ) = 4*4 by rfl,pow_mul,scale_four,mul_pow,mul_pow,hr4,← pow_mul]

lemma coupled_ratio {c : Params} (he : c.μ = c.D) (ha : 0 < c.α) :
    c.coupledBound/(c.D*c.G) = scale c*(64*scale c/c.R)^((1:ℝ)/15) := by
  have hD := c.diff_pos
  have hG := c.drop_pos
  have hR : 0 < c.R := div_pos ha c.visc_pos
  have hU := scale_pos ha
  have hC : 0 < c.coupledBound := by unfold Params.coupledBound coupledConstant; positivity
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (15:ℕ) ≠ 0)).mp
  rw [div_pow,Coupled.bound_power,mul_pow (scale c),root_fifteen (by positivity),
    show scale c ^ 15 * (64 * scale c / c.R) = 64 * scale c ^ 16 / c.R by ring,
    scale_sixteen,Params.R,he]
  field_simp
  ring

lemma scale_interval (c : Params) (hd : c.D = 1/1000) (hr : c.R = 10000)
    (hg : c.G ∈ Icc (16/5:ℝ) 12) (hp : 0 < scale c) : scale c ∈ Ioo (30:ℝ) 76 := by
  have h4 := scale_four c
  rw [hd,hr,show √(10000:ℝ) = 100 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at h4
  have hG := c.drop_pos
  obtain ⟨hg1,hg2⟩ := hg
  constructor
  · apply (pow_lt_pow_iff_left₀ (by norm_num) hp.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [h4]
    refine lt_of_lt_of_le (b := 8/(1215*4)*100*((16/5:ℝ)/(1/1000))^2) (by norm_num) ?_
    have hp4 : π ≤ 4 := by linarith only [Real.pi_lt_d20]
    gcongr
  · apply (pow_lt_pow_iff_left₀ hp.le (by norm_num) (by decide : (4:ℕ) ≠ 0)).mp
    rw [h4]
    refine lt_of_le_of_lt (b := 8/(1215*3)*100*((12:ℝ)/(1/1000))^2) ?_ (by norm_num)
    have hp3 : 3 ≤ π := by linarith only [Real.pi_gt_d20]
    gcongr

end Numerical

theorem coupled_normalized (c : Params) (he : c.μ = c.D) (ha : 0 < c.α) :
    let U := wallConstant * c.R ^ ((1:ℝ)/8) * √(c.G/c.D)
    c.coupledBound/(c.D*c.G) = U*(64*U/c.R)^((1:ℝ)/15) ∧
    ∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (1 + U*(64*U/c.R)^((1:ℝ)/15)) := by
  refine ⟨coupled_ratio he ha,fun u hu => ?_⟩
  obtain ⟨hb,hl,hc⟩ := coupled_flux c u hu he ha
  apply upper_nu c _ hb hl
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right hc
    (mul_pos c.diff_pos c.drop_pos).le).trans_eq (coupled_ratio he ha))

theorem coupled_improvement (c : Params) (he : c.μ = c.D) (hd : c.D = 1/1000)
    (hr : c.R = 10000) (hg : c.G ∈ Icc (16/5:ℝ) 12) :
    let U := wallConstant * c.R ^ ((1:ℝ)/8) * √(c.G/c.D)
    U ∈ Ioo (30:ℝ) 76 ∧ 64*U/c.R < 1/2 ∧ (1:ℝ)/2 < (29/30:ℝ)^15 ∧
    1 + U*(64*U/c.R)^((1:ℝ)/15) < U ∧
    1 + c.coupledBound/(c.D*c.G) < c.equalBound := by
  have hR : 0 < c.R := by rw [hr]; norm_num
  have ha : 0 < c.α := by simpa only [zero_mul] using (lt_div_iff₀ c.visc_pos).mp hR
  have hU := scale_pos ha
  have hi := scale_interval c hd hr hg hU
  have hs : 64*scale c/c.R < 1/2 := by
    rw [hr]
    linarith only [hi.2]
  have ht : (1:ℝ)/2 < (29/30:ℝ)^15 := by norm_num
  have hx : (64*scale c/c.R)^((1:ℝ)/15) < 29/30 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (15:ℕ) ≠ 0)).mp
    rw [root_fifteen (by positivity)]
    exact hs.trans ht
  have hw : 1 + scale c*(64*scale c/c.R)^((1:ℝ)/15) < scale c := by
    linarith only [hi.1,mul_lt_mul_of_pos_left hx hU]
  refine ⟨hi,hs,ht,hw,?_⟩
  rw [coupled_ratio he ha]
  exact hw.trans_le (le_max_right _ _)

end Transport.Proofs
end
