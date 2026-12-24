/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ProjectedWall
public import Transport.Proofs.CoupledLoss
public import Transport.Proofs.ChannelLift
import Transport.Proofs.Decay
import Transport.Proofs.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace Transport.Proofs
open Layers

namespace UniformWall
variable {c : Params} {u : Fields} {δ T : ℝ}

lemma finite_window (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (h : layer δ) (ht : 0 < T) :
    1 + avg (flux c u) T / (c.D*c.G) ≤ 1/(2*δ) +
      δ^2/(π^4*c.D^2) * Coupled.zUpper c u T ^ 2 +
      endpointCost c u/T/(c.D*c.G^2) := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hz := mul_nonneg c.visc_pos.le (avg_nonneg (normSq_nonneg c u.ζ) ht)
  have hb := (le_add_of_nonneg_right hz).trans (lifted_window hu h ht)
  have hj := projected_work hu h ht
  have hc := pow_le_pow_left₀ (rms_nonneg c (fluct c u.ζ) T) (Coupled.zUpper_bound hu he ha ht) 2
  rw [rms_sq c _ ht] at hc
  have hw : avg (wallWork c u δ) T ≤ c.D*avg (radialCost c u δ) T +
      (c.G^2*δ^2/(π^4*c.D))*Coupled.zUpper c u T^2 :=
    hj.trans (add_le_add_right (mul_le_mul_of_nonneg_left hc (by positivity)) _)
  rw [show (1:ℝ) + avg (flux c u) T/(c.D*c.G) =
        (c.D*c.G^2+c.G*avg (flux c u) T)/(c.D*c.G^2) by field_simp]
  rw [div_le_iff₀ (by positivity)]
  have hid : (1/(2*δ) + δ^2/(π^4*c.D^2)*Coupled.zUpper c u T^2 +
      endpointCost c u/T/(c.D*c.G^2)) * (c.D*c.G^2) =
      c.D*c.G^2*(1/(2*δ)) + (c.G^2*δ^2/(π^4*c.D))*Coupled.zUpper c u T^2 +
        endpointCost c u/T := by field_simp
  rw [hid]
  linarith only [hb,hw]

lemma limit_window (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (h : layer δ) :
    limsup (c.nu (avg (flux c u))) atTop ≤ 1/(2*δ) + δ^2*(c.G/c.D)^2/(4*π^4) := by
  obtain ⟨⟨hb,hl,_⟩,_⟩ := from_lift c _ (channel_lift c u _ hu)
  obtain ⟨t,ht,ht'⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hb
  have zero (E : ℝ) : Tendsto (fun n => E/t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht'
  have hz : Tendsto (fun n => Coupled.zUpper c u (t n)) atTop (𝓝 (c.G/2)) := by
    have hx := (((((zero (normSq c (u.pv c) 0)).div_const c.μ).sqrt.div_const c.κ).const_add
      (c.G/2))).add (((zero (normSq c u.ζ 0/2)).div_const c.α).sqrt)
    simpa [Coupled.zUpper] using hx
  have hu' := (((hz.pow 2).const_mul (δ^2/(π^4*c.D^2))).const_add
    (1/(2*δ))).add ((zero (endpointCost c u)).div_const (c.D*c.G^2))
  simp only [zero_div,add_zero] at hu'
  have hid : δ^2*(c.G/c.D)^2/(4*π^4) = δ^2/(π^4*c.D^2)*(c.G/2)^2 := by ring
  rw [hid]
  apply le_of_tendsto_of_tendsto ht hu'
  filter_upwards [ht'.eventually (eventually_gt_atTop 0)] with n hn
  exact finite_window hu he ha h hn

def U (c : Params) := 3/(4 * π ^ ((4:ℝ)/3)) * (c.G/c.D) ^ ((2:ℝ)/3)

lemma U_cube (c : Params) : U c ^ 3 = 27/(64*π^4) * (c.G/c.D)^2 := by
  have h := div_nonneg c.drop_pos.le c.diff_pos.le
  rw [U,mul_pow,div_pow,mul_pow,← Real.rpow_mul_natCast Real.pi_pos.le,
    ← Real.rpow_mul_natCast h]
  norm_num [Real.rpow_ofNat]

end UniformWall

open UniformWall

theorem wirtinger (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    Upper (c.nu (avg (flux c u))) c.wirtingerBound := by
  obtain ⟨⟨hb,hl,_⟩,_⟩ := from_lift c _ (channel_lift c u _ hu)
  refine ⟨hb,hl,?_⟩
  by_cases hg : c.G < 4*π^2*c.D
  · exact (energy_nu_limit hu he hg).limsup_eq.trans_le (le_max_left _ _)
  have hd := c.diff_pos
  have hp := Real.pi_pos
  have hG := c.drop_pos
  have hU : 0 < U c := by unfold U; positivity
  have hu' : 3/2 ≤ U c := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hU.le (by decide : (3:ℕ) ≠ 0)).mp
    rw [U_cube]
    have hx := pow_le_pow_left₀ (by positivity) (le_of_not_gt hg) 2
    field_simp
    linarith only [hx, sq_nonneg (π^2*c.D)]
  have hw : layer (3/(4*U c)) :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 4*U c)).mpr (by linarith)⟩
  apply (limit_window hu he ha hw).trans
  apply le_trans _ (le_max_right _ _)
  change 1/(2*(3/(4*U c))) + (3/(4*U c))^2*(c.G/c.D)^2/(4*π^4) ≤ U c
  have hx := U_cube c
  field_simp at hx ⊢
  linarith only [hx]

end Transport.Proofs
end
