/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.CoupledLoss
import Transport.Proofs.Windows
import Transport.Proofs.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Filter
open scoped Topology
namespace Transport.Proofs.Coupled
open Layers
variable {c : Params} {u : Fields} {δ T : ℝ}

theorem finite_window (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (h : layer δ) (ht : 0 < T) :
    1 + avg (flux c u) T / (c.D*c.G) ≤ 1/(2*δ) +
      δ^3 * (2/(45*π*c.D^2))*(zUpper c u T * pUpper c u T) +
      endpointCost c u/T/(c.D*c.G^2) := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hs := h.1
  let w := 2/(3*π)*rms c (fluct c u.ζ) T * gradRms c u.ζ T
  have hn : 0 ≤ w := by unfold w rms gradRms; positivity
  have hc := (wall_rms hu h ht).1
  have hj : 15 * (avg (wallWork c u δ) T)^2 ≤
      4*c.G^2*δ^3 * (√w)^2 * (√(avg (radialCost c u δ) T))^2 := by
    rw [Real.sq_sqrt hn,Real.sq_sqrt hc]
    exact strain_work hu h ht
  have habs := absorb_flux hd hs hj
  rw [Real.sq_sqrt hn,Real.sq_sqrt hc] at habs
  have hbody := (le_add_of_nonneg_right (mul_nonneg c.visc_pos.le
    (avg_nonneg (normSq_nonneg c u.ζ) ht))).trans (lifted_window hu h ht)
  have hprod := mul_le_mul (zUpper_bound hu he ha ht) (pUpper_bound hu he ha ht)
    (show 0 ≤ gradRms c u.ζ T from sqrt_nonneg _)
    ((rms_nonneg _ _ _).trans (zUpper_bound hu he ha ht))
  calc
    _ ≤ 1/(2*δ) + δ^3*w/(15*c.D^2) + endpointCost c u/T/(c.D*c.G^2) := by
      rw [show (1:ℝ)+avg (flux c u) T/(c.D*c.G) =
          (c.D*c.G^2+c.G*avg (flux c u) T)/(c.D*c.G^2) by field_simp]
      rw [div_le_iff₀ (by positivity)]
      have hid : (1/(2*δ) + δ^3*w/(15*c.D^2) + endpointCost c u/T/(c.D*c.G^2)) *
          (c.D*c.G^2) = c.D*c.G^2*(1/(2*δ)) + c.G^2*δ^3*w/(15*c.D) + endpointCost c u/T := by
        field_simp
      rw [hid]
      linarith only [hbody,habs]
    _ = 1/(2*δ) + δ^3 * (2/(45*π*c.D^2))*(rms c (fluct c u.ζ) T * gradRms c u.ζ T) +
      endpointCost c u/T/(c.D*c.G^2) := by unfold w; ring
    _ ≤ _ := add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hprod (by positivity)) _) _

def coeff (c : Params) (L : ℝ) :=
  (2/(45*π*c.D^2)) * (c.G/2 * √((√(c.α * (c.G*L)) * (c.G/2))/c.D))

theorem limit_window (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (h : layer δ) :
    1 + limsup (avg (flux c u)) atTop / (c.D*c.G) ≤
      1/(2*δ) + δ^3 * coeff c (limsup (avg (flux c u)) atTop) := by
  obtain ⟨_,hb,hl,_⟩ := from_lift c _ (channel_lift c u _ hu)
  obtain ⟨t,ht,ht'⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hb
  let L := limsup (avg (flux c u)) atTop
  have zero (E : ℝ) : Tendsto (fun n => E/t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht'
  have hz : Tendsto (fun n => zUpper c u (t n)) atTop (𝓝 (c.G/2)) := by
    have hx := (((((zero (normSq c (u.pv c) 0)).div_const c.μ).sqrt.div_const c.κ).const_add
      (c.G/2))).add (((zero (normSq c u.ζ 0/2)).div_const c.α).sqrt)
    simpa [zUpper] using hx
  have hp : Tendsto (fun n => pUpper c u (t n)) atTop
      (𝓝 (√((√(c.α*(c.G*L))*(c.G/2))/c.D))) := by
    have hF := (((ht.const_mul c.G).add (zero (weighted c u 1 0))).const_mul c.α).sqrt
    have hp' := (((hF.mul hz).add (zero (normSq c u.ζ 0/2))).div_const c.μ).sqrt
    simpa [he,pUpper,L,Function.comp_def] using hp'
  have hu' := ((((hz.mul hp).const_mul (δ^3*(2/(45*π*c.D^2)))).const_add
    (1/(2*δ)))).add ((zero (endpointCost c u)).div_const (c.D*c.G^2))
  simp only [zero_div,add_zero] at hu'
  rw [coeff, ← mul_assoc (δ^3)]
  apply le_of_tendsto_of_tendsto ((ht.div_const (c.D*c.G)).const_add 1) hu'
  filter_upwards [ht'.eventually (eventually_gt_atTop 0)] with n hn
  exact finite_window hu he ha h hn

end Transport.Proofs.Coupled
end
