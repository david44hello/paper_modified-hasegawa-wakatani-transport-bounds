/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Enstrophy
public import Transport.Proofs.StrainWork
import Transport.Proofs.Reductions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.Proofs
open Layers

/-- A single constant controls all initial energies and the endpoint
contribution of the density lift, independently of time and width. -/
private def initial (c : Params) (u : Fields) :=
  endpointCost c u + weighted c u 1 0 + normSq c (u.pv c) 0 + normSq c u.ζ 0/2

private lemma strain_window {c : Params} {u : Fields} {δ T : ℝ}
    (hu : Solution c u .stressFree) (h : layer δ) (hT : 0 < T) :
    15 * (avg (wallWork c u δ) T)^2 ≤
      4*c.G^2*δ^3 * (rms c (fluct c u.ζ) T * gradRms c u.ζ T / π) *
      avg (radialCost c u δ) T := by
  apply (strain_work hu h hT).trans
  have hδ := h.1
  apply mul_le_mul_of_nonneg_right _ (wall_rms hu h hT).1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : 2/(3*π) ≤ 1/π := by
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    linarith [Real.pi_pos]
  change 2/(3*π) * rms c (fluct c u.ζ) T * gradRms c u.ζ T ≤ _
  have hn : 0 ≤ gradRms c u.ζ T := sqrt_nonneg _
  have hx := mul_nonneg (rms_nonneg c (fluct c u.ζ) T) hn
  exact (show 2/(3*π) * rms c (fluct c u.ζ) T * gradRms c u.ζ T =
    2/(3*π) * (rms c (fluct c u.ζ) T * gradRms c u.ζ T) by ring).trans_le
    ((mul_le_mul_of_nonneg_right hc hx).trans_eq (by ring))

theorem channel_wall (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (_ha : 0 < c.α) : WallData c (avg (flux c u)) := by
  have h1 := endpoint_nonneg c u
  have h2 := weighted_nonneg c u 1 0
  have h3 := normSq_nonneg c (u.pv c) 0
  have h4 := normSq_nonneg c u.ζ 0
  have hE : 0 ≤ initial c u := by unfold initial; positivity
  refine ⟨channel_lift c u .stressFree hu, initial c u, hE, ?_⟩
  intro δ hδ T hT
  obtain ⟨x,hx,hclip,hbound⟩ := Clip.window_clip hu hT
  have hrad := (wall_rms hu hδ hT).1
  have hp : 0 ≤ gradRms c u.ζ T := sqrt_nonneg _
  have hprod := div_nonneg (mul_nonneg (rms_nonneg c (fluct c u.ζ) T) hp) Real.pi_pos.le
  refine ⟨gradRms c u.n T,x,rms c (fluct c (u.pv c)) T,rms c (fluct c u.ζ) T,gradRms c u.ζ T,
    √(rms c (fluct c u.ζ) T * gradRms c u.ζ T / π),√(avg (radialCost c u δ) T),
    avg (wallWork c u δ) T, sqrt_nonneg _,hx,rms_nonneg _ _ _,rms_nonneg _ _ _,
    hp,sqrt_nonneg _,sqrt_nonneg _,?_,?_,hbound,?_,(Real.sq_sqrt hprod).le,?_,?_⟩
  · rw [gradRms_sq c _ hT]
    have hz := mul_nonneg c.visc_pos.le (avg_nonneg (normSq_nonneg c u.ζ) hT)
    apply (le_add_of_nonneg_right hz).trans (le_trans (energy_window hu hT) _)
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hT.le
    unfold initial
    linarith only [h1,h3,h4,weighted_nonneg c u 1 T]
  · exact hclip.trans (add_le_add_right (div_le_div_of_nonneg_right
      (by unfold initial; linarith only [h1,h2,h4]) hT.le) _)
  · exact (enstrophy_window hu hT).trans (add_le_add_right (div_le_div_of_nonneg_right
      (by unfold initial; linarith only [h1,h2,h3]) hT.le) _)
  · rw [Real.sq_sqrt hrad]
    have hz := mul_nonneg c.visc_pos.le (avg_nonneg (normSq_nonneg c u.ζ) hT)
    exact (le_add_of_nonneg_right hz).trans ((lifted_window hu hδ hT).trans
      (add_le_add_right (div_le_div_of_nonneg_right (by unfold initial; linarith only [h2,h3,h4])
        hT.le) _))
  · rw [Real.sq_sqrt hprod,Real.sq_sqrt hrad]
    exact strain_window hu hδ hT

/-- The primary equal-diffusivity bound follows by the density lift, using
the same wall estimates as the general case and a low-drive energy test. -/
theorem equal_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    Upper (c.nu (avg (flux c u))) c.equalBound :=
  equal_reduction c _ he ha (channel_wall c u hu ha) (channel_energy c u hu he ha)

/-- Flux and normalized transport for arbitrary positive coefficients. -/
theorem general_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) :
    Upper (avg (flux c u)) c.fluxBound ∧ Upper (c.nu (avg (flux c u))) c.generalBound :=
  general_reduction c _ ha (channel_wall c u hu ha)

end Transport.Proofs
end
