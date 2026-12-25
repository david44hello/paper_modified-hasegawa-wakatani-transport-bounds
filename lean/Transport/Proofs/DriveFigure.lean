/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DriveBlend
public import Transport.Proofs.DomeFigure
public import Transport.Proofs.DomeShort
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace DriveEstimates
open Channel Master

variable {c : Params} {u : Fields} {s k t ρ : ℝ} {j m : ℕ}

open Neutral Stability

private def energySquare (s : ℝ) := (1+s)^2*(1+s+s^2/10000)/400

lemma matched_interval (he : c.μ = c.D) (hD : c.D = 1/1000) (ha : c.α = 10)
    (hR : c.R = 10000) :
    modeNL c preferred target 2 ∈ Ioo (286875/100000:ℝ) (286885/100000) := by
  have hl : 138696044010/10000000000 ≤ target :=
    by unfold target; linarith only [Comparison.pi_lower]
  have hu : target ≤ 138696044011/10000000000 :=
    by unfold target; linarith only [Comparison.pi_upper]
  have ht := target_pos
  have hs : modeNL c preferred target 2 ^ 2 = energySquare target := by
    have h := Comparison.maximum_square he (by linarith) (by norm_num : (0:ℝ) < 2)
      (by linarith : 1 < target)
    rw [div_pow,ha,hD,Real.sq_sqrt (by norm_num),hR] at h
    unfold preferred energySquare
    norm_num at h
    linarith only [h]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by unfold modeNL; positivity)
    rw [hs]
    refine lt_of_lt_of_le (b := energySquare (138696044010/10000000000))
      (by norm_num [energySquare]) ?_
    unfold energySquare
    gcongr
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [hs]
    refine lt_of_le_of_lt (b := energySquare (138696044011/10000000000)) ?_
      (by norm_num [energySquare])
    unfold energySquare
    gcongr

lemma energy_unique (he : c.μ = c.D) (hD : c.D = 1/1000) (ha : c.α = 10)
    (hL : c.Ly = 2*π) (hR : c.R = 10000) :
    UniqueMin c (modeNL c preferred) 1 2 := by
  have hp : 0 < c.R := by linarith
  have hn : 0 < c.α := by linarith
  have hd := c.diff_pos
  have ht := matched_interval he hD ha hR
  have hu : modeNL c preferred target 2 / √(c.α*c.D) < √850 := by
    rw [ha,hD,div_lt_iff₀ (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    exact (pow_le_pow_left₀ (le_trans (by norm_num) ht.1.le) ht.2.le 2).trans_lt (by norm_num)
  refine selected hL (by positivity : 0 < √(c.α*c.D)) hu ?_
  intro s k hs hk
  have hr : c.R*c.D = c.α := by rw [Params.R,he]; field_simp
  have h := nl_lower he hp hs hk preferred
  rw [scale,modeNL,family_ratio c hp,family_alpha he hp,hr] at h
  exact h

end DriveEstimates
open DriveEstimates Stability Neutral

theorem drive_figure_gap (c : Params) (hc : B2.At c c.G) :
    let r := Neutral.matching (π^2+4)
    let E := Neutral.energy c r
    Neutral.UniqueMin c (modeNL c r) 1 2 ∧ E ∈ Ioo (286875/100000:ℝ) (286885/100000) ∧
    57/20 < E ∧ E < Neutral.linear c ∧
    (∀ u : Fields, Solution c u .stressFree → c.G ∈ Ioo (57/20:ℝ) E →
      Decay c u ∧ Upper (c.nu (avg (flux c u))) 1) := by
  intro r E
  obtain ⟨hD,he,ha,hL⟩ := Interpolation.parameters hc
  have hR : c.R = 10000 := by rw [Params.R,he,hD,ha]; norm_num
  have hm := energy_unique he hD ha hL hR
  have hi : E ∈ Ioo (286875/100000:ℝ) (286885/100000) := by
    change threshold c (modeNL c preferred) ∈ _
    rw [← hm.1.2.2,(distinguished hL).2,(distinguished hL).1]
    exact matched_interval he hD ha hR
  have hl := (dome_figure_onset c he hD hL hR).2.1
  refine ⟨hm,hi,by linarith [hi.1],by linarith [hi.2,hl.1],fun u hu hg => ?_⟩
  have hd := decay_nl c u hu he (by linarith) r preferred_in hg.2
  obtain ⟨hb,hl',_⟩ := global_cap c u .stressFree hu
  exact ⟨hd,hb,hl',hd.2.limsup_eq.le⟩

end Transport.Proofs
end
