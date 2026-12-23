/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralMatching
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Proofs
namespace Stability
open Neutral

variable {c : Params} {r s t k R h : ℝ} {j m : ℕ}

lemma matching_formula (he : c.μ = c.D) (hR : 0 < R) (hs : 0 < s) :
    let C := atRatio c R
    let A := modeLinear C s 2
    let B := modeNL C (matching s) s 2
    A/B = 1+2*s^2/((1+s)*R) ∧ A-B = s^2*√(1+s)/√R*c.D*√(1+s^2/((1+s)*R)) := by
  have hd := c.diff_pos
  have h1 : 0 < 1+s := by positivity
  let V := √(1+s^2/((1+s)*R))
  have hv : 0 < V := by unfold V; positivity
  have hu : √(1+s+s^2/R) = √(1+s)*V := by
    unfold V
    rw [← Real.sqrt_mul h1.le]
    congr 1
    field_simp
  have hl := lin_normalized he hR s 2
  have hn := nl_normalized he hR hs (matching s) 2
  rw [div_eq_iff (scale_pos c hR).ne',hu] at hl
  rw [div_eq_iff (scale_pos c hR).ne',match_eq hs,lead,← div_mul_eq_div_div] at hn
  have hscale : scale c R = √R*c.D := by
    rw [scale,mul_assoc,← sq,Real.sqrt_mul hR.le,Real.sqrt_sq hd.le]
  dsimp only
  rw [hl,hn,hscale]
  rw [show √(1+s^2/((1+s)*R)) = V by rfl]
  have hu' : 0 < √(1+s) := Real.sqrt_pos.mpr h1
  have hr := Real.sqrt_pos.mpr hR
  constructor
  · field_simp
  · field_simp
    ring_nf
    simp only [Real.sq_sqrt hR.le]
    ring


end Stability
open Stability

theorem matching_separation (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    let s := π^2+4
    let r := Neutral.matching s
    ∀ᶠ R : ℝ in atTop,
      let C := Neutral.atRatio c R
      Neutral.UniqueMin C (modeLinear C) 1 2 ∧
      Neutral.UniqueMin C (modeNL C r) 1 2 ∧
      Neutral.linear C/Neutral.energy C r = 1 + 2*s^2/((1+s)*R) ∧
      Neutral.linear C-Neutral.energy C r =
        s^2*√(1+s)/√R*c.D*√(1+s^2/((1+s)*R)) := by
  intro s r
  filter_upwards [eventually_gt_atTop (0:ℝ),eventual_linear he hL,eventual_energy he hL]
    with R hR hl hn
  intro C
  refine ⟨hl,hn,?_⟩
  have hw := distinguished (c := C) hL
  change threshold C (modeLinear C) / threshold C (modeNL C preferred) = _ ∧
    threshold C (modeLinear C) - threshold C (modeNL C preferred) = _
  rw [← hl.1.2.2,← hn.1.2.2,hw.2,hw.1]
  exact matching_formula he hR target_pos

end Transport.Proofs
