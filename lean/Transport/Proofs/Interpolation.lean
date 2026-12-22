/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InterpolationObjective
public import Transport.Proofs.InterpolationDecay
public import Transport.Proofs.MasterExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter
namespace Transport.Proofs
open Interpolation

/-- The upper endpoint supplies the only numerical positivity test. At the
lower endpoint the denominator vanishes and decay follows from the energy estimate. -/
theorem interpolate_of_blocks
    (hp : ∀ c : Params, B2.At c B2.G → (B2.profile 1).BlocksPositive c)
    (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B2.At c c.G) (hg : c.G ≤ 16/5) :
    (c.G ≤ 57/20 → Decay c u ∧ Upper (c.nu (avg (flux c u))) 1) ∧
    (57/20 < c.G → Upper (c.nu (avg (flux c u)))
      (1 + (c.G - 57/20)/(7/20) * ((16/5)/c.G) * ((B2.exactValue : ℝ) - 1))) := by
  refine ⟨fun hG => low_decay hc hG hu,fun hG => ?_⟩
  let r := (c.G-57/20)/(7/20)
  have hr : 0 < r := div_pos (sub_pos.mpr hG) (by norm_num)
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.le,(div_le_one (by norm_num : (0:ℝ) < 7/20)).mpr
    (by linarith only [hg])⟩
  have he : c.G = (1-r)*(57/20)+r*(16/5) := by unfold r; ring
  have hd : 0 < (profile r).den c := by rw [denominator c r he]; positivity
  have hb := interpolated_positive hc hr' he (hp (upper c) (upper_at hc))
  obtain ⟨h1,h2,h3⟩ := master_blocks c u hu (parameters hc).2.1 (profile r) (valid r) hd hb
  exact ⟨h1,h2,h3.trans (objective hc hr hg he)⟩

end Transport.Proofs
