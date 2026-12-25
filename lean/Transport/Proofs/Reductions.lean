/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Balances
import Transport.Proofs.Windows
import Transport.Proofs.Conversion
import Transport.Proofs.Optimize
import Transport.Proofs.Energy
import Transport.Proofs.Scalar
import Transport.Proofs.Lift

public section
noncomputable section
open Filter
namespace Transport.Proofs

theorem equal_reduction (c : Params) (F : ℝ → ℝ) (he : c.μ = c.D) (ha : 0 < c.α)
    (hw : WallData c F) (hen : EnergyData c F) :
    Upper (c.nu F) c.equalBound := by
  obtain ⟨⟨hu,hl,_⟩,hb,hd,_⟩ := from_lift c F hw.1
  by_cases hg : lowDrive c
  · exact ⟨hu,hl,(from_energy c F he ha hg hen).limsup_eq.trans_le (le_max_left _ _)⟩
  · exact upper_nu c F hb hd (wall_high c _ he ha hg (from_windows c F ha hw))

theorem general_reduction (c : Params) (F : ℝ → ℝ) (ha : 0 < c.α) (hw : WallData c F) :
    Upper F c.fluxBound ∧ Upper (c.nu F) c.generalBound := by
  obtain ⟨_,hb,hl,hn⟩ := from_lift c F hw.1
  have hdg := mul_pos c.diff_pos c.drop_pos
  have hp : 0 < c.a := by rw [a_eq]; exact mul_pos (scale_pos ha) hdg
  have hf : limsup F atTop ≤ c.fluxBound :=
    solve_flux _ _ _ hn hp (b_nonneg c) (wall_quadratic c _ ha (from_windows c F ha hw))
  refine ⟨⟨hb,hl,hf⟩,upper_nu c F hb hl ?_⟩
  rw [← convert_flux c ha]
  exact add_le_add_right (div_le_div_of_nonneg_right hf hdg.le) _

end Transport.Proofs
end
