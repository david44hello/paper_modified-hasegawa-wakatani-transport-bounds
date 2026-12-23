/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Channel

public section
noncomputable section
namespace Transport.Proofs

theorem conduction (c : Params) (wall : Wall) :
    Solution c ⟨0,0⟩ wall ∧ ∀ T > 0, c.nu (avg (flux c ⟨0,0⟩)) T = 1 := by
  have hdx : dx 0 = 0 := by funext t x y; simp [dx]
  have hdy : dy 0 = 0 := by funext t x y; simp [dy]
  have hdt : dt 0 = 0 := by funext t x y; simp [dt]
  have hlap : lap 0 = 0 := by funext t x y; simp [lap, hdx, hdy]
  constructor
  · constructor
    · exact contDiffOn_const (c := (0 : ℝ))
    · exact contDiffOn_const (c := (0 : ℝ))
    · intro t _ x _
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro t _ x _ y
      cases wall <;> simp [Fields.ζ, hlap, hdx]
    · intro t _ x _ y
      simp [Fields.ζ, hlap, hdt, jac, hdx, hdy, fluct, zonal]
    · intro t _ x _ y
      simp [hlap, hdt, jac, hdx, hdy, fluct, zonal]
  · intro T _
    simp [Params.nu, avg, flux, mean, zonal]

end Transport.Proofs
end
