/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DriveForms
public import Transport.Proofs.DriveFigure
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

lemma finite_remainder (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (P : Profile) (hv : P.Valid) (hd : 0 < P.den c)
    (hp : ∀ t ≥ 0, 0 ≤ P.form c u t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0, c.nu (avg (flux c u)) T - 1 ≤ P.objective c - 1 + C/T := by
  obtain ⟨K,hK,h⟩ := master_window c u hu he P hv
  have hD := c.diff_pos
  have hG := c.drop_pos
  refine ⟨K/(c.D*c.G*P.den c),by positivity,fun T hT => ?_⟩
  have hn : 0 ≤ avg (P.form c u) T := div_nonneg
    (intervalIntegral.integral_nonneg hT.le (fun t ht => hp t ht.1)) hT.le
  have hh := (le_add_of_nonneg_right hn).trans (h T hT)
  rw [Params.nu, Profile.objective,add_sub_cancel_left,add_sub_cancel_left]
  apply le_of_mul_le_mul_left _ (show 0 < c.D*c.G*P.den c by positivity)
  calc
    _ = P.den c * avg (flux c u) T := by field_simp
    _ ≤ _ := hh
    _ = _ := by field_simp

end DriveEstimates
open DriveEstimates

theorem drive_blend_window (c : Params) (hc : B2.At c c.G)
    (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) (u : Fields) (hu : Solution c u .stressFree) :
    let ρ := (c.G-57/20)/(7/20)
    let B := B2.profile 1
    let d := B.den (Drive.upper c)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      c.nu (avg (flux c u)) T - 1 ≤ ρ*(B.cost/(c.G*d)+B.γ*c.G/(4*c.D*d))+C/T ∧
      ρ*(B.cost/(c.G*d)+B.γ*c.G/(4*c.D*d))+C/T ≤
        ρ*((16/5)/c.G)*((B2.exactValue:ℝ)-1)+C/T := by
  intro ρ B d
  let P := Drive.blend ρ
  have hd : 0 < P.den c := (drive_blend_data c hg).2.2.2.2.2.2.2.2
  have hv : P.Valid := (drive_blend_data c hg).2.1
  have hs : SpatialTest c u := ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ P.form c u t :=
    (drive_blend_forms c hc hg u hs t ht).2.2.2.2
  obtain ⟨C,hC,h⟩ := finite_remainder hu (Interpolation.parameters hc).2.1 P hv hd hp
  obtain ⟨_,_,h₁,h₂,_⟩ := drive_blend_cost c hc hg
  refine ⟨C,hC,fun T hT => ⟨(h T hT).trans_eq ?_,?_⟩⟩
  · exact congrArg (fun v => v+C/T) h₁
  · exact add_le_add_left (h₁.symm.trans_le h₂) _

end Transport.Proofs
end
