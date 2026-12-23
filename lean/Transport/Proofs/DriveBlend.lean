/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DriveLow
public import Transport.Proofs.Interpolation
public import Transport.Proofs.ProfileIntegrals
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

open Drive

lemma upper_den (c : Params) : (B2.profile 1).den (upper c) = 16/5 := by
  norm_num [Profile.den,Fixture.profile,upper,B2]

lemma blend_position (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) :
    let x := (c.G-57/20)/(7/20)
    x ∈ Ioc (0:ℝ) 1 ∧ c.G = (1-x)*(57/20)+x*(16/5) := by
  refine ⟨⟨div_pos (sub_pos.mpr hg.1) (by norm_num),
    (div_le_one (by norm_num)).mpr (by linarith only [hg.2])⟩,by ring⟩

lemma slope_blend (c : Params) (h : c.G = (1-ρ)*(57/20)+ρ*(16/5)) (x : ℝ) :
    (blend ρ).densitySlope c x = (1-ρ)*(blend 0).densitySlope (lower c) x +
      ρ*(B2.profile 1).densitySlope (upper c) x ∧
    (blend ρ).pvSlope c x = (1-ρ)*(blend 0).pvSlope (lower c) x +
      ρ*(B2.profile 1).pvSlope (upper c) x := by
  simp only [Profile.densitySlope,Profile.pvSlope,blend,Fixture.profile,lower,upper,h,
    series_scale B2.a ρ,series_scale B2.b ρ,series_scale B2.a 0,series_scale B2.b 0]
  constructor <;> ring

end DriveEstimates
open DriveEstimates Channel Master

theorem drive_blend_data (c : Params) (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) :
    let ρ := (c.G-57/20)/(7/20)
    let P := Drive.blend ρ
    let A := Drive.blend 0
    let B := B2.profile 1
    ρ ∈ Ioc (0:ℝ) 1 ∧ P.Valid ∧
    (∀ x, P.densitySlope c x = (1-ρ)*A.densitySlope (Drive.lower c) x +
        ρ*B.densitySlope (Drive.upper c) x ∧
      P.pvSlope c x = (1-ρ)*A.pvSlope (Drive.lower c) x +
        ρ*B.pvSlope (Drive.upper c) x ∧ P.weight x = B.weight x) ∧
    P.lam = (1-ρ)*A.lam + ρ*B.lam ∧ P.γ = ρ^2*B.γ ∧
    (∫ x in (0:ℝ)..1, P.densitySlope c x) = -c.G ∧
    (∫ x in (0:ℝ)..1, P.pvSlope c x) = c.G ∧
    P.den c = ρ*B.den (Drive.upper c) ∧ 0 < P.den c := by
  intro ρ P A B
  obtain ⟨hρ,hg'⟩ := blend_position hg
  have hv : P.Valid := Interpolation.valid ρ
  obtain ⟨h₁,h₂,_⟩ := profile_integrals c P hv
  have hd : P.den c = ρ*(16/5) := Interpolation.denominator c ρ hg'
  refine ⟨hρ,hv,?_,?_,rfl,h₁,h₂,?_,?_⟩
  · intro x
    exact ⟨(slope_blend c hg' x).1,(slope_blend c hg' x).2,rfl⟩
  · simp only [P,A,B,Drive.blend,Fixture.profile]
    ring
  · rw [hd, show B.den (Drive.upper c) = 16/5 from upper_den c]
  · rw [hd]
    exact mul_pos hρ.1 (by norm_num)

theorem drive_blend_cost (c : Params) (hc : B2.At c c.G)
    (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) :
    let ρ := (c.G-57/20)/(7/20)
    let P := Drive.blend ρ
    let B := B2.profile 1
    let d := B.den (Drive.upper c)
    let V := B.cost
    P.cost = ρ^2*V ∧
    P.cost + P.γ*c.G^2/(4*c.D) = ρ^2*V + ρ^2*B.γ*c.G^2/(4*c.D) ∧
    P.objective c - 1 = ρ*(V/(c.G*d)+B.γ*c.G/(4*c.D*d)) ∧
    P.objective c - 1 ≤ ρ*((16/5)/c.G)*((B2.exactValue:ℝ)-1) ∧
    (B2.exactValue:ℝ)-1 = V/((16/5)*d)+B.γ*(16/5)/(4*c.D*d) := by
  intro ρ P B d V
  have hρ : ρ ∈ Ioc (0:ℝ) 1 := (blend_position hg).1
  have hρ' := hρ.1
  have hG := c.drop_pos
  have hD := c.diff_pos
  have hd : d = 16/5 := upper_den c
  have hd' : 0 < d := by rw [hd]; norm_num
  have hx : P.den c = ρ*d := (drive_blend_data c hg).2.2.2.2.2.2.2.1
  have hcost : P.cost = ρ^2*V := Interpolation.cost ρ
  have hγ : P.γ = ρ^2*B.γ := rfl
  have he : P.objective c ≤ 1 + ρ*((16/5)/c.G)*((B2.exactValue:ℝ)-1) :=
    Interpolation.objective hc hρ' hg.2 (blend_position hg).2
  refine ⟨hcost,by rw [hcost,hγ],?_,by linarith only [he],?_⟩
  · rw [Profile.objective,hcost,hγ,hx,add_sub_cancel_left]
    field_simp
  · have hu : B.objective (Drive.upper c) = ↑B2.exactValue :=
      (scaled_objective B2 (stored_arithmetic B2 (by simp)) (Drive.upper c) 1
        zero_lt_one (by rw [one_mul]; exact Interpolation.upper_at hc)).2
    rw [← hu,Profile.objective,add_sub_cancel_left]
    change (V+B.γ*(16/5)^2/(4*c.D))/((16/5)*d) = _
    field_simp

end Transport.Proofs
end
