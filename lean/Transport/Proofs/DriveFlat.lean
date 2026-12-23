/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DriveLattice
public import Transport.Proofs.SkewFlux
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

/-- The constant vorticity transport vanishes for a spatial test without
using an evolution equation at the auxiliary drive. -/
lemma spatial_transport (hu : Test c u) (ht : 0 ≤ t) :
    mean c ((u.ζ-u.n)*dy u.φ) t = flux c u t := by
  have hp := hu.p
  have hper := hu.pp
  have h₁ {f : Field} (hf : smooth f) (pf : PeriodicY c f) : mean c (dy f * f) t = 0 := by
    have h := parts_y hf hf pf pf ht
    rw [mul_comm f] at h
    linarith
  have hx : mean c (dx (dy u.φ) * dx u.φ) t = mean c (dy (dx u.φ) * dx u.φ) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,hp.dxdy ht (Ioo_subset_Icc_self hx) y]
  have hz : mean c (u.ζ * dy u.φ) t = 0 := by
    rw [mul_comm u.ζ, Fields.ζ,green hp.dy hp hper.dy hper (hu.wp.dy.mul _) ht,hx,
      h₁ hp.dx hper.dx,h₁ hp.dy hper.dy]
    norm_num
  rw [sub_mul,mean_sub (hu.z.mul hp.dy) (hu.n.mul hp.dy) c ht,hz,zero_sub,flux,mean_neg]

lemma constant_mixed (hu : Test c u) (ht : 0 ≤ t) (A B : ℝ) :
    mean c ((radialWeight (fun _ => A) (fluct c u.n) +
      radialWeight (fun _ => B) (fluct c (u.ζ-u.n)))*(-dy u.φ)) t = (A-B)*flux c u t := by
  have hn := fluct_regular hu.n.cont c
  have hq := fluct_regular hu.q.cont c
  change mean c ((A • fluct c u.n + B • fluct c (u.ζ-u.n))*(-dy u.φ)) t = _
  rw [mul_neg,mean_neg,add_mul,smul_mul_assoc,smul_mul_assoc,
    regular_add ((hn.prod hu.p.dy.cont).scale A) ((hq.prod hu.p.dy.cont).scale B) c ht,
    mean_smul,mean_smul,SpectralFlux.projected_velocity hu hu.n.cont ht,
    SpectralFlux.projected_velocity hu hu.q.cont ht,spatial_transport hu ht,flux,mean_neg]
  ring

lemma series_scale (a : List (ℕ × ℚ)) (ρ x : ℝ) :
    cosSeries (scaleHarmonics ρ a) x = ρ * cosSeries (scaleHarmonics 1 a) x := by
  induction a with
  | nil => simp [cosSeries,scaleHarmonics]
  | cons e a ih =>
    simp only [cosSeries,scaleHarmonics,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

lemma flat_slopes (c : Params) :
    (Drive.flat c).densitySlope c = (fun _ => -c.G) ∧
    (Drive.flat c).pvSlope c = (fun _ => c.G) := by
  constructor <;> funext x <;>
    simp only [Drive.flat,Drive.blend,Fixture.profile,Profile.densitySlope,Profile.pvSlope,
      series_scale _ 0,zero_mul,add_zero]

lemma flat_form (hu : Test c u) (ht : 0 ≤ t) :
    (Drive.flat c).form c u t =
      Drive.dissipation c u t - Drive.total*c.G*flux c u t := by
  have hp : (Drive.flat c).cφ = 1 := by norm_num [Drive.flat,Drive.blend,Fixture.profile,B2]
  have hz : (Drive.flat c).cζ = 0 := by norm_num [Drive.flat,Drive.blend,Fixture.profile,B2]
  have hg : (Drive.flat c).γ = 0 := by simp [Drive.flat,Drive.blend]
  unfold Profile.form
  simp only [(flat_slopes c).1,(flat_slopes c).2,hp,hz,hg,one_mul,one_smul,zero_mul,add_zero]
  rw [constant_mixed hu ht]
  change (B2.aE:ℝ)*_ + (B2.aQ:ℝ)*c.D*_ +
    2*((B2.aE*(-c.G)+Drive.total*c.G/2-B2.aQ*c.G)*flux c u t) = _
  unfold Drive.dissipation Lifted.w normSq Drive.total
  ring

lemma lower_profile (c : Params) : Drive.blend 0 = Drive.flat (Drive.lower c) := by
  simp [Drive.flat,Drive.lower,Drive.blend]

end DriveEstimates
open DriveEstimates Channel Master

theorem drive_lower_identity (c : Params) (hc : B2.At c c.G)
    (u : Fields) (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let P := Drive.blend 0
    let C := Drive.lower c
    (∀ x, P.densitySlope C x = -57/20 ∧ P.pvSlope C x = 57/20) ∧
    P.lam = Drive.total*(57/20) ∧ P.γ = 0 ∧ P.den C = 0 ∧
    P.form C u t = Drive.dissipation c u t - Drive.total*(57/20)*flux c u t := by
  intro P C
  have hp : P = Drive.flat C := lower_profile c
  have hus : Test C u := test_of_spatial (show SpatialTest C u from hu)
  refine ⟨?_,?_,?_,Interpolation.lower_den c,?_⟩
  · intro x
    rw [hp,(flat_slopes C).1,(flat_slopes C).2]
    simp [C,Drive.lower,neg_div]
  · rw [hp]; rfl
  · simp [P,Drive.blend]
  · rw [hp,flat_form hus ht]
    rfl

end Transport.Proofs
end
