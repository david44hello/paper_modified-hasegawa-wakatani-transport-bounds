/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DriveBlend
public import Transport.Proofs.ApplyB2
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

def cross (c : Params) (P : Profile) (u : Fields) : Field :=
  (radialWeight (densityWeight c P) (fluct c u.n) +
    radialWeight (pvWeight c P) (fluct c (u.ζ-u.n))) * (-dy u.φ)

lemma cross_regular (hu : Test c u) (P : Profile) : Regular (cross c P u) := by
  have hU : Continuous (densityWeight c P) :=
    (continuous_const.mul (continuous_const.add (series_cont P.a))).add continuous_const
  have hV : Continuous (pvWeight c P) :=
    continuous_const.mul (continuous_const.add (series_cont P.b))
  have ha := radial_regular hU (fluct_regular hu.n.cont c)
  have hb := radial_regular hV (fluct_regular hu.q.cont c)
  unfold cross
  apply Regular.prod
  · exact ha.add hb
  · exact hu.p.dy.neg.cont

lemma cross_identity (c : Params) (u : Fields)
    (h : c.G = (1-ρ)*(57/20)+ρ*(16/5)) :
    cross c (blend ρ) u = (1-ρ) • cross (lower c) (blend 0) u +
      ρ • cross (upper c) (B2.profile 1) u := by
  funext t x y
  obtain ⟨hn,hq⟩ := slope_blend c h x
  have hl : (blend ρ).lam = (1-ρ)*(blend 0).lam + ρ*(B2.profile 1).lam := by
    simp only [blend,Fixture.profile]; ring
  simp only [cross,densityWeight,pvWeight,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    radialWeight,hn,hq,hl]
  simp only [blend,Fixture.profile,lower,upper,fluct,zonal]
  ring

lemma cross_mean (hu : Test c u) (ht : 0 ≤ t)
    (h : c.G = (1-ρ)*(57/20)+ρ*(16/5)) :
    mean c (cross c (blend ρ) u) t =
      (1-ρ)*mean c (cross (lower c) (blend 0) u) t +
        ρ*mean c (cross (upper c) (B2.profile 1) u) t := by
  have h₀ : Test (lower c) u := ⟨hu.p,hu.n,hu.pp,hu.pn,hu.wp,hu.wn,hu.wz⟩
  have h₁ : Test (upper c) u := ⟨hu.p,hu.n,hu.pp,hu.pn,hu.wp,hu.wn,hu.wz⟩
  have ha := cross_regular h₀ (blend 0)
  have hb := cross_regular h₁ (B2.profile 1)
  rw [cross_identity c u h, regular_add (ha.scale _) (hb.scale _) c ht, mean_smul,mean_smul]

lemma form_parts (c : Params) (u : Fields) (P : Profile) (t : ℝ)
    (hE : P.aE = B2.aE) (hQ : P.aQ = B2.aQ) (hp : P.cφ = 1) (hz : P.cζ = 0)
    (hw : P.p = (B2.profile 1).p) :
    P.form c u t = dissipation c u t + P.γ*(B2.profile 1).variance c u t +
      2*mean c (cross c P u) t := by
  have hv : P.variance c u t = (B2.profile 1).variance c u t := by
    unfold Profile.variance Profile.weight
    rw [hw]
  unfold Profile.form
  simp only [hp,hz,one_mul,one_smul,zero_mul,add_zero,hv]
  unfold cross densityWeight pvWeight dissipation Lifted.w normSq
  rw [hE,hQ]
  ring

lemma form_identity (hu : Test c u) (ht : 0 ≤ t) (h : c.G = (1-ρ)*(57/20)+ρ*(16/5)) :
    (blend ρ).form c u t =
      (1-ρ)*(blend 0).form (lower c) u t + ρ*(B2.profile 1).form (upper c) u t -
        ρ*(1-ρ)*(B2.γ:ℝ)*(B2.profile 1).variance c u t := by
  have hp : (B2.cφ:ℝ) = 1 := by norm_num [B2]
  have hz : (B2.cζ:ℝ) = 0 := by norm_num [B2]
  rw [form_parts c u (blend ρ) t rfl rfl hp hz rfl,
    form_parts (lower c) u (blend 0) t rfl rfl hp hz rfl,
    form_parts (upper c) u (B2.profile 1) t rfl rfl hp hz rfl,cross_mean hu ht h]
  let W := (B2.profile 1).variance c u t
  let A := mean c (cross (lower c) (blend 0) u) t
  let B := mean c (cross (upper c) (B2.profile 1) u) t
  let D := dissipation c u t
  change D+ρ^2*B2.γ*W+2*((1-ρ)*A+ρ*B) =
    (1-ρ)*(D+0^2*B2.γ*W+2*A)+ρ*(D+B2.γ*W+2*B)-ρ*(1-ρ)*B2.γ*W
  ring

end DriveEstimates
open DriveEstimates Channel Master

theorem drive_blend_forms (c : Params) (hc : B2.At c c.G)
    (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) :
    let ρ := (c.G-57/20)/(7/20)
    let Q := (Drive.blend ρ).form c u t
    let Q₀ := (Drive.blend 0).form (Drive.lower c) u t
    let Q₁ := (B2.profile 1).form (Drive.upper c) u t
    let W := (B2.profile 1).variance c u t
    Q = (1-ρ)*Q₀ + ρ*Q₁ - ρ*(1-ρ)*(B2.γ:ℝ)*W ∧
    Q = (1-ρ)*(Q₀-ρ*(B2.γ:ℝ)*W)+ρ*Q₁ ∧
    0 ≤ Q₀-ρ*(B2.γ:ℝ)*W ∧ 0 ≤ Q₁ ∧ 0 ≤ Q := by
  intro ρ Q Q₀ Q₁ W
  obtain ⟨hr,heq⟩ := blend_position hg
  have h₁ : Q = (1-ρ)*Q₀ + ρ*Q₁ - ρ*(1-ρ)*(B2.γ:ℝ)*W :=
    form_identity (test_of_spatial hu) ht heq
  have h₂ : Q = (1-ρ)*(Q₀-ρ*(B2.γ:ℝ)*W)+ρ*Q₁ := by rw [h₁]; ring
  have he := (Interpolation.parameters hc).2.1
  have hv := (fixture_valid B2 (by simp) 1).1
  have h₃ : 0 ≤ Q₁ := master_extension (Drive.upper c) he _ hv
    (blocks_B2 _ (Interpolation.upper_at hc)) u hu t ht
  have hb := drive_variance_reserve c hc u hu t ht
  have hw : 0 ≤ Q₀-ρ*(B2.γ:ℝ)*W := by
    let Z := normSq c (SkewFlux.q c u) t
    have hz : 0 ≤ Z := normSq_nonneg _ _ _
    have h₄ : 1/100000*Z ≤ Q₀ := hb.2.2.2.2.1
    have h₅ : (B2.γ:ℝ)*W ≤ 1/100000*Z := hb.2.2.2.2.2
    rw [sub_nonneg,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₅ hr.1.le).trans
      ((mul_le_of_le_one_left (by positivity) hr.2).trans h₄)
  refine ⟨h₁,h₂,hw,h₃,?_⟩
  rw [h₂]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hw) (mul_nonneg hr.1.le h₃)

end Transport.Proofs
end
