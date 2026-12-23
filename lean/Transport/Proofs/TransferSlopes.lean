/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ProfileIntegrals
public import Transport.Defs.DriveTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set
open scoped Topology
namespace Transport.Proofs

namespace Retarget
open DriveTransfer

lemma valid_slopes {a : Harmonics} (ha : harmonicsValid a) (t : ℝ) :
    harmonicsValid (slopes t a) := by
  constructor
  · simpa only [slopes, List.map_map, Function.comp_def] using ha.1
  · intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact ha.2 v hv

lemma scale_series (a : Harmonics) (t x : ℝ) :
    cosSeries (slopes t a) x = t*cosSeries a x := by
  induction a with
  | nil => simp [slopes,cosSeries]
  | cons e a ih =>
    simp only [slopes,List.map_cons,Master.series_cons] at ih ⊢
    rw [ih]
    ring

lemma slope_cost (t : ℝ) {f g : ℝ → ℝ} (h : ∀ x, g x = t*f x) :
    Lifted.cost g = t^2*Lifted.cost f := by
  unfold Lifted.cost
  simp_rw [h, mul_pow]
  exact intervalIntegral.integral_const_mul _ _

end Retarget
open Retarget

theorem transfer_slopes (P : Profile) (c₀ c : Params) (h : P.Valid) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    0 < t ∧ (t ≤ 1 ↔ c.G ≤ c₀.G) ∧ R.Valid ∧
    R.lam = t*P.lam ∧ R.γ = P.γ ∧ R.weight = P.weight ∧
    (∀ x, R.densitySlope c x = t*P.densitySlope c₀ x ∧ R.pvSlope c x = t*P.pvSlope c₀ x) := by
  intro t R
  have ht : 0 < t := div_pos c.drop_pos c₀.drop_pos
  have hg : t*c₀.G = c.G := div_mul_cancel₀ _ c₀.drop_pos.ne'
  obtain ⟨he,hq,hφ,hζ,hγ,ha,hb,hp,hw⟩ := h
  refine ⟨ht,div_le_one c₀.drop_pos,
    ⟨he,hq,hφ,hζ,hγ,valid_slopes ha t,valid_slopes hb t,hp,hw⟩,rfl,rfl,rfl,?_⟩
  intro x
  simp only [R,DriveTransfer.profile,Profile.densitySlope,Profile.pvSlope,scale_series,
    mul_add,mul_neg,hg,and_self]

theorem transfer_integrals (P : Profile) (c₀ c : Params) (h : P.Valid) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    (∫ x in (0:ℝ)..1, R.densitySlope c x) = -c.G ∧
    (∫ x in (0:ℝ)..1, R.pvSlope c x) = c.G ∧
    Lifted.cost (R.densitySlope c) = t^2*Lifted.cost (P.densitySlope c₀) ∧
    Lifted.cost (R.pvSlope c) = t^2*Lifted.cost (P.pvSlope c₀) := by
  intro t R
  obtain ⟨_,_,hv,_,_,_,hs⟩ := transfer_slopes P c₀ c h
  obtain ⟨ha,hb,_⟩ := profile_integrals c R hv
  exact ⟨ha,hb,slope_cost t (fun x => (hs x).1),slope_cost t (fun x => (hs x).2)⟩

theorem transfer_cost (P : Profile) (c₀ c : Params) (h : P.Valid)
    (hD : c.D = c₀.D) (hd : 0 < P.den c₀) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    R.den c = t*P.den c₀ ∧ 0 < R.den c ∧ c.G*R.den c = t^2*(c₀.G*P.den c₀) ∧
    R.aE*Lifted.cost (R.densitySlope c) = t^2*(P.aE*Lifted.cost (P.densitySlope c₀)) ∧
    R.aQ*Lifted.cost (R.pvSlope c) = t^2*(P.aQ*Lifted.cost (P.pvSlope c₀)) ∧
    R.lam*c.G = t^2*(P.lam*c₀.G) ∧
    R.γ*c.G^2/(4*c.D) = t^2*(P.γ*c₀.G^2/(4*c₀.D)) ∧
    R.cost = t^2*P.cost ∧ Combination.numerator c R = t*Combination.numerator c₀ P ∧
    R.objective c = P.objective c₀ := by
  intro t R
  obtain ⟨ht,_,hv,hlam,hγ,_⟩ := transfer_slopes P c₀ c h
  obtain ⟨_,_,ha,hb⟩ := transfer_integrals P c₀ c h
  have hg : t*c₀.G = c.G := div_mul_cancel₀ _ c₀.drop_pos.ne'
  change R.lam = t*P.lam at hlam
  change Lifted.cost (R.densitySlope c) = t^2*Lifted.cost (P.densitySlope c₀) at ha
  change Lifted.cost (R.pvSlope c) = t^2*Lifted.cost (P.pvSlope c₀) at hb
  have he : R.aE = P.aE := rfl
  have hq : R.aQ = P.aQ := rfl
  have den : R.den c = t*P.den c₀ := by
    rw [Profile.den, Profile.den, he, hq, hlam, ← hg]
    ring
  have hden : c.G*R.den c = t^2*(c₀.G*P.den c₀) := by rw [den, ← hg]; ring
  have h₁ : R.aE*Lifted.cost (R.densitySlope c) = t^2*(P.aE*Lifted.cost (P.densitySlope c₀)) := by
    rw [he,ha]; ring
  have h₂ : R.aQ*Lifted.cost (R.pvSlope c) = t^2*(P.aQ*Lifted.cost (P.pvSlope c₀)) := by
    rw [hq,hb]; ring
  have h₃ : R.lam*c.G = t^2*(P.lam*c₀.G) := by rw [hlam, ← hg]; ring
  have h₄ : R.γ*c.G^2/(4*c.D) = t^2*(P.γ*c₀.G^2/(4*c₀.D)) := by rw [hγ,hD,← hg]; ring
  have hc : R.cost = t^2*P.cost := by
    obtain ⟨_,_,_,h₅,h₆⟩ := profile_integrals c R hv
    obtain ⟨_,_,_,h₇,h₈⟩ := profile_integrals c₀ P h
    rw [Lifted.cost, Lifted.cost, h₅, h₇, ← hg] at ha
    rw [Lifted.cost, Lifted.cost, h₆, h₈, ← hg] at hb
    rw [Profile.cost,Profile.cost,he,hq]
    linarith only [congrArg (P.aE * ·) ha, congrArg (P.aQ * ·) hb]
  refine ⟨den, den.symm ▸ mul_pos ht hd, hden, h₁, h₂, h₃, h₄, hc, ?_, ?_⟩
  · rw [Combination.numerator, Combination.numerator, h₁, h₂, h₃, h₄, ← hg]
    have hG := c₀.drop_pos
    field_simp
  · rw [Profile.objective, Profile.objective, hden, hc, h₄, ← mul_add,
      mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]

theorem transfer_fixture (f : Fixture) (t : ℝ) :
    DriveTransfer.profile t (f.profile 1) = f.profile t := by
  simp [DriveTransfer.profile, Fixture.profile, DriveTransfer.slopes, scaleHarmonics,
    List.map_map, Function.comp_def]

end Transport.Proofs
end
