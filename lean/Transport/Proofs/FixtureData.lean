/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Master
import Transport.Proofs.Arithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set
namespace Transport.Proofs

theorem stored_arithmetic (f : Fixture) (hf : f ∈ [B1,B2,B3,B4,B5]) : f.Arithmetic := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := fixture_arithmetic
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;> assumption

private lemma indices (f : Fixture) (hf : f ∈ [B1,B2,B3,B4,B5]) (s : ℝ) :
    harmonicsValid (scaleHarmonics s f.a) ∧ harmonicsValid (scaleHarmonics s f.b) ∧
      harmonicsValid (scaleHarmonics 1 f.p) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [B1,B2,B3,B4,B5,harmonicsValid,scaleHarmonics,List.nodup_cons]

private lemma series_lower (a : List (ℕ × ℚ)) (x : ℝ) :
    -(((a.map (fun u => |u.2|)).sum : ℚ) : ℝ) ≤ cosSeries (scaleHarmonics 1 a) x := by
  induction a with
  | nil => simp [cosSeries,scaleHarmonics]
  | cons e tail ih =>
    have h := mul_le_mul_of_nonneg_left
      (Real.abs_cos_le_one ((e.1:ℝ)*π*x)) (abs_nonneg (e.2:ℝ))
    rw [← abs_mul,mul_one] at h
    simp only [cosSeries,scaleHarmonics,List.map_cons,List.sum_cons,
      Rat.cast_add,Rat.cast_abs,one_mul] at ih ⊢
    linarith only [ih,(abs_le.mp h).1]

theorem fixture_valid (f : Fixture) (hf : f ∈ [B1, B2, B3, B4, B5]) (s : ℝ) :
    (f.profile s).Valid ∧ 0 < (f.floor:ℝ) ∧
      ∀ x ∈ Icc (0:ℝ) 1, (f.floor:ℝ) ≤ (f.profile s).weight x := by
  obtain ⟨_,_,_,hE,hQ,hφ,hζ,hγ,_,hmin,hflo,_⟩ := stored_arithmetic f hf
  obtain ⟨h1,h2,h3⟩ := indices f hf s
  have hmp : 0 < (f.floor:ℝ) := by exact_mod_cast hmin
  have hl (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : (f.floor:ℝ) ≤ (f.profile s).weight x := by
    change (f.floor:ℝ) ≤ 1 + cosSeries (scaleHarmonics 1 f.p) x
    have h : (f.floor:ℝ) ≤ 1 - (((f.p.map (fun u => |u.2|)).sum : ℚ) : ℝ) := by
      exact_mod_cast hflo
    linarith only [h,series_lower f.p x]
  refine ⟨?_,hmp,hl⟩
  unfold Profile.Valid
  refine ⟨?_,?_,?_,?_,?_,h1,h2,h3,Or.inr ⟨_,hmp,hl⟩⟩ <;>
    simp only [Fixture.profile] <;> exact_mod_cast (by assumption)

lemma cost_scaled (s : ℝ) (a : List (ℕ × ℚ)) :
    cosCost (scaleHarmonics s a) = s^2*(slopeCost a:ℝ) := by
  induction a with
  | nil => simp [cosCost,scaleHarmonics,slopeCost]
  | cons e tail ih =>
    simp only [cosCost,scaleHarmonics,slopeCost,List.map_cons,List.sum_cons,
      Rat.cast_div,Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat,mul_pow] at ih ⊢
    linarith only [ih]

theorem scaled_objective (f : Fixture) (hf : f.Arithmetic) (c : Params) (s : ℝ)
    (hs : 0 < s) (hc : f.At c (s*(f.G:ℝ))) :
    (f.profile s).den c = c.G ∧ (f.profile s).objective c = (f.exactValue:ℝ) := by
  obtain ⟨hg,hν,_,_,_,_,_,_,hd,_,_,hobj,_⟩ := hf
  obtain ⟨_,hD,_,_,hG⟩ := hc
  have h₁ : (f.profile s).den c = c.G := by
    have h : ((f.aE:ℝ)+f.aQ)*f.G-f.lam = (f.G:ℝ) := by
      unfold Fixture.den at hd
      exact_mod_cast hd
    simp only [Profile.den,Fixture.profile,hG]
    linarith only [congrArg (s * ·) h]
  have h₂ : 0 < (f.G:ℝ) := by exact_mod_cast hg
  have h₃ : 0 < (f.ν:ℝ) := by exact_mod_cast hν
  refine ⟨h₁, ?_⟩
  rw [Profile.objective, h₁, hG, hD, ← hobj,Fixture.objective, hd]
  simp only [Profile.cost,Fixture.profile,cost_scaled,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
  field_simp

end Transport.Proofs
end
