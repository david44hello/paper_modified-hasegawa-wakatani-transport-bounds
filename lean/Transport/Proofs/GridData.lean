/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.IntegerMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transport.Proofs.Grid
open RationalTest

/-- Uniform bounds on the weights used inside a rounded multiplication.
The direct terms multiply the spectrum, and the other terms multiply
the reciprocal spectrum or its square. -/
def small (f : Fixture) : Bool := decide (
    |f.aE*f.ν| ≤ 1 ∧ |f.aQ*f.ν| ≤ 1 ∧ |f.cζ*f.ν| ≤ 1 ∧
    |f.aE*f.cφ*f.α| ≤ 1000 ∧ |f.cζ*f.α| ≤ 1000 ∧ |f.aE*f.α*(1+f.cφ)| ≤ 2000 ∧
    |f.aE| * size f.a + |-f.aE*f.G+f.lam/2| ≤ 256 ∧
    |f.aQ| * size f.b + |f.aQ*f.G| ≤ 256)

def Ready (f : Fixture) : Prop := exactData f = true ∧ small f = true

def S : ℝ := scale

lemma positive : 0 < S := by norm_num [S,scale]

lemma units_real {x : ℚ} (h : exactUnits x = true) : (units x:ℝ) = S*x := by
  have h' := of_decide_eq_true h
  unfold S
  exact_mod_cast h'

lemma harmonics_real {w : ℚ} {a : List (ℕ × ℚ)} (h : harmonicsExact w a = true) (i j : ℕ) :
    (harmonics w a i j : ℝ) = S*((w:ℝ)*cosEntry (scaleHarmonics 1 a) i j) := by
  induction a with
  | nil => simp [harmonics,cosEntry,scaleHarmonics]
  | cons e a ih =>
    simp only [harmonicsExact,List.all_cons,Bool.and_eq_true] at h
    specialize ih h.2
    have hu := units_real h.1
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] at hu
    simp only [harmonics,cosEntry,scaleHarmonics,List.map_cons,List.sum_cons,
      Int.cast_add,Int.cast_sub,one_mul] at ih ⊢
    rw [ih]
    split_ifs <;> simp only [Int.cast_zero,hu] <;> ring

structure Coefficients (f : Fixture) (P : Profile) (c : Params) : Prop where
  dn : (units (f.aE*f.ν):ℝ) = S*(P.aE*c.D)
  dq : (units (f.aQ*f.ν):ℝ) = S*(P.aQ*c.D)
  an : (units (f.aE*f.α):ℝ) = S*(P.aE*c.α)
  dk : (units (f.aE*f.cφ*f.ν):ℝ) = S*(P.aE*P.cφ*c.D)
  ak : (units (f.aE*f.cφ*f.α):ℝ) = S*(P.aE*P.cφ*c.α)
  dz : (units (f.cζ*f.ν):ℝ) = S*(P.cζ*c.D)
  az : (units (f.cζ*f.α):ℝ) = S*(P.cζ*c.α)
  ax : (units (f.aE*f.α*(1+f.cφ)):ℝ) = S*(P.aE*c.α*(1+P.cφ))
  gamma : (units f.γ:ℝ) = S*P.γ
  weight : ∀ i j, (harmonics f.γ f.p i j:ℝ) = S*(P.γ*cosEntry P.p i j)
  speed_eq : ∀ x i j, (speed f x i j:ℝ) = S*Parity.speed P c x i j
  dn_le : |P.aE*c.D| ≤ 1
  dq_le : |P.aQ*c.D| ≤ 1
  dz_le : |P.cζ*c.D| ≤ 1
  ak_le : |P.aE*P.cφ*c.α| ≤ 1000
  az_le : |P.cζ*c.α| ≤ 1000
  ax_le : |P.aE*c.α*(1+P.cφ)| ≤ 2000
  speed_le : ∀ x i j, |Parity.speed P c x i j| ≤ 256

private lemma speed_bound {a : Harmonics} {w g : ℝ}
    (h : |w| * amplitude a + |g| ≤ 256) (i j : ℕ) :
    |w*cosEntry a i j + (if i = j then g else 0)| ≤ 256 := by
  have ha : |cosEntry a i j| ≤ amplitude a :=
    (Finset.single_le_sum (f := fun m => |cosEntry a i m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (row_bound a (j+1) i)
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans h)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  · split
    · exact le_rfl
    · simp

lemma coefficients (f : Fixture) (c : Params) (hc : f.At c f.G) (h : Ready f) :
    Coefficients f (f.profile 1) c := by
  obtain ⟨hx,hs⟩ := h
  simp only [exactData,Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdn,hdq⟩,han⟩,hdk⟩,hak⟩,hdz⟩,haz⟩,hax⟩,hg⟩,hu⟩,hv⟩,ha⟩,hb⟩,hp⟩ := hx
  simp only [small,decide_eq_true_eq] at hs
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hs
  obtain ⟨_,hD,hα,_,hG⟩ := hc
  constructor
  · simpa [Fixture.profile,hD] using units_real hdn
  · simpa [Fixture.profile,hD] using units_real hdq
  · simpa [Fixture.profile,hα] using units_real han
  · simpa [Fixture.profile,hD] using units_real hdk
  · simpa [Fixture.profile,hα] using units_real hak
  · simpa [Fixture.profile,hD] using units_real hdz
  · simpa [Fixture.profile,hα] using units_real haz
  · simpa [Fixture.profile,hα] using units_real hax
  · exact units_real hg
  · exact harmonics_real hp
  · intro x i j
    simp only [speed,Parity.speed,Fixture.profile,hG,one_mul]
    split_ifs <;> simp only [Int.cast_add,Int.cast_zero,harmonics_real ha,harmonics_real hb,
      units_real hu,units_real hv,Rat.cast_mul,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
      <;> ring
  · simp only [Fixture.profile,hD]; exact_mod_cast h₁
  · simp only [Fixture.profile,hD]; exact_mod_cast h₂
  · simp only [Fixture.profile,hD]; exact_mod_cast h₃
  · simp only [Fixture.profile,hα]; exact_mod_cast h₄
  · simp only [Fixture.profile,hα]; exact_mod_cast h₅
  · simp only [Fixture.profile,hα]; exact_mod_cast h₆
  · intro x i j
    simp only [Parity.speed,Fixture.profile,hG,one_mul]
    split
    · apply speed_bound _ i j
      rw [← size_real]
      exact_mod_cast h₇
    · apply speed_bound _ i j
      rw [← size_real]
      exact_mod_cast h₈

end Transport.Proofs.Grid
end
