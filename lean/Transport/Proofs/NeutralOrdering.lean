/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralContinuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Proofs
namespace Stability
open Neutral

variable {c : Params} {r s t k R h : ℝ} {j m : ℕ}

def base := 1+π^2
def tone (x : ℝ) := lead (spectrum 1 x) x
def pivot (x y : ℝ) := x^2*y^2*(x^2+y^2+3*base)

lemma base_pos : 0 < base := by unfold base; positivity

lemma tone_pos {x : ℝ} (hx : 0 < x) : 0 < tone x :=
  lead_pos (Near.spectral_pos le_rfl _) hx

lemma tone_sq {x : ℝ} (hx : 0 < x) : tone x ^ 2 = (base+x^2)^3/x^2 := by
  rw [tone,lead,div_pow,mul_pow,Real.sq_sqrt (by unfold spectrum; positivity)]
  simp only [spectrum,Nat.cast_one,one_mul,base]
  ring

lemma pivot_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (tone y^2-tone x^2)*(x^2*y^2) = (y^2-x^2)*(pivot x y-base^3) := by
  rw [tone_sq hx,tone_sq hy,pivot]
  field_simp
  ring

lemma tone_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    tone x < tone y ↔ base^3 < pivot x y := by
  have hy := hx.trans hxy
  have h₁ : 0 < y^2-x^2 := by nlinarith
  have h₂ : 0 < x^2*y^2 := by positivity
  have he := pivot_identity hx hy
  rw [← pow_lt_pow_iff_left₀ (tone_pos hx).le (tone_pos hy).le (by decide : 2 ≠ 0),
    ← sub_pos,← mul_pos_iff_of_pos_right h₂,he,mul_pos_iff_of_pos_left h₁,sub_pos]

lemma tone_gt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    tone y < tone x ↔ pivot x y < base^3 := by
  have hy := hx.trans hxy
  have h₁ : 0 < y^2-x^2 := by nlinarith
  have h₂ : 0 < x^2*y^2 := by positivity
  have he := pivot_identity hx hy
  rw [← pow_lt_pow_iff_left₀ (tone_pos hy).le (tone_pos hx).le (by decide : 2 ≠ 0),
    ← sub_pos,← mul_pos_iff_of_pos_right h₂,← neg_sub,neg_mul,he,← mul_neg,
    mul_pos_iff_of_pos_left h₁,neg_sub,sub_pos]

lemma tone_eq {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    tone x = tone y ↔ pivot x y = base^3 := by
  exact ⟨fun h => le_antisymm (le_of_not_gt fun h' => ((tone_lt hx hxy).mpr h').ne h)
    (le_of_not_gt fun h' => ((tone_gt hx hxy).mpr h').ne h.symm),
    fun h => le_antisymm (le_of_not_gt fun h' => ((tone_gt hx hxy).mp h').ne h)
      (le_of_not_gt fun h' => ((tone_lt hx hxy).mp h').ne h.symm)⟩

lemma pivot_strict {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : x ≤ u) (hv : y ≤ v) (hlt : x < u ∨ y < v) :
    pivot x y < pivot u v := by
  have hb := base_pos
  have ht := hx.trans_le hu
  have hw := hy.trans_le hv
  unfold pivot
  refine mul_lt_mul_of_pos_of_nonneg' ?_ (by gcongr) (by positivity) (by positivity)
  rcases hlt with h|h
  · exact mul_lt_mul_of_pos_of_nonneg' (by gcongr) (by gcongr) (by positivity) (by positivity)
  · exact mul_lt_mul_of_pos_of_nonneg (by gcongr) (by gcongr) (by positivity) (by positivity)

lemma pivot_center : pivot (√stationary) (√stationary) = base^3 := by
  rw [pivot,Real.sq_sqrt stationary_pos.le]
  unfold stationary base
  ring

end Stability
end Transport.Proofs
