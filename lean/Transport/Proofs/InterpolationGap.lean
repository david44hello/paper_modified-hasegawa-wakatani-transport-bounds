/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.CoupledRate
public import Transport.Defs.Master
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Interpolation
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

def ratio : ℝ := (B2.aQ:ℝ) / ((B2.aE:ℝ) + B2.aQ)

lemma ratio_range : ratio ∈ Ioo (0:ℝ) 1 := by
  norm_num [ratio, B2]

lemma parameters (hc : B2.At c c.G) :
    c.D = 1/1000 ∧ c.μ = c.D ∧ c.α = 10 ∧ c.Ly = 2*π := by
  refine ⟨?_, hc.1.trans hc.2.1.symm, ?_, hc.2.2.2.1⟩
  · simpa [B2] using hc.2.1
  · simpa [B2] using hc.2.2.1

/-- The two lowest integer modes are checked separately. In the remaining
range the polynomial in the squared frequency minus nine has positive coefficients. -/
lemma lattice_margin (m : ℕ) (hm : 1 ≤ m) :
    let t := (m:ℝ)^2
    let s := 493/50 + t
    816*t ≤ 4*(1-ratio)*s*(1+ratio*s)*(1+s) := by
  rcases m with _ | _ | _ | m
  · exact False.elim (by cases hm)
  · norm_num [ratio,B2]
  · norm_num [ratio,B2]
  dsimp only
  have hm' : 3 ≤ ((m+1+1+1 : ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have ht : 9 ≤ ((m+1+1+1 : ℕ):ℝ)^2 := by nlinarith
  let x := ((m+1+1+1 : ℕ):ℝ)^2 - 9
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  have eq : ((m+1+1+1 : ℕ):ℝ)^2 = 9+x := by unfold x; ring
  rw [eq, ← sub_nonneg,show ratio = 265863940/597751037 by norm_num [ratio,B2]]
  ring_nf
  positivity

lemma spectral_floor (i : ℕ) (k : ℝ) : 493/50 + k^2 ≤ spectrum (i+1) k := by
  have hπ : 493/50 ≤ π^2 := by nlinarith [Real.pi_gt_d4]
  unfold spectrum
  apply add_le_add_left
  exact hπ.trans (pow_le_pow_left₀ Real.pi_pos.le
    (le_mul_of_one_le_left Real.pi_pos.le (show (1:ℝ) ≤ ↑(i+1) by simp)) 2)

lemma determinant_margin (hc : B2.At c c.G) (i m : ℕ) (hm : 1 ≤ m) :
    (57/20:ℝ)^2 * (m:ℝ)^2 ≤
      (499/500:ℝ)^2 * (4*dissDet c.D c.α ratio (spectrum (i+1) m)) := by
  obtain ⟨hD,_,ha,_⟩ := parameters hc
  let s := spectrum (i+1) (m:ℝ)
  let a := 493/50 + (m:ℝ)^2
  have hs : a ≤ s := spectral_floor i m
  have h0 : 0 ≤ a := by unfold a; positivity
  have h1 := h0.trans hs
  have hr := ratio_range.1
  have hr' := sub_pos.mpr ratio_range.2
  have hh : 10*(1+a) ≤ 1/1000*s^2+10*(1+s) := by linarith [sq_nonneg s]
  rw [hD,ha,determinant_factor]
  calc
    _ ≤ (499/500:ℝ)^2 * (1/100 * (816*(m:ℝ)^2)) := by linarith only [sq_nonneg (m:ℝ)]
    _ ≤ (499/500:ℝ)^2 * (1/100 * (4*(1-ratio)*a*(1+ratio*a)*(1+a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lattice_margin m hm)
        (by norm_num)) (sq_nonneg _)
    _ = (499/500:ℝ)^2 * (4*((1-ratio)*(1/1000)*a*(1+ratio*a)*(10*(1+a)))) := by ring
    _ ≤ (499/500:ℝ)^2 * (4*((1-ratio)*(1/1000)*s*(1+ratio*s)*
        (1/1000*s^2+10*(1+s)))) := by gcongr

end Transport.Proofs.Interpolation
