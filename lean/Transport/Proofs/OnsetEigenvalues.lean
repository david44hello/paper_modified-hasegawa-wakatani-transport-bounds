/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetDiagonal
public import Transport.Defs.OnsetSteps
import Mathlib.Tactic.LinearCombination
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
namespace OnsetEstimates
open Onset Near

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

open scoped ComplexConjugate

lemma eigen_iff {A B l : ℝ} {z : ℂ} :
    l ∈ Onset.eigenvalues A B z ↔ (A-l)*(B-l) = ‖z‖^2 := by
  have hc : (A-l)*(B-l) = ‖z‖^2 ↔
      ((A:ℂ)-l)*((B:ℂ)-l) = z*star z := by
    rw [← Complex.ofReal_inj,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_sub,
      Complex.star_def,Complex.mul_conj']
    push_cast
    rfl
  rw [hc]
  constructor
  · rintro ⟨x,y,h,hx,hy⟩
    rcases h with h|h
    · apply mul_right_cancel₀ h
      linear_combination ((B:ℂ)-l)*hx - z*hy
    · apply mul_right_cancel₀ h
      linear_combination ((A:ℂ)-l)*hy - star z*hx
  · intro h
    by_cases hz : z = 0
    · subst z
      simp only [zero_mul,mul_eq_zero,sub_eq_zero,Complex.ofReal_inj] at h
      rcases h with rfl|rfl
      · exact ⟨1,0,.inl one_ne_zero,by simp,by simp⟩
      · exact ⟨0,1,.inr one_ne_zero,by simp,by simp⟩
    exact ⟨z,(l:ℂ)-A,.inl hz,by ring,by linear_combination -h⟩

lemma least_eigenvalue (A B : ℝ) (z : ℂ) :
    IsLeast (Onset.eigenvalues A B z)
      ((A+B-√((A-B)^2+4*‖z‖^2))/2) := by
  have hs := Real.sq_sqrt (show 0 ≤ (A-B)^2+4*‖z‖^2 by positivity)
  constructor
  · rw [eigen_iff]
    linarith only [hs]
  intro l hl
  rw [eigen_iff] at hl
  have he : A+B-2*l ≤ √((A-B)^2+4*‖z‖^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [hl])
  linarith only [he]

lemma trace_lower {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (z : ℂ) :
    ∃ l, IsLeast (Onset.eigenvalues A B z) l ∧ (A*B-‖z‖^2)/(A+B) ≤ l := by
  have hl := least_eigenvalue A B z
  refine ⟨_,hl,(div_le_iff₀ (by positivity)).mpr ?_⟩
  generalize h : (A+B-√((A-B)^2+4*‖z‖^2))/2 = l at hl ⊢
  linarith only [eigen_iff.mp hl.1,sq_nonneg l]

lemma unit_least (z : ℂ) :
    IsLeast (Onset.eigenvalues 1 1 z) (1-√(1-(1-‖z‖^2))) := by
  have hl := least_eigenvalue 1 1 z
  rw [sub_sub_cancel,Real.sqrt_sq (norm_nonneg _)]
  convert hl using 1
  rw [sub_self,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add,Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg _),show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

lemma mixed_norm (c : Params) (r s k g : ℝ) :
    ‖Onset.mixed c r s k g‖^2 = (r*c.D*s^2-(1-r)*c.α)^2 + k^2*g^2/4 := by
  simp only [Onset.mixed,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

lemma det_positive (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) :
    0 < dissDet c.D c.α r s := by
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have h₀ := hr.1
  have h₁ := sub_pos.mpr hr.2
  rw [determinant_factor]
  positivity

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_unit_block (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (s k g : ℝ) (hs : 0 < s) (hk : 0 < k) :
    let z := Onset.unitEntry c r s k g
    let d := 1-‖z‖^2
    ‖Onset.mixed c r s k g‖^2 = (r*c.D*s^2-(1-r)*c.α)^2 + k^2*g^2/4 ∧
    d = Onset.chi c r s * (1-g^2/(modeNL c r s k)^2) ∧
    IsLeast (Onset.eigenvalues 1 1 z) (1-√(1-d)) := by
  intro z d
  refine ⟨mixed_norm c r s k g, ?_, unit_least z⟩
  have hA := a_pos c hr hs
  have hB := b_pos c hr hs
  have hf := determinant_threshold c he ha r s k hr hs hk
  have hm : 0 < (modeNL c r s k)^2 := by
    have h := det_positive c hr hs
    rw [hf] at h
    exact pos_of_mul_pos_right h (by positivity)
  unfold d z unitEntry chi
  rw [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),
    mixed_norm]
  have hx := det_identity c r s
  have hm' : modeNL c r s k ≠ 0 := by intro e; rw [e] at hm; norm_num at hm
  field_simp
  linarith only [congrArg (fun v => v*(modeNL c r s k)^2) hx,
    congrArg (fun v => v*g^2) hf]

end Transport.Proofs
end
