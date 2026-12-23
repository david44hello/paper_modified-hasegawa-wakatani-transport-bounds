/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Search
public import Transport.Proofs.ProfileIntegrals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


open Search
namespace FiniteSearch
variable {d : ℕ} {c : Params} {P : Profile} {x y : Point d} {t : ℝ}

lemma zero_vec {v : Fin d → ℝ} (h : (∑ i, v i^2) ≤ 0) : v = 0 := by
  funext i
  have hi := Finset.single_le_sum (f := fun i => v i^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hi.trans h) (sq_nonneg _))

lemma mixed {a b r s : ℝ} {v w : Fin d → ℝ} (hv : Epi a v r) (hw : Epi b w s) :
    2*(∑ i, v i*w i) ≤ a*s+b*r := by
  have h1 := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w).trans
    (mul_le_mul hv.2.2 hw.2.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hv.1 hv.2.1))
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hv.1 hw.2.1) (mul_nonneg hw.1 hv.2.1))
  linarith only [h1,sq_nonneg (a*s-b*r)]

end FiniteSearch
open FiniteSearch

theorem search_perspective (d : ℕ) (a : ℝ) (v : Fin d → ℝ) (r : ℝ) :
    (0 < a → (Search.Epi a v r ↔ (∑ i, v i^2)/a ≤ r)) ∧
    (Search.Epi 0 v r ↔ v = 0 ∧ 0 ≤ r) ∧
    (v ≠ 0 → ¬∃ z : ℝ, Search.Epi 0 v z) := by
  have h0 (z : ℝ) : Epi 0 v z ↔ v = 0 ∧ 0 ≤ z := by
    constructor
    · rintro ⟨_,hz,hh⟩
      rw [zero_mul] at hh
      exact ⟨zero_vec hh,hz⟩
    · rintro ⟨rfl,hz⟩
      exact ⟨le_rfl,hz,by simp⟩
  refine ⟨fun ha => ?_,h0 r,?_⟩
  · rw [div_le_iff₀' ha]
    exact ⟨fun h => h.2.2,fun h => ⟨ha.le,nonneg_of_mul_nonneg_right
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h) ha,h⟩⟩
  · rintro hn ⟨z,hz⟩
    exact hn ((h0 z).mp hz).1

theorem search_epi_mix (d : ℕ) (a b r s : ℝ) (v w : Fin d → ℝ)
    (hv : Search.Epi a v r) (hw : Search.Epi b w s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Search.Epi ((1-t)*a+t*b) (fun i => (1-t)*v i+t*w i) ((1-t)*r+t*s) := by
  have ht' := sub_nonneg.mpr ht.2
  have ht0 := ht.1
  refine ⟨add_nonneg (mul_nonneg ht' hv.1) (mul_nonneg ht0 hw.1),
    add_nonneg (mul_nonneg ht' hv.2.1) (mul_nonneg ht0 hw.2.1),?_⟩
  have he (i : Fin d) : ((1-t)*v i+t*w i)^2 =
      (1-t)^2*v i^2 + (1-t)*t*(2*(v i*w i)) + t^2*w i^2 := by ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hv.2.2 (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left hw.2.2 (sq_nonneg t),
    mul_le_mul_of_nonneg_left (mixed hv hw) (mul_nonneg ht' ht0)]

theorem modal_resistive_linear (c : Params) (b x y t : ℝ) (n φ : ℂ) :
    let L := fun a : ℝ => a*c.α*realPair (n-(b:ℂ)*φ) (n-φ)
    L (x+y) = L x + L y ∧ L (t*x) = t*L x := by
  intro L
  unfold L
  constructor <;> ring

end Transport.Proofs
end
