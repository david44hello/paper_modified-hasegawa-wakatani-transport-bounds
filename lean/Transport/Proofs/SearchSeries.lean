/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Search
public import Transport.Proofs.SearchPerspective
public import Transport.Proofs.SearchScale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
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

variable (v w : Fin d → ℝ)

lemma valid : harmonicsValid (series v) := by
  constructor
  · rw [series,List.map_ofFn,List.nodup_ofFn]
    intro i j h
    exact Fin.ext (Nat.add_right_cancel (show i.val+1 = j.val+1 from h))
  · rw [series,List.forall_mem_ofFn_iff]
    exact fun _ => Nat.succ_pos _

lemma cost : cosCost (series v) = (∑ i, v i^2)/2 := by
  rw [cosCost,series,List.map_ofFn,Fin.sum_ofFn]
  rfl

lemma sum_abs : amplitude (series v) = ∑ i, |v i| := by
  rw [amplitude,series,List.map_ofFn,Fin.sum_ofFn]
  rfl

lemma cosine (s : ℝ) :
    cosSeries (series v) s = ∑ i : Fin d, v i * Real.cos (↑(i.val+1:ℕ)*π*s) := by
  rw [cosSeries,series,List.map_ofFn,Fin.sum_ofFn]
  rfl

lemma cos_linear (a b s : ℝ) :
    cosSeries (series (fun i => a*v i+b*w i)) s =
      a*cosSeries (series v) s+b*cosSeries (series w) s := by
  rw [cosine,cosine,cosine,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma cos_scaled (a s : ℝ) :
    cosSeries (series (fun i => a*v i)) s = a*cosSeries (series v) s := by
  rw [cosine,cosine,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma entry_linear (a b : ℝ) (i j : ℕ) :
    cosEntry (series (fun l => a*v l+b*w l)) i j =
      a*cosEntry (series v) i j+b*cosEntry (series w) i j := by
  simp only [cosEntry,series,List.map_ofFn,Fin.sum_ofFn,Function.comp_apply,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma action_linear (a b : ℝ) (N : ℕ) (u : ℕ → ℂ) (i : ℕ) :
    cosAction (series (fun l => a*v l+b*w l)) N u i =
      (a:ℂ)*cosAction (series v) N u i+(b:ℂ)*cosAction (series w) N u i := by
  rw [cosAction,cosAction,cosAction,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_linear v w]
  push_cast
  ring

lemma action_scaled (a : ℝ) (N : ℕ) (u : ℕ → ℂ) (i : ℕ) :
    cosAction (series (fun l => a*v l)) N u i = (a:ℂ)*cosAction (series v) N u i := by
  simpa using action_linear v v a 0 N u i

lemma lower (p : Harmonics) (s : ℝ) : -amplitude p ≤ cosSeries p s := by
  induction p with
  | nil => simp [amplitude,cosSeries]
  | cons e p ih =>
    have he : |e.2 * Real.cos ((e.1:ℝ)*π*s)| ≤ |e.2| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    simp only [amplitude,cosSeries,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih,(abs_le.mp (he.trans le_rfl)).1]

end FiniteSearch
open FiniteSearch

theorem search_floor (p : Harmonics) (m : ℝ) (hm : 0 < m) (h : m ≤ 1-amplitude p) :
    ∀ s : ℝ, 0 < m ∧ m ≤ 1+cosSeries p s := by
  intro s
  exact ⟨hm,by linarith only [h,FiniteSearch.lower p s]⟩

theorem search_absolute (d : ℕ) (x y : Search.Point d)
    (hx : (∑ i, |x.p i|) ≤ 95/100*x.g) (hy : (∑ i, |y.p i|) ≤ 95/100*y.g)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let z := Search.mix t x y
    Search.floor x (5/100) ∧ (∑ i, |z.p i|) ≤ 95/100*z.g ∧ Search.floor z (5/100) := by
  intro z
  have hf (v : Point d) (h : (∑ i, |v.p i|) ≤ 95/100*v.g) : Search.floor v (5/100) := by
    intro s _
    have hl := FiniteSearch.lower (series v.p) s
    rw [sum_abs] at hl
    unfold Search.weight
    linarith only [h,hl]
  have h1 := sub_nonneg.mpr ht.2
  have h2 := ht.1
  have hz : (∑ i, |z.p i|) ≤ 95/100*z.g := by
    calc
      _ ≤ ∑ i, ((1-t)*|x.p i| + t*|y.p i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (abs_add_le ((1-t)*x.p i) (t*y.p i)).trans_eq (by
          rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h2])
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        dsimp only [z,mix]
        linarith only [mul_le_mul_of_nonneg_left hx h1,mul_le_mul_of_nonneg_left hy h2]
  exact ⟨hf x hx,hz,hf z hz⟩

end Transport.Proofs
end
