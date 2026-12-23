/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Search
public import Transport.Proofs.SearchAffine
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

lemma den (c : Params) (b : ℝ) (x : Point d) : (original c b x).den c = 1 := by
  simp only [original,Profile.den,lam]
  ring

lemma perspective {a : ℝ} (ha : 0 ≤ a) (v : Fin d → ℝ) (r : ℝ) :
    Epi a (fun i => a*v i) r ↔ a*(∑ i, v i^2) ≤ r := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simp [Epi]
  rw [(search_perspective _ _ _ _).1 h]
  simp_rw [mul_pow,← Finset.mul_sum]
  rw [div_le_iff₀' h,sq,mul_assoc,mul_le_mul_iff_right₀ h]

lemma objective (c : Params) (b : ℝ) (x : Point d) :
    (original c b x).objective c =
      1+(x.e*(∑ i, x.a i^2)+x.q*(∑ i, x.b i^2))/(2*c.G)+c.G*x.g/(4*c.D) := by
  have hg := c.drop_pos
  have hd := c.diff_pos
  rw [Profile.objective,den]
  simp only [original,Profile.cost,cost]
  field_simp
  ring

lemma encodedBlock (c : Params) (b : ℝ) (x : Point d)
    (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    block c b k N (encode x) n q = (original c b x).block c k N n q := by
  simp only [block,encode,original,Profile.block,lam,action_scaled,
    ModalMatrix.S,ModalMatrix.potential]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : realPair (q i) ((x.g:ℂ)*q i+(x.g:ℂ)*cosAction (series x.p) N q i) =
      x.g*realPair (q i) (q i + cosAction (series x.p) N q i) := by
    simp [realPair]
    ring
  rw [h]

end FiniteSearch
open FiniteSearch

theorem search_encode (c : Params) (b : ℝ) (d : ℕ) (x : Search.Point d)
    (he : 0 ≤ x.e) (hq : 0 ≤ x.q) :
    let P := Search.original c b x
    let y := Search.encode x
    P.den c = 1 ∧ (∀ t, Search.weight y t = x.g*P.weight t) ∧
    (∀ k N n q, Search.block c b k N y n q = P.block c k N n q) ∧
    ∀ r : ℝ, Search.height c y r ↔ P.objective c ≤ r := by
  intro P y
  refine ⟨den c b x,?_,encodedBlock c b x,?_⟩
  · intro s
    simp only [Search.weight,P,y,encode,original,Profile.weight,cos_scaled]
    ring
  intro r
  unfold P y
  rw [FiniteSearch.objective]
  simp only [Search.height,encode,perspective he,perspective hq]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    exact le_trans (add_le_add (add_le_add le_rfl
      (div_le_div_of_nonneg_right (add_le_add hu hv) (mul_pos (by norm_num) c.drop_pos).le))
      le_rfl) h
  · exact fun h => ⟨_,_,le_rfl,le_rfl,h⟩

end Transport.Proofs
end
