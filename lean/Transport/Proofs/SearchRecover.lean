/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Search
public import Transport.Proofs.SearchEncode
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

def unscale (x : Point d) : Point d :=
  {x with a := fun i => x.a i/x.e, b := fun i => x.b i/x.q, p := fun i => x.p i/x.g}

lemma cancel {a : ℝ} {v : Fin d → ℝ} (h : a = 0 → v = 0) :
    (fun i => a*(v i/a)) = v := by
  by_cases ha : a = 0
  · funext i
    simp [h ha]
  · exact funext fun _ => mul_div_cancel₀ _ ha

lemma restore (x : Point d) (he : x.e = 0 → x.a = 0) (hq : x.q = 0 → x.b = 0)
    (hg : x.g = 0 → x.p = 0) : encode (unscale x) = x := by
  simp only [encode,unscale,cancel he,cancel hq,cancel hg]

end FiniteSearch
open FiniteSearch

theorem search_recover (c : Params) (b m : ℝ) (hb : 0 ≤ b) (hm : 0 < m)
    (d : ℕ) (x : Search.Point d) (r : ℝ) (hz : 0 ≤ x.z) (hg : 0 ≤ x.g)
    (hf : Search.floor x m) (hr : Search.height c x r) :
    let P := Search.recover c b x
    (x.e = 0 → x.a = 0) ∧ (x.q = 0 → x.b = 0) ∧
    (x.g = 0 → x.p = 0 ∧ ∀ s, P.weight s = 1) ∧
    P.Valid ∧ P.den c = 1 ∧ P.objective c ≤ r ∧
    ∀ k N n q, P.block c k N n q = Search.block c b k N x n q := by
  intro P
  have ⟨u,v,hu,hv,_⟩ := hr
  have he : x.e = 0 → x.a = 0 := fun h =>
    ((search_perspective d 0 x.a u).2.1.mp (h ▸ hu)).1
  have hq : x.q = 0 → x.b = 0 := fun h =>
    ((search_perspective d 0 x.b v).2.1.mp (h ▸ hv)).1
  have hp : x.g = 0 → x.p = 0 :=
    fun h => (search_zero_variance d x m hf h).2.2
  have hi := search_encode c b d (unscale x) hu.1 hv.1
  rw [restore x he hq hp] at hi
  refine ⟨he,hq,?_,?_,hi.1,(hi.2.2.2 r).mp hr,fun k N n q => (hi.2.2.1 k N n q).symm⟩
  · intro h
    refine ⟨hp h,fun s => ?_⟩
    simp [P,recover,Profile.weight,h,cosine]
  · refine ⟨hu.1,hv.1,hb,hz,hg,valid _,valid _,valid _,?_⟩
    rcases hg.eq_or_lt with h|h
    · exact Or.inl h.symm
    refine Or.inr ⟨m,hm,?_⟩
    intro s hs
    apply le_of_mul_le_mul_left _ h
    rw [mul_comm x.g m]
    exact (hf s hs).trans_eq (hi.2.1 s)

end Transport.Proofs
end
