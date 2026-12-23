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

lemma scale_valid (h : P.Valid) (ht : 0 < t) : (scale t P).Valid := by
  obtain ⟨he,hq,hφ,hz,hg,ha,hb,hp,hw⟩ := h
  refine ⟨mul_nonneg ht.le he,mul_nonneg ht.le hq,hφ,mul_nonneg ht.le hz,
    mul_nonneg ht.le hg,ha,hb,hp,?_⟩
  rcases hw with hw|hw
  · exact Or.inl (by simp [scale,hw])
  · exact Or.inr hw

lemma scale_den (c : Params) (P : Profile) (t : ℝ) : (scale t P).den c = t*P.den c := by
  unfold Profile.den scale
  ring

lemma scale_cost (P : Profile) (t : ℝ) : (scale t P).cost = t*P.cost := by
  unfold Profile.cost scale
  ring

lemma scale_block (c : Params) (P : Profile) (t k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    (scale t P).block c k N n q = t*P.block c k N n q := by
  simp only [Profile.block,scale,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs (x y : ℂ) : realPair ((t:ℂ)*x) y = t*realPair x y := by simp [realPair]; ring
  have hu (x y z w : ℂ) :
      (↑(-(t*P.aE)*c.G+t*P.lam/2):ℂ)*x + ↑(t*P.aE)*y + (↑(t*P.aQ*c.G)*z+↑(t*P.aQ)*w) =
        (t:ℂ)*(↑(-P.aE*c.G+P.lam/2)*x + ↑P.aE*y + (↑(P.aQ*c.G)*z+↑P.aQ*w)) := by
    push_cast
    ring
  rw [hu,hs]
  ring

end FiniteSearch
open FiniteSearch

theorem search_scaling (c : Params) (P : Profile) (h : P.Valid) (hd : 0 < P.den c)
    (t : ℝ) (ht : 0 < t) :
    let R := Search.scale t P
    let Q := Search.scale (P.den c)⁻¹ P
    R.Valid ∧ R.den c = t*P.den c ∧ R.objective c = P.objective c ∧
    (∀ k N n q, R.block c k N n q = t*P.block c k N n q) ∧
    (R.BlocksPositive c ↔ P.BlocksPositive c) ∧
    Q.Valid ∧ Q.den c = 1 ∧ Q.lam = (Q.aE+Q.aQ)*c.G-1 ∧
    (P.aE+P.aQ)*c.G^2-P.lam*c.G = c.G*P.den c := by
  intro R Q
  have hg := c.drop_pos
  have hD := c.diff_pos
  have hn : Q.den c = 1 := (scale_den c _ _).trans (inv_mul_cancel₀ hd.ne')
  refine ⟨scale_valid h ht,scale_den c P t,?_,scale_block c P t,?_,
    scale_valid h (inv_pos.mpr hd),hn,?_,?_⟩
  · unfold R
    rw [Profile.objective,Profile.objective,scale_cost,scale_den]
    change 1+(t*P.cost+t*P.γ*c.G^2/(4*c.D))/(c.G*(t*P.den c)) = _
    field_simp
  · unfold R Profile.BlocksPositive
    simp_rw [scale_block,mul_nonneg_iff_of_pos_left ht]
  · unfold Profile.den at hn
    linarith only [hn]
  · rw [Profile.den]
    ring

end Transport.Proofs
end
