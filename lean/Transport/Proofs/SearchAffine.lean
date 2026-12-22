/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Search
public import Transport.Proofs.SearchZero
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

lemma linear_pair (a b : ℝ) (v w z : ℂ) :
    realPair ((a:ℂ)*v+(b:ℂ)*w) z = a*realPair v z + b*realPair w z := by
  simp [realPair]
  ring

lemma pair_right (a b : ℝ) (z v w : ℂ) :
    realPair z ((a:ℂ)*v+(b:ℂ)*w) = a*realPair z v + b*realPair z w := by
  simp [realPair]
  ring

def drift (c : Params) (N : ℕ) (x : Point d) (n q : ℕ → ℂ) (i : ℕ) :=
  (↑(-x.e*c.G+lam c x/2):ℂ)*n i + cosAction (series x.a) N n i +
  ((↑(x.q*c.G):ℂ)*q i + cosAction (series x.b) N q i)

lemma drift_linear (c : Params) (N : ℕ) (x y : Point d) (n q : ℕ → ℂ) (i : ℕ) (t : ℝ) :
    drift c N (mix t x y) n q i =
      (↑(1-t):ℂ)*drift c N x n q i + (t:ℂ)*drift c N y n q i := by
  simp only [drift,lam,mix,action_linear]
  push_cast
  ring

def weightAction (N : ℕ) (x : Point d) (q : ℕ → ℂ) (i : ℕ) :=
  (x.g:ℂ)*q i + cosAction (series x.p) N q i

lemma weight_linear (N : ℕ) (x y : Point d) (q : ℕ → ℂ) (i : ℕ) (t : ℝ) :
    weightAction N (mix t x y) q i =
      (↑(1-t):ℂ)*weightAction N x q i + (t:ℂ)*weightAction N y q i := by
  simp only [weightAction,mix,action_linear]
  push_cast
  ring

end FiniteSearch
open FiniteSearch

theorem search_affine (c : Params) (b : ℝ) (d : ℕ) (x y : Search.Point d) (t : ℝ) :
    let z := Search.mix t x y
    Search.lam c z = (1-t)*Search.lam c x+t*Search.lam c y ∧
    (∀ s, Search.weight z s = (1-t)*Search.weight x s+t*Search.weight y s) ∧
    ∀ k N n q, Search.block c b k N z n q =
      (1-t)*Search.block c b k N x n q + t*Search.block c b k N y n q := by
  intro z
  refine ⟨by simp only [z,lam,mix]; ring,?_,?_⟩
  · intro s
    simp only [z,Search.weight,mix,cos_linear]
    ring
  intro k N n q
  rw [block,block,block,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := drift_linear c N x y n q i t
  have hw := weight_linear N x y q i t
  unfold FiniteSearch.drift at hd
  unfold weightAction at hw
  dsimp only [z]
  rw [hd,hw,linear_pair,pair_right]
  dsimp only [mix]
  ring

theorem search_convex (c : Params) (b m δ : ℝ) (K : Finset ℝ) (N d : ℕ)
    (x y : Search.Point d) (r s : ℝ)
    (hx : Search.feasible c b m δ K N x r) (hy : Search.feasible c b m δ K N y s)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Search.feasible c b m δ K N (Search.mix t x y) ((1-t)*r+t*s) := by
  obtain ⟨xz,xg,⟨u,v,hu,hv,ha⟩,hf,hb⟩ := hx
  obtain ⟨yz,yg,⟨U,V,hU,hV,hA⟩,hF,hB⟩ := hy
  obtain ⟨_,hw,hq⟩ := search_affine c b d x y t
  have hp := sub_nonneg.mpr ht.2
  have ht' := ht.1
  refine ⟨add_nonneg (mul_nonneg hp xz) (mul_nonneg ht' yz),
    add_nonneg (mul_nonneg hp xg) (mul_nonneg ht' yg),
    ⟨_,_,search_epi_mix d _ _ _ _ _ _ hu hU t ht,search_epi_mix d _ _ _ _ _ _ hv hV t ht,?_⟩,
    ?_,?_⟩
  · dsimp only [mix]
    simp only [div_eq_mul_inv] at ha hA ⊢
    linarith only [mul_le_mul_of_nonneg_left ha hp,mul_le_mul_of_nonneg_left hA ht']
  · intro z hz
    rw [hw]
    dsimp only [mix]
    linarith only [mul_le_mul_of_nonneg_left (hf z hz) hp,mul_le_mul_of_nonneg_left (hF z hz) ht']
  · intro k hk n q
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_left (hb k hk n q) hp,
      mul_le_mul_of_nonneg_left (hB k hk n q) ht']

end Transport.Proofs
end
