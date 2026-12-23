/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Conjugation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
noncomputable section
open Real Set
open scoped ComplexConjugate
namespace Transport.Proofs.Transfer

variable {f : Fixture} {c : Params} {r : ℝ}

private lemma term_scale (hc : f.At c (r*(f.G:ℝ))) (N i : ℕ) (n q : ℕ → ℂ) :
    let P := f.profile r
    ((↑(-P.aE*c.G+P.lam/2):ℂ)*n i + (P.aE:ℂ)*cosAction P.a N n i) +
      ((↑(P.aQ*c.G):ℂ)*q i + (P.aQ:ℂ)*cosAction P.b N q i) =
    (r:ℂ) * profileTerm f (n i) (q i) (cosAction (scaleHarmonics 1 f.a) N n i)
      (cosAction (scaleHarmonics 1 f.b) N q i) := by
  simp only [Fixture.profile,profileTerm,hc.2.2.2.2]
  rw [action_scale f.a N n i r, action_scale f.b N q i r]
  push_cast
  ring

private def evenSum (f : Fixture) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :=
  ∑ i ∈ Finset.range N, evenPart f (spectrum (i+1) k) (n i) (q i)
    (cosAction (scaleHarmonics 1 f.p) N q i)

private def oddSum (f : Fixture) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :=
  ∑ i ∈ Finset.range N, oddPart f (spectrum (i+1) k) k (n i) (q i)
    (cosAction (scaleHarmonics 1 f.a) N n i) (cosAction (scaleHarmonics 1 f.b) N q i)

private lemma decompose (hc : f.At c (r*(f.G:ℝ))) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    (f.profile r).block c k N n q = evenSum f k N n q + r*oddSum f k N n q := by
  rw [Profile.block,evenSum,oddSum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := term_scale hc N i n q
  dsimp only at h ⊢
  rw [h,pair_scale,hc.2.1,hc.2.2.1,evenPart,oddPart,potential]
  simp only [Fixture.profile]
  ring

private lemma reverse (f : Fixture) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    evenSum f k N (fun i => conj (n i)) (fun i => conj (q i)) +
    oddSum f k N (fun i => conj (n i)) (fun i => conj (q i)) =
    evenSum f k N n q - oddSum f k N n q := by
  simp only [evenSum,oddSum,action_conj,even_conj,odd_conj,Finset.sum_neg_distrib,sub_eq_add_neg]

lemma scaled_positive {c₀ : Params} (h₀ : f.At c₀ f.G)
    (hc : f.At c (r*(f.G:ℝ))) (hs : r ∈ Ioc (0:ℝ) 1) (hp : (f.profile 1).BlocksPositive c₀) :
    (f.profile r).BlocksPositive c := by
  intro m hm N n q
  have hw : wave c m = wave c₀ m := by
    rw [wave,wave,hc.2.2.2.1,h₀.2.2.2.1]
  have hu : f.At c₀ (1*(f.G:ℝ)) := by rwa [one_mul]
  have h1 := hp m hm N n q
  have h2 := hp m hm N (fun i => conj (n i)) (fun i => conj (q i))
  rw [decompose hu,one_mul] at h1
  rw [decompose hu,one_mul,reverse] at h2
  rw [hw,decompose hc]
  linarith only [mul_nonneg (sub_nonneg.mpr hs.2) h2,
    mul_nonneg (add_nonneg zero_le_one hs.1.le) h1]

end Transport.Proofs.Transfer

namespace Transport.Proofs

theorem block_transfer (f : Fixture) (c₀ c : Params) (s : ℝ)
    (h₀ : f.At c₀ f.G) (hc : f.At c (s*(f.G:ℝ))) (hs : s ∈ Ioc (0:ℝ) 1)
    (hp : (f.profile 1).BlocksPositive c₀) : (f.profile s).BlocksPositive c :=
  Transfer.scaled_positive h₀ hc hs hp

end Transport.Proofs
end
