/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Master
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Real Set
open scoped ComplexConjugate
namespace Transport.Proofs.Transfer

lemma pair_conj (z w : ℂ) : realPair (conj z) (conj w) = realPair z w := by
  simp [realPair]

lemma pair_scale (z w : ℂ) (s : ℝ) : realPair (s*z) w = s*realPair z w := by
  simp [realPair]
  ring

lemma pair_reverse (z w : ℂ) (k : ℝ) :
    realPair (conj z) (-Complex.I*(k:ℂ)*conj w) =
      -realPair z (-Complex.I*(k:ℂ)*w) := by
  simp [realPair]
  ring

lemma entry_scale (a : List (ℕ × ℚ)) (i j : ℕ) (s : ℝ) :
    cosEntry (scaleHarmonics s a) i j = s*cosEntry (scaleHarmonics 1 a) i j := by
  induction a with
  | nil => simp [cosEntry,scaleHarmonics]
  | cons e rest ih =>
    simp only [cosEntry,scaleHarmonics,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

lemma action_scale (a : List (ℕ × ℚ)) (N : ℕ) (v : ℕ → ℂ) (i : ℕ) (s : ℝ) :
    cosAction (scaleHarmonics s a) N v i =
      (s:ℂ)*cosAction (scaleHarmonics 1 a) N v i := by
  rw [cosAction,cosAction,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [entry_scale a i j s,Complex.ofReal_mul,mul_assoc]

lemma action_conj (a : Harmonics) (N : ℕ) (v : ℕ → ℂ) (i : ℕ) :
    cosAction a N (fun j => conj (v j)) i = conj (cosAction a N v i) := by
  simp only [cosAction,map_sum,map_mul,Complex.conj_ofReal]

def potential (s : ℝ) (n q : ℂ) := -(n+q)/(s:ℂ)

/-- The diagonal terms and the variance weight are insensitive to the drive. -/
def evenPart (f : Fixture) (s : ℝ) (n q M : ℂ) :=
  let z := n+q
  let φ := potential s n q
  let P := f.profile 1
  P.aE*f.ν*s*‖n‖^2 + P.aE*P.cφ*f.ν*‖z‖^2 + P.aQ*f.ν*s*‖q‖^2 +
    P.aE*f.α*realPair (n-(P.cφ:ℂ)*φ) (n-φ) +
    P.cζ*((f.ν:ℝ)*s*‖z‖^2 + (f.α:ℝ)*s*‖φ‖^2 + (f.α:ℝ)*realPair n z) +
    P.γ*realPair q (q + M)

def profileTerm (f : Fixture) (n q A B : ℂ) :=
  let P := f.profile 1
  ((↑(-P.aE*f.G+P.lam/2):ℂ)*n + (P.aE:ℂ)*A) +
    ((↑(P.aQ*f.G):ℂ)*q + (P.aQ:ℂ)*B)

def oddPart (f : Fixture) (s k : ℝ) (n q A B : ℂ) :=
  2*realPair (profileTerm f n q A B) (-Complex.I*(k:ℂ)*potential s n q)

lemma even_conj (f : Fixture) (s : ℝ) (n q M : ℂ) :
    evenPart f s (conj n) (conj q) (conj M) = evenPart f s n q M := by
  have hz : conj n + conj q = conj (n+q) := (map_add _ _ _).symm
  have hp : potential s (conj n) (conj q) = conj (potential s n q) := by
    simp [potential]
  have hφ : conj n - ((f.profile 1).cφ:ℂ)*conj (potential s n q) =
      conj (n - ((f.profile 1).cφ:ℂ)*potential s n q) := by simp
  simp only [evenPart,hp,hz,hφ,← map_sub,← map_add,pair_conj,Complex.norm_conj]

lemma odd_conj (f : Fixture) (s k : ℝ) (n q A B : ℂ) :
    oddPart f s k (conj n) (conj q) (conj A) (conj B) = -oddPart f s k n q A B := by
  have hp : potential s (conj n) (conj q) = conj (potential s n q) := by
    simp [potential]
  have ht : profileTerm f (conj n) (conj q) (conj A) (conj B) =
      conj (profileTerm f n q A B) := by
    simp only [profileTerm, map_add, map_mul, Complex.conj_ofReal]
  rw [oddPart,oddPart,hp,ht,pair_reverse,mul_neg]

end Transport.Proofs.Transfer
end
