/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.CosineBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Finset
namespace Transport.Proofs.Tail

/-- The three actions at one coordinate are u, v, w respectively. -/
def entry (P : Profile) (c : Params) (k r : ℝ) (n q u v w : ℂ) :=
  let z := n + q
  let φ := -z / (r:ℂ)
  let U := (↑(-P.aE*c.G+P.lam/2):ℂ)*n + (P.aE:ℂ)*u
  let V := (↑(P.aQ*c.G):ℂ)*q + (P.aQ:ℂ)*v
  P.aE*c.D*r*‖n‖^2 + P.aE*P.cφ*c.D*‖z‖^2 + P.aQ*c.D*r*‖q‖^2 +
  P.aE*c.α*realPair (n-(P.cφ:ℂ)*φ) (n-φ) +
  P.cζ*(c.D*r*‖z‖^2 + c.α*r*‖φ‖^2 + c.α*realPair n z) +
  P.γ*realPair q (q + w) +
  2*realPair (U+V) (-Complex.I*(k:ℂ)*φ)

lemma zero_entry (P : Profile) (c : Params) (k r : ℝ) (u v w : ℂ) :
    entry P c k r 0 0 u v w = 0 := by simp [entry, realPair]

lemma pair_bound (x y : ℂ) : |realPair x y| ≤ ‖x‖*‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  simp only [realPair,Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [sq_nonneg (x.re*y.im - x.im*y.re)]

lemma pair_I (x y : ℂ) : |realPair x (Complex.I*y)| ≤ ‖x‖*‖y‖ := by
  simpa only [norm_mul,Complex.norm_I,one_mul] using pair_bound x (Complex.I*y)

lemma pair_sum (x y z : ℂ) : realPair x (y+z) = realPair x y + realPair x z := by
  simp [realPair]
  ring

lemma pair_self (x : ℂ) : realPair x x = ‖x‖^2 := by
  simp [realPair,Complex.sq_norm,Complex.normSq_apply]

lemma sq_sum (x y : ℂ) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2*realPair x y := by
  simp [realPair,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma neg_potential (r : ℝ) (n q : ℂ) :
    -(n+q)/(r:ℂ) = -((r⁻¹:ℝ):ℂ)*(n+q) := by
  rw [Complex.ofReal_inv,div_eq_mul_inv]
  ring

lemma resistive (r b : ℝ) (n q : ℂ) :
    let φ := -(n+q)/(r:ℂ)
    realPair (n-(b:ℂ)*φ) (n-φ) = ‖n‖^2 +
      (1+b)*r⁻¹*(‖n‖^2 + realPair n q) + b*(r⁻¹)^2*‖n+q‖^2 := by
  dsimp only
  rw [neg_potential]
  simp [realPair,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- The two constant coefficients enter only through their difference.
For each variable coefficient both mixed pairings remain. -/
lemma drift (k r a b e f : ℝ) (n q u v : ℂ) :
    realPair (((a:ℂ)*n + (e:ℂ)*u) + ((b:ℂ)*q + (f:ℂ)*v))
      (-Complex.I*(k:ℂ)*(-(n+q)/(r:ℂ))) =
    k/r*((a-b)*realPair n (Complex.I*q) +
      e*realPair u (Complex.I*(n+q)) + f*realPair v (Complex.I*(n+q))) := by
  rw [neg_potential,div_eq_mul_inv]
  simp [realPair]
  ring

lemma entry_exact (P : Profile) (c : Params) (k r : ℝ) (n q u v w : ℂ) :
    entry P c k r n q u v w =
    P.aE*c.D*r*‖n‖^2 + P.aQ*c.D*r*‖q‖^2 + P.commonLoss c r*‖n+q‖^2 +
    P.aE*c.α*(‖n‖^2 + (1+P.cφ)*r⁻¹*(‖n‖^2+realPair n q) +
      P.cφ*(r⁻¹)^2*‖n+q‖^2) +
    P.cζ*(c.α*r*‖-(n+q)/(r:ℂ)‖^2 + c.α*(‖n‖^2+realPair n q)) +
    P.γ*(‖q‖^2 + realPair q w) +
    2*(k/r)*((-P.aE*c.G+P.lam/2-P.aQ*c.G)*realPair n (Complex.I*q) +
      P.aE*realPair u (Complex.I*(n+q)) + P.aQ*realPair v (Complex.I*(n+q))) := by
  unfold entry
  dsimp only
  rw [resistive,drift,pair_sum,pair_sum,pair_self,pair_self,Profile.commonLoss]
  ring

end Transport.Proofs.Tail
end
