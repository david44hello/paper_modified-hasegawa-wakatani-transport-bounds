/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ParityRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Transport.Proofs.Parity

variable {i j L : ℕ}

lemma pair_entry (x y : ℂ) (a b : ℝ) :
    realPair x (⟨a,b⟩ * y) =
      a * realPair x y + b * realPair x (Complex.I*y) := by
  simp [realPair]
  ring

lemma quarter_zero (x : ℂ) : realPair x (Complex.I*x) = 0 := by simp [realPair]; ring

lemma quarter_reverse (x y : ℂ) : realPair y (Complex.I*x) = -realPair x (Complex.I*y) := by
  simp [realPair]
  ring

lemma norm_potential (s : ℝ) (hs : 0 < s) (z : ℂ) :
    s*‖-z/(s:ℂ)‖^2 = ‖z‖^2/s := by
  rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
  field_simp

lemma bare_eq (P : Profile) (c : Params) (k : ℝ) (n q : ℕ → ℂ) (i : ℕ) :
    let s := spectrum (i+1) k
    bare P c k n q i =
      P.aE*(c.D*s+c.α)*‖n i‖^2 + (P.aQ*c.D*s + P.γ)*‖q i‖^2 +
      common P c s*‖n i + q i‖^2 + extra P c s*(‖n i‖^2 + realPair (n i) (q i)) +
      2*(k/s)*(-P.aE*c.G+P.lam/2-P.aQ*c.G)*realPair (n i) (Complex.I*q i) := by
  dsimp only
  have hs : 0 < spectrum (i+1) k := by unfold spectrum; positivity
  have h1 (v : ℂ) : realPair 0 v = 0 := by simp [realPair]
  have h2 (v : ℂ) : realPair v 0 = 0 := by simp [realPair]
  rw [bare,Tail.entry_exact, mul_assoc c.α (spectrum (i+1) k) (‖_‖^2),norm_potential _ hs]
  simp only [common,extra,Profile.commonLoss,h1,h2,div_eq_mul_inv]
  ring

def component (par : ℕ) (n q : ℕ → ℂ) (t : ℕ) :=
  if t % 2 = 0 then n (radial par t) else q (radial par t)

@[simp] lemma radial_even (par a : ℕ) : radial par (2*a) = 2*a+par := by unfold radial; omega
@[simp] lemma radial_odd (par a : ℕ) : radial par (2*a+1) = 2*a+par := by unfold radial; omega

lemma self_pair (P : Profile) (c : Params) (k : ℝ) (L : ℕ) (m : ℝ)
    (n q : ℕ → ℂ) (par a : ℕ) (hi : 2*a+par < L) :
    let i := 2*a+par
    self P c k n q i =
      diag P c k L m par (2*a)*‖n i‖^2 + diag P c k L m par (2*a+1)*‖q i‖^2 +
      2*realPair (n i) (off P c k L par (2*a) (2*a+1) * q i) := by
  have hx : (2*a)%2 = 0 := by omega
  have hy : (2*a+1)%2 = 1 := by omega
  simp only [self,bare_eq,diag,off,radial_even,radial_odd,hx,hy,hi,↓reduceIte,
    one_ne_zero,pair_entry,speed,interaction,mul_add Complex.I,Tail.pair_sum,
    quarter_zero,Tail.pair_self,Tail.sq_sum]
  rw [quarter_reverse (n (2*a+par)) (q (2*a+par))]
  simp only [div_eq_mul_inv]
  ring

end Transport.Proofs.Parity
