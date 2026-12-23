/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ParityRadial
public import Transport.Defs.Onset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

open Parity

lemma pv_sum (k : ℝ) (n φ : ℕ → ℂ) (i : ℕ) :
    n i + Onset.pv k n φ i = -(spectrum (i+1) k:ℂ)*φ i := by
  unfold Onset.pv
  ring

lemma num_norm (s : ℝ) (z : ℂ) : ‖-(s:ℂ)*z‖^2 = s^2*‖z‖^2 := by
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

lemma pv_norm (s : ℝ) (x y : ℂ) :
    ‖-(s:ℂ)*y-x‖^2 = s^2*‖y‖^2 + ‖x‖^2 + 2*s*realPair x y := by
  simp [Complex.sq_norm,Complex.normSq_apply,realPair]
  ring

lemma diff_norm (x y : ℂ) : ‖x-y‖^2 = ‖x‖^2+‖y‖^2-2*realPair x y := by
  simp [Complex.sq_norm,Complex.normSq_apply,realPair]
  ring

lemma scaled_drift (r G k s h : ℝ) (hh : 0 < h) (x y : ℂ) :
    h*(2*realPair ((↑(-((1-r)/h)*G+(G/h-1)/2):ℂ)*x+
      (↑((r/h)*G):ℂ)*(-(s:ℂ)*y-x)) (-Complex.I*(k:ℂ)*y)) =
    k*(G+h)*realPair x (Complex.I*y) := by
  simp [realPair]
  field_simp
  ring

lemma bare_formula (c : Params) (r k : ℝ) (hh : 0 < h) (η : ℝ) (n φ : ℕ → ℂ) (i : ℕ) :
    let s := spectrum (i+1) k
    h*bare (profile c r h η) c k n (Onset.pv k n φ) i =
      a c r s*‖n i‖^2 + b c r s*‖φ i‖^2 +
      2*(r*c.D*s^2-(1-r)*c.α)*realPair (n i) (φ i) +
      k*(c.G+h)*realPair (n i) (Complex.I*φ i) := by
  let s := spectrum (i+1) k
  have hs : 0 < s := by unfold s spectrum; positivity
  have hφ : -(-(s:ℂ)*φ i)/(s:ℂ) = φ i := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hs.ne')]
    ring
  unfold s at hφ
  simp only [bare,Tail.entry,pv_sum,hφ,profile,Complex.ofReal_one,zero_mul,add_zero,
    mul_zero,mul_one,one_mul,Tail.pair_self]
  simp only [Onset.pv,pv_norm,num_norm]
  rw [diff_norm]
  rw [mul_add h,scaled_drift _ _ _ s h hh]
  unfold a b
  field_simp
  ring

def stencil (i j : ℕ) : ℝ :=
  (if (i-j)+(j-i) = 2 then 1 else 0) - (if i+j+2 = 2 then 1 else 0)

lemma cosine_two (η : ℝ) (i j : ℕ) :
    cosEntry [(2,η)] i j = η/2 * stencil i j := by simp [cosEntry,stencil]

lemma harmonic_pair (s t : ℝ) (x y z : ℂ) :
    realPair (-(t:ℂ)*y-x) (Complex.I*(-(s:ℂ)*z)) =
      s*(realPair x (Complex.I*z)+t*realPair y (Complex.I*z)) := by
  simp [realPair]
  ring

lemma harmonic_one (s : ℝ) (x z : ℂ) :
    realPair x (Complex.I*(-(s:ℂ)*z)) = -s*realPair x (Complex.I*z) := by
  simp [realPair]
  ring

lemma interaction_formula (c : Params) (r k : ℝ) (hh : 0 < h) (η : ℝ)
    (n φ : ℕ → ℂ) (i j : ℕ) :
    h*interaction (profile c r h η) k n (Onset.pv k n φ) i j =
      k*η*stencil i j*(realPair (n j) (Complex.I*φ i)+
        r*spectrum (j+1) k*realPair (φ j) (Complex.I*φ i)) := by
  have hs : 0 < spectrum (i+1) k := by unfold spectrum; positivity
  simp only [interaction,profile,zero_mul,zero_add,pv_sum,cosine_two]
  rw [Onset.pv,harmonic_pair,harmonic_one]
  field_simp
  ring

end Near
end Transport.Proofs
