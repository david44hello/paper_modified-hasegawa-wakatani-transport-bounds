/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetEdge
public import Transport.Defs.OnsetSteps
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
namespace OnsetEstimates
open Onset Near

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

lemma spectral_floors (hk : 0 < k) (j : ℕ) :
    2*π*j*k ≤ spectrum j k ∧ π^2*(j:ℝ)^2 ≤ spectrum j k ∧
    2*π^5*(j:ℝ)^5*k ≤ spectrum j k^3 := by
  have h₁ : 2*π*j*k ≤ spectrum j k := by
    unfold spectrum
    linarith only [sq_nonneg (j*π-k)]
  have h₂ : π^2*(j:ℝ)^2 ≤ spectrum j k := by
    unfold spectrum
    linarith only [sq_nonneg k]
  refine ⟨h₁,h₂,?_⟩
  calc
    _ = (2*π*j*k)*(π^2*(j:ℝ)^2)^2 := by ring
    _ ≤ spectrum j k * spectrum j k ^ 2 :=
      mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg _) (by unfold spectrum; positivity)
    _ = _ := by ring

lemma spectral_product (hj : 1 ≤ j) (hk : 0 < k) :
    2*π^3*k ≤ spectrum j k ^ 2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  exact (radius_square i hk).1

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_pair (r η k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (he : 0 ≤ η) (hk : 0 < k)
    (n φ : ℕ → ℂ) (i : ℕ) :
    let s := spectrum (i+1) k
    let t := spectrum (i+3) k
    Onset.edge r η k n φ i = 2*(Complex.I*↑(k*η/2) *
      (star (n i)*φ (i+2) + star (n (i+2))*φ i +
        ↑(r*(s-t))*star (φ i)*φ (i+2))).re ∧
    |Onset.edge r η k n φ i| ≤ k*η*(‖n i * φ (i+2)‖ + ‖n (i+2)*φ i‖ +
      4*π^2*r*((i:ℝ)+2)*‖φ i*φ (i+2)‖) := by
  intro s t
  constructor
  · dsimp only [s,t,edge,realPair]
    simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
    ring
  · have hr' := hr.1
    rw [edge,abs_mul,abs_of_nonneg (mul_nonneg hk.le he),spectrum_step,
      norm_mul,norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk.le he)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (Tail.pair_I _ _) (Tail.pair_I _ _))) ?_)
    rw [abs_mul, show r*(-4*π^2*((i:ℝ)+2)) = -(4*π^2*r*((i:ℝ)+2)) by ring,
      abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Tail.pair_I _ _) (by positivity)

theorem onset_pair_floors (c : Params) (r k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hk : 0 < k) (j : ℕ) (hj : 1 ≤ j) :
    let s := spectrum j k
    let t := spectrum (j+2) k
    c.D*s ≤ Onset.a c r s ∧ r*c.D*s^3 ≤ Onset.b c r s ∧
    2*π*j*k ≤ s ∧ π^2*(j:ℝ)^2 ≤ s ∧ 2*π^5*(j:ℝ)^5*k ≤ s^3 ∧
    √(s*t^3) = √(s*t)*t ∧ 2*π^3*k ≤ √(s*t)*t := by
  intro s t
  have hs : 0 < s := spectral_pos hj _
  have ht : 0 < t := spectral_pos (by omega : 1 ≤ j+2) _
  have hst : s ≤ t := spectrum_mono k (by omega)
  obtain ⟨ha,hb⟩ := weight_floor c hr hs
  obtain ⟨h₁,h₂,h₃⟩ := spectral_floors hk j
  refine ⟨ha,hb,h₁,h₂,h₃,?_,?_⟩
  · rw [show s*t^3 = s*t*t^2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  · have hl : s ≤ √(s*t) := Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
    exact (spectral_product hj hk).trans (by change s^2 ≤ _; rw [sq]; gcongr)

end Transport.Proofs
end
