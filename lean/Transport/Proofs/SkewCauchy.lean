/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewPrice
import Mathlib.Algebra.QuadraticDiscriminant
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
namespace SpectralFlux
open SkewFlux
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

open Radial Channel

/-- The free parameter multiplies only the signed cross term. The actual
background drive remains in the energy balance. -/
lemma square_free (c : Params) (ha : 0 < c.α) {s : ℝ} (hs : 0 < s)
    (a k : ℝ) (n φ : ℂ) :
    (2*a)*(-dot n (((k:ℂ)*Complex.I)*φ)) +
      (dot n (c.α*(φ-n)) - dot φ (c.α*(φ-n))) -
      (c.D*(s*‖n‖^2)+c.D*‖-(s:ℂ)*φ‖^2) ≤
      a^2*(k^2/((1+s)^2*Weight.H c s))*‖-(s:ℂ)*φ-n‖^2 := by
  let d : Params := {c with G := 1, drop_pos := zero_lt_one}
  have h := pv_square d ha hs (a*k) n φ
  simp only [d,Weight.H,dot_scale_I,mul_pow] at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

lemma bill_cost (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (ht : 0 < t) (a : ℝ) (z : SkewFlux.Index) :
    bill c u (2*a-c.G) 1 1 t z ≤ a^2 * cost c u t z := by
  obtain ⟨m,i⟩ := z
  by_cases hm : m = 0
  · subst m
    obtain ⟨hi,hf⟩ := anti_zonal hu ht (p := (0,i)) rfl ((1:ℝ)^2)
    rw [bill,hi,hf,cost_zero]
    have := c.visc_pos
    simp only [loss,↓reduceIte,mul_zero,zero_add,zero_sub,one_mul]
    exact neg_nonpos.mpr (by positivity)
  have hx := Master.test_of_spatial (c := c) (u := u)
    ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩
  obtain ⟨hz,hq,hf⟩ := high_modes hu ht hm i
  rw [bill,injection,transfer,mode_dy hu.potential_smooth hu.periodicφ ht.le,
    hz,hf,he,cost_modes hx ht.le hm,hq,← Channel.lattice]
  simp only [loss,hm,↓reduceIte,one_pow,one_mul,mul_one,sub_add_cancel,
    Weight.d,sq_abs,← mul_assoc (a^2)]
  exact square_free c ha (Channel.eigen_pos c (m,i)) a (signedWave c m) _ _

lemma cost_time (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (hp : Weight.Admissible p) (hg : 0 ≤ γ)
    (hd : ∀ l : ℕ, 1 ≤ l → Weight.Dominates p γ (fun j => Weight.d c j (wave c l)))
    (ht : 0 < t) (a : ℝ) :
    (2*a-c.G)*flux c u t + rate c u 1 t ≤ (a^2*γ)*variance c u p t := by
  obtain ⟨S,hS,hs⟩ := bill_sum hu ht zero_le_one (2*a-c.G) 1
  have hx := Master.test_of_spatial (c := c) (u := u)
    ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩
  rw [one_mul] at hS
  rw [mul_assoc]
  exact hS.trans ((hasSum_le (bill_cost hu he ha ht a) hs
    ((cost_summable hx ha ht.le).hasSum.mul_left (a^2))).trans
      (mul_le_mul_of_nonneg_left (cost_bound hx ha hp hg hd ht.le) (sq_nonneg _)))

lemma cost_window (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (hp : Weight.Admissible p) (hg : 0 ≤ γ)
    (hd : ∀ l : ℕ, 1 ≤ l → Weight.Dominates p γ (fun j => Weight.d c j (wave c l)))
    (hT : 0 < T) :
    avg (flux c u) T ^ 2 ≤ γ*avg (variance c u p) T *
      (c.G*avg (flux c u) T + energy c u 0/T) := by
  have hr := rate_continuous hu 1
  have heq : avg (rate c u 1) T = (weighted c u 1 T - energy c u 0)/T := by
    rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      ((weighted_cont hu 1).mono Icc_subset_Ici_self) (fun _ ht => weighted_deriv hu 1 ht.1)
      (time_int hr hT)]
    simp [weighted,energy]
  have hpoly (a : ℝ) : 0 ≤ γ*avg (variance c u p) T*(a*a) + (-2*avg (flux c u) T)*a +
      (c.G*avg (flux c u) T + energy c u 0/T) := by
    have hb := avg_mono (((flux_cont hu).const_mul (2*a-c.G)).add hr)
      ((continuous_variance hu hp).const_mul (a^2*γ))
      (fun _ ht => cost_time hu he ha hp hg hd ht a) hT
    change avg (fun t => (2*a-c.G)*flux c u t + rate c u 1 t) T ≤
      avg (fun t => (a^2*γ)*variance c u p t) T at hb
    rw [avg_add ((flux_cont hu).const_mul _) hr hT,avg_mul,avg_mul,heq,sub_div] at hb
    linarith only [hb,div_nonneg (weighted_nonneg c u 1 T) hT.le]
  have hd' := discrim_le_zero hpoly
  unfold discrim at hd'
  linarith only [hd']

end SpectralFlux
open SpectralFlux

theorem skew_cauchy (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π)
    (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ) (hf : f ∈ Ioo (0:ℝ) 1)
    (hd : Weight.Dominates p f Weight.envelope) (T : ℝ) (hT : 0 < T) :
    let q := SkewFlux.q c u
    avg (flux c u) T ^ 2 ≤ f*Weight.B c*avg (mean c (radialWeight p (q*q))) T *
      (c.G*avg (flux c u) T + energy c u 0/T) := by
  exact cost_window hu he ha hp (mul_nonneg hf.1.le (weight_maximum c ha).1.le)
    (envelope_test ha hL hd) hT

end Transport.Proofs
end
