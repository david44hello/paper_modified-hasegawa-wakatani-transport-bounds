/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewOperator
public import Transport.Proofs.SkewCoordinates
public import Transport.Proofs.RadialBounds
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

open Master Radial

def cost (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  ‖symbol c z * coeff c (q c u) t z‖^2 / Weight.H c (eigenvalue c z)

lemma cost_summable (hu : Test c u) (ha : 0 < c.α) (ht : 0 ≤ t) :
    Summable (cost c u t) := by
  have h := regular_norm_sum (fluct_regular hu.q.cont c) (fluct_base c hu.wq ht) c ht
  apply Summable.of_nonneg_of_le _ _ ((h.summable.mul_left (skewConstant^2)).div_const c.α)
  · intro z
    exact div_nonneg (sq_nonneg _) (ha.le.trans (Weighted.H_ge c (eigen_pos c z).le))
  intro z
  rw [cost,q,coeff_mode (fluct_regular hu.q.cont c) (fluct_base c hu.wq ht) c ht,
    norm_mul,mul_pow]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (symbol_bound c z) 2) (sq_nonneg _)) ha (Weighted.H_ge c (eigen_pos c z).le)

lemma cost_modes (hu : Test c u) (ht : 0 ≤ t) (hm : m ≠ 0) (i : ℕ) :
    cost c u t (m,i) = Weight.d c (i+1) (wave c m.natAbs) *
      ‖Channel.mode c (u.ζ-u.n) t (m,i)‖^2 := by
  rw [cost,q,coeff_mode (fluct_regular hu.q.cont c) (fluct_base c hu.wq ht) c ht,
    fluct_mode hu.q hu.pq ht,norm_mul,mul_pow,symbol_norm,div_pow,Weight.d,← Channel.lattice]
  simp only [hm,↓reduceIte,sq_abs,eigenvalue,spectrum,waveNumber,Channel.signedWave]
  rw [← div_div, mul_div_right_comm]

lemma cost_zero (c : Params) (u : Fields) (t : ℝ) (i : ℕ) : cost c u t (0,i) = 0 := by
  simp [cost,symbol,waveNumber]

lemma cost_bound (hu : Test c u) (ha : 0 < c.α) (hp : Weight.Admissible p)
    (hg : 0 ≤ γ) (hd : ∀ l : ℕ, 1 ≤ l → Weight.Dominates p γ (fun j => Weight.d c j (wave c l)))
    (ht : 0 ≤ t) :
    (∑' z, cost c u t z) ≤ γ*variance c u p t := by
  have hs := cost_summable hu ha ht
  have hx := hs.hasSum.prod_fiberwise (fun m => (hs.prod_factor m).hasSum)
  refine hasSum_le (fun m => ?_) hx ((sum_moment hp hu.q.cont ht c).mul_left γ)
  by_cases hm : m = 0
  · subst m
    simp only [cost_zero,tsum_zero]
    exact mul_nonneg hg (integral_nonneg_of_ae ((positive_ae hp).mono
      (fun x h => mul_nonneg h (sq_nonneg _))))
  refine le_of_tendsto_of_tendsto (hs.prod_factor m).hasSum.tendsto_sum_nat
    ((sine_limit hp hu.q hu.wq hu.pq ht hm).const_mul γ) (Eventually.of_forall fun N => ?_)
  simp only [cost_modes hu ht hm]
  exact hd m.natAbs (Int.natAbs_pos.mpr hm) N (fun i => Channel.mode c (u.ζ-u.n) t (m,i))

lemma envelope_test (ha : 0 < c.α) (hL : c.Ly = 2*π) {r : ℝ}
    (hd : Weight.Dominates p r Weight.envelope) (l : ℕ) (hl : 1 ≤ l) :
    Weight.Dominates p (r*Weight.B c) (fun j => Weight.d c j (wave c l)) := by
  have hB := (weight_maximum c ha).1
  have hw : wave c l = (l:ℝ) := by rw [wave,hL]; field_simp
  rw [mul_comm r,hw]
  intro N v
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (scaled_test hd hB.le N v)
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hB).mp
    (weight_envelope c ha (i+1) l (by omega) hl)) (sq_nonneg _)

end SpectralFlux
open SpectralFlux

theorem skew_price (c : Params) (u : Fields) (hu : SpatialTest c u)
    (ha : 0 < c.α) (hL : c.Ly = 2*π) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (f : ℝ) (hf : f ∈ Ioo (0:ℝ) 1) (hd : Weight.Dominates p f Weight.envelope)
    (t : ℝ) (ht : 0 ≤ t) :
    let q := SkewFlux.q c u
    let term := fun z => ‖SkewFlux.symbol c z * SkewFlux.coeff c q t z‖^2 /
      Weight.H c (SkewFlux.eigenvalue c z)
    Summable term ∧ (∑' z, term z) ≤ f*Weight.B c*mean c (radialWeight p (q*q)) t := by
  have hs := Master.test_of_spatial hu
  exact ⟨cost_summable hs ha ht,cost_bound hs ha hp
    (mul_nonneg hf.1.le (weight_maximum c ha).1.le) (envelope_test ha hL hd) ht⟩

end Transport.Proofs
end
