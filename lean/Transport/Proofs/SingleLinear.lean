/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SingleCrossing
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
namespace SingleCalculation
open SingleMode
open scoped ComplexConjugate

variable {c : Params} {A a : ℂ} {w x y t ν Γ G : ℝ}

variable {k S : ℝ}

private lemma matched_squared (hc : B2.At c c.G) (hS : 0 < S) (k : ℝ) :
    modeLinear c S k ^ 2 =
      (1+S+2*S^2/10000)^2*(1+S+S^2/10000)/(100*k^2) := by
  obtain ⟨hd,_,ha,_,hr⟩ := mode_data hc
  rw [modeLinear,hr,ha,hd,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by positivity)]
  ring

lemma first_damped (hc : B2.At c c.G) (hG : c.G = 16/5) {j : ℕ} (hj : 1 ≤ j) :
    c.G < modeLinear c (spectrum j 1) 1 := by
  have hs := Near.spectral_pos hj 1
  have hα : 0 < c.α := by rw [(mode_data hc).2.2.1]; norm_num
  apply lt_of_pow_lt_pow_left₀ 2 (Stability.linear_pos hα hs zero_lt_one).le
  rw [matched_squared hc hs, hG]
  have h₁ : 10 ≤ spectrum j 1 := by
    refine le_trans ?_ (Stability.radial_compare hj 1)
    simp only [spectrum,Nat.cast_one,one_mul]
    nlinarith [pi_gt_three]
  refine lt_of_lt_of_le (b := (11:ℝ)^2*11/(100*1^2)) (by norm_num) ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  gcongr <;> linarith only [h₁,sq_nonneg (spectrum j 1)]

lemma grow_at_B2 (hc : B2.At c c.G) (hG : c.G = 16/5) (hk : k ∈ ({2,3} : Set ℝ)) :
    modeLinear c (spectrum 1 k) k < c.G := by
  have hs := Near.spectral_pos le_rfl k
  have ht : spectrum 1 k ≤ 10+k^2 := by
    simp only [spectrum,Nat.cast_one,one_mul]
    nlinarith [pi_lt_d4,pi_pos]
  apply lt_of_pow_lt_pow_left₀ 2 c.drop_pos.le
  rw [matched_squared hc hs,hG]
  refine lt_of_le_of_lt (b := (1+(10+k^2)+2*(10+k^2)^2/10000)^2 *
    (1+(10+k^2)+(10+k^2)^2/10000)/(100*k^2)) ?_ ?_
  · apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr
  · simp only [mem_insert_iff,mem_singleton_iff] at hk
    rcases hk with rfl|rfl <;> norm_num

lemma conjugate_mode (he : c.μ = c.D) (ha : 0 < c.α) {z : ℂ}
    (hz : Neutral.Eigen c (spectrum 1 k) k z) :
    Neutral.Eigen c (spectrum 1 (-k)) (-k) (star z) := by
  rw [linear_characteristic c he ha] at hz ⊢
  have h := congrArg (starRingEnd ℂ) hz
  simp only [Neutral.characteristic,map_add,map_mul,map_pow,Complex.conj_ofReal,
    Complex.conj_I,map_zero] at h
  rw [Neutral.characteristic,show spectrum 1 (-k) = spectrum 1 k by simp [spectrum],
    Complex.star_def,Complex.ofReal_neg,mul_neg,← neg_mul]
  exact h

end SingleCalculation
open SingleCalculation
open scoped ComplexConjugate

theorem single_other_modes (c : Params) (hc : B2.At c (16/5)) :
    (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, Neutral.Eigen c (spectrum j 1) 1 z → z.re < 0) ∧
    ∀ k ∈ ({2,3} : Set ℝ), ∃ z : ℂ, 0 < z.re ∧
      Neutral.Eigen c (spectrum 1 k) k z ∧ Neutral.Eigen c (spectrum 1 (-k)) (-k) (star z) := by
  have hc' : B2.At c c.G := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,rfl⟩
  have hG : c.G = 16/5 := hc.2.2.2.2
  obtain ⟨_,he,ha,_,_⟩ := mode_data hc'
  have hα : 0 < c.α := by linarith
  constructor
  · intro j hj z hz
    have h := linear_neutral c he hα _ _ (Near.spectral_pos hj 1) zero_lt_one
    have hd := first_damped hc' hG hj
    rcases lt_trichotomy z.re 0 with hlt|hzero|hgt
    · exact hlt
    · have heq : z = Complex.I*(z.im:ℂ) := by apply Complex.ext <;> simp [hzero]
      exact (hd.ne ((h.1 z.im).mp (heq ▸ hz)).1).elim
    · exact (hd.not_gt (h.2.mp ⟨z,hz,hgt⟩)).elim
  · intro k hk
    have hp : 0 < k := by
      simp only [mem_insert_iff,mem_singleton_iff] at hk
      rcases hk with rfl|rfl <;> norm_num
    obtain ⟨z,hz,hr⟩ := (linear_neutral c he hα _ k (Near.spectral_pos le_rfl k) hp).2.mpr
      (grow_at_B2 hc' hG hk)
    exact ⟨z,hr,hz,conjugate_mode he hα hz⟩

end Transport.Proofs
end
