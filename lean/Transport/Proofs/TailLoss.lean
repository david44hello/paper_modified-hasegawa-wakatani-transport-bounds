/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailDrift
public import Transport.Proofs.WeightedPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Finset Real
open scoped Topology
namespace Transport.Proofs

open Tail TailEstimate

namespace TailEstimate

lemma pair_lower (N : ℕ) (x y : ℕ → ℂ) :
    -(TailSteps.size N x * TailSteps.size N y) ≤ ∑ i ∈ range N, realPair (x i) (y i) := by
  refine (neg_le_neg (length_product N x y)).trans ?_
  rw [← sum_neg_distrib]
  exact sum_le_sum fun i _ => (abs_le.mp (pair_bound _ _)).1

lemma sum_sq_lower (N : ℕ) (x y : ℕ → ℂ) :
    TailSteps.size N x^2 + TailSteps.size N y^2 - 2*TailSteps.size N x*TailSteps.size N y ≤
      TailSteps.size N (x+y)^2 := by
  rw [size_sq, size_sq, size_sq]
  simp only [Pi.add_apply, sq_sum, sum_add_distrib, ← mul_sum]
  linarith only [pair_lower N x y]

end TailEstimate

theorem tail_diffusion (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n : ℕ → ℂ) :
    s * TailSteps.size N (high J n)^2 ≤ TailSteps.diffusion k N (high J n) := by
  rw [size_sq, mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases hj : i < J
  · simp [high, hj]
  exact mul_le_mul_of_nonneg_right (hz.2.2 i (le_of_not_gt hj) (mem_range.mp hi)).1 (sq_nonneg _)

theorem tail_common_loss (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let D := P.commonLoss c s
    0 ≤ D ∧ D * TailSteps.size N (x+y)^2 ≤ TailSteps.common P c k N x y ∧
    D * (TailSteps.size N x^2 + TailSteps.size N y^2 - 2*TailSteps.size N x*TailSteps.size N y)
      ≤ D * TailSteps.size N (x+y)^2 := by
  intro x y D
  obtain ⟨he,_,hb,hzeta,_⟩ := hP
  have hs := hz.1
  have hd := c.diff_pos
  have hD : 0 ≤ D := by unfold D Profile.commonLoss; positivity
  refine ⟨hD, ?_, mul_le_mul_of_nonneg_left (sum_sq_lower N x y) hD⟩
  rw [size_sq, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [Pi.add_apply]
  by_cases hj : i < J
  · have hx : x i = 0 := ite_eq_left hj
    have hy : y i = 0 := ite_eq_left hj
    simp [hx, hy]
  have hr := (hz.2.2 i (le_of_not_gt hj) (mem_range.mp hi)).1
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (show 0 ≤ P.cζ*c.D by positivity)))
    (sq_nonneg _)

theorem tail_resistive_split (P : Profile) (c : Params) (hP : P.Valid)
    (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :
    TailSteps.resistive P c k N x y = P.aE*c.α*TailSteps.size N x^2 +
      TailSteps.self P c k N x + TailSteps.square P c k N x y + TailSteps.mixed P c k N x y ∧
    0 ≤ TailSteps.self P c k N x ∧ 0 ≤ TailSteps.square P c k N x y := by
  obtain ⟨he,_,hb,_⟩ := hP
  have ha := c.coupling_nonneg
  refine ⟨?_, sum_nonneg (fun i _ => ?_), sum_nonneg (fun i _ => ?_)⟩
  · simp only [TailSteps.resistive, TailSteps.self, TailSteps.square, TailSteps.mixed,
      size_sq, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [resistive]
    ring
  · have hr : 0 < spectrum (i+1) k := by unfold spectrum; positivity
    positivity
  · positivity

theorem tail_resistive_bound (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let loss := P.aE*c.α*(1+P.cφ)*TailSteps.size N x*TailSteps.size N y/s
    |TailSteps.mixed P c k N x y| ≤ loss ∧
    P.aE*c.α*TailSteps.size N x^2 - loss ≤ TailSteps.resistive P c k N x y := by
  intro x y loss
  have he := hP.1
  have hb := hP.2.2.1
  have ha := c.coupling_nonneg
  have hs := hz.1
  let A := P.aE*c.α*(1+P.cφ)
  have hA : 0 ≤ A := by unfold A; positivity
  have bound : |TailSteps.mixed P c k N x y| ≤ loss := by
    unfold TailSteps.mixed
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ i ∈ range N, A*s⁻¹*(‖x i‖*‖y i‖)) ?_ ?_
    · apply sum_le_sum
      intro i hi
      by_cases hj : i < J
      · have hx : x i = 0 := ite_eq_left hj
        simp [hx, realPair]
      have hr := (hz.2.2 i (le_of_not_gt hj) (mem_range.mp hi)).1
      have hr' := hs.trans_le hr
      rw [abs_mul, abs_of_nonneg (show 0 ≤ A*(spectrum (i+1) k)⁻¹ by positivity)]
      have hi' := one_div_le_one_div_of_le hs hr
      simp only [one_div] at hi'
      exact mul_le_mul (mul_le_mul_of_nonneg_left hi' hA) (pair_bound _ _) (abs_nonneg _) (by positivity)
    · rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (length_product N x y)
        (show 0 ≤ A*s⁻¹ by positivity)).trans_eq ?_
      change A*s⁻¹*(TailSteps.size N x*TailSteps.size N y) =
        A*TailSteps.size N x*TailSteps.size N y/s
      ring
  obtain ⟨split,hn,hz'⟩ := tail_resistive_split P c hP k N x y
  exact ⟨bound, by linarith only [split, hn, hz', (abs_le.mp bound).1]⟩

theorem tail_enstrophy_mixed (P : Profile) (c : Params) (hP : P.Valid)
    (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :
    P.cζ*c.α*(TailSteps.size N x^2 - TailSteps.size N x*TailSteps.size N y) ≤
      TailSteps.remainder P c k N x y := by
  obtain ⟨_,_,_,hζ,_⟩ := hP
  have ha := c.coupling_nonneg
  unfold TailSteps.remainder
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [pair_sum, pair_self, sum_add_distrib, ← size_sq]
  have hp : 0 ≤ ∑ i ∈ range N, spectrum (i+1) k *
      ‖-(x i+y i)/(spectrum (i+1) k:ℂ)‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (by unfold spectrum; positivity) (sq_nonneg _)
  linarith only [hp, pair_lower N x y]

open Set in
theorem tail_weight_floor (P : Profile) (hP : P.Valid) (p : ℝ)
    (hp : ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r) (N : ℕ) (y : ℕ → ℂ) :
    p*TailSteps.size N y^2 ≤ TailSteps.weighted P N y := by
  have hv : ∀ e ∈ P.p, 0 < e.1 := hP.2.2.2.2.2.2.2.1.2
  have coeff (w z : ℂ) (a : ℝ) : realPair w ((a:ℂ)*z) = a * realPair w z := by
    simp [realPair]
    ring
  have id : TailSteps.weighted P N y =
      ∫ r in (0:ℝ)..1, (1 + cosSeries P.p r) * ‖Weight.polynomial N y r‖^2 := by
    rw [Weighted.cosine_poly P.p hv]
    simp only [TailSteps.weighted, pair_sum, pair_self, sum_add_distrib, cosAction,
      Weighted.pair_sum_right, coeff]
  rw [id, size_sq, ← Weighted.norm_poly, ← intervalIntegral.integral_const_mul]
  have hc : Continuous (fun r => ‖Weight.polynomial N y r‖^2) :=
    (Weighted.polynomial_cont N y).norm.pow _
  have hw : Continuous (fun r => 1 + cosSeries P.p r) :=
    continuous_const.add (Master.series_cont P.p)
  exact intervalIntegral.integral_mono_on zero_le_one
    ((hc.const_mul _).intervalIntegrable _ _) ((hw.mul hc).intervalIntegrable _ _)
    (fun r hr => mul_le_mul_of_nonneg_right (hp r hr) (sq_nonneg _))

end Transport.Proofs
end
