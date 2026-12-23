/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailEntry
public import Transport.Defs.TailSteps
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

open Tail

namespace TailEstimate

lemma size_sq (N : ℕ) (x : ℕ → ℂ) :
    TailSteps.size N x ^ 2 = ∑ i ∈ range N, ‖x i‖^2 := length_sq N x

lemma pair_linear (u v : ℝ) (a b z : ℂ) :
    realPair ((u:ℂ)*a + (v:ℂ)*b) z = u*realPair a z + v*realPair b z := by
  simp [realPair]
  ring

lemma pair_constant (u v : ℝ) (a b : ℂ) :
    realPair ((u:ℂ)*a + (v:ℂ)*b) (Complex.I*(a+b)) =
      (u-v)*realPair a (Complex.I*b) := by
  simp [realPair]
  ring

lemma rate {k s t : ℝ} {J N i : ℕ} (hz : TailSteps.Zone k s t J N)
    (hi : i ∈ range N) (hj : J ≤ i) :
    |2*(k/spectrum (i+1) k)| ≤ 2*t := by
  obtain ⟨hr,ht⟩ := hz.2.2 i hj (mem_range.mp hi)
  rw [abs_mul, abs_div, abs_of_pos (hz.1.trans_le hr), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

end TailEstimate
open TailEstimate

theorem tail_decomposition (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :
    P.block c k N x y =
      P.aE*c.D*TailSteps.diffusion k N x + P.aQ*c.D*TailSteps.diffusion k N y +
      TailSteps.common P c k N x y + TailSteps.resistive P c k N x y +
      TailSteps.remainder P c k N x y + P.γ*TailSteps.weighted P N y +
      TailSteps.constant k (-P.aE*c.G+P.lam/2) (P.aQ*c.G) N x y +
      TailSteps.oscillatory P k N x y := by
  simp only [Profile.block, TailSteps.diffusion, TailSteps.common, TailSteps.resistive,
    TailSteps.remainder, TailSteps.weighted, TailSteps.constant, TailSteps.oscillatory,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [drift, pair_constant, pair_linear, Profile.commonLoss]
  ring

theorem tail_constant_self (k u v : ℝ) (N : ℕ) (x y : ℕ → ℂ) :
    TailSteps.constant k u 0 N x 0 = 0 ∧ TailSteps.constant k 0 v N 0 y = 0 ∧
    TailSteps.constant k u v N x y =
      ∑ i ∈ Finset.range N, 2*(k/spectrum (i+1) k)*(u-v)*realPair (x i) (Complex.I*y i) := by
  have split (a b : ℝ) (f g : ℕ → ℂ) :
      TailSteps.constant k a b N f g =
        ∑ i ∈ range N, 2*(k/spectrum (i+1) k)*(a-b)*realPair (f i) (Complex.I*g i) := by
    unfold TailSteps.constant
    exact sum_congr rfl fun i _ => by rw [pair_constant, ← mul_assoc]
  exact ⟨by simp [split, realPair], by simp [split, realPair], split u v x y⟩

theorem tail_constant_bound (u v : ℝ) (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    |TailSteps.constant k u v N x y| ≤ 2*t*|u-v| * TailSteps.size N x*TailSteps.size N y := by
  intro x y
  have ht := hz.2.1
  rw [(tail_constant_self k u v N x y).2.2]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ range N, 2*t*|u-v| * (‖x i‖*‖y i‖)) ?_ ?_
  · apply sum_le_sum
    intro i hi
    by_cases hj : i < J
    · have hx : x i = 0 := ite_eq_left hj
      simp [hx, realPair]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (rate hz hi (le_of_not_gt hj)) (abs_nonneg _))
      (pair_I _ _) (abs_nonneg _) (by positivity)
  · rw [← mul_sum, mul_assoc (2*t*|u-v|)]
    exact mul_le_mul_of_nonneg_left (length_product N x y) (by positivity)

theorem tail_oscillatory_bound (P : Profile) (hP : P.Valid) (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let f := P.aE*amplitude P.a
    let h := P.aQ*amplitude P.b
    let X := TailSteps.size N x
    let Y := TailSteps.size N y
    |TailSteps.oscillatory P k N x y| ≤ 2*t*f*X^2 + 2*t*h*Y^2 + 2*t*(f+h)*X*Y := by
  intro x y f h X Y
  let u := cosAction P.a N x
  let v := cosAction P.b N y
  have ht := hz.2.1
  have he := hP.1
  have hq := hP.2.1
  have bound (i : ℕ) (hi : i ∈ range N) :
      |2*(k/spectrum (i+1) k)*realPair ((P.aE:ℂ)*u i + (P.aQ:ℂ)*v i)
        (Complex.I*(x i + y i))| ≤
        2*t*(P.aE*(‖u i‖*‖x i‖ + ‖u i‖*‖y i‖) + P.aQ*(‖v i‖*‖x i‖ + ‖v i‖*‖y i‖)) := by
    by_cases hj : i < J
    · have hx : x i = 0 := ite_eq_left hj
      have hy : y i = 0 := ite_eq_left hj
      simp [hx, hy, realPair]
    have term (b : ℝ) (hb : 0 ≤ b) (z : ℂ) :
        |b*realPair z (Complex.I*(x i+y i))| ≤ b*(‖z‖*‖x i‖ + ‖z‖*‖y i‖) := by
      rw [abs_mul, abs_of_nonneg hb, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((pair_I _ _).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg z))) hb
    rw [abs_mul, pair_linear]
    exact mul_le_mul (rate hz hi (le_of_not_gt hj))
      ((abs_add_le _ _).trans (add_le_add (term _ he _) (term _ hq _)))
      (abs_nonneg _) (by positivity)
  unfold TailSteps.oscillatory
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum bound).trans ?_)
  simp only [← mul_sum, sum_add_distrib]
  have hu := mul_le_mul_of_nonneg_left
    (add_le_add (action_product P.a N x x) (action_product P.a N x y)) he
  have hv := mul_le_mul_of_nonneg_left
    (add_le_add (action_product P.b N y x) (action_product P.b N y y)) hq
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv)
    (show 0 ≤ 2*t by positivity)).trans_eq ?_
  change _ = 2*t*(P.aE*amplitude P.a)*length₂ N x^2 +
    2*t*(P.aQ*amplitude P.b)*length₂ N y^2 +
    2*t*(P.aE*amplitude P.a + P.aQ*amplitude P.b)*length₂ N x*length₂ N y
  ring

end Transport.Proofs
end
