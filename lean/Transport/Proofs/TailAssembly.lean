/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailLoss
public import Transport.Proofs.Arithmetic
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

open TailEstimate Set

set_option maxHeartbeats 600000 in
theorem tail_quadratic (P : Profile) (c : Params) (hP : P.Valid)
    (p : ℝ) (hp : P.γ = 0 ∨ ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let X := TailSteps.size N x
    let Y := TailSteps.size N y
    P.tailA c s t * X^2 + TailSteps.coeffB P c s t p * Y^2 -
      2*P.tailC c s t * X * Y ≤ P.block c k N x y := by
  intro x y X Y
  have he := hP.1
  have hq := hP.2.1
  have hg := hP.2.2.2.2.1
  have hd := c.diff_pos
  have hn := mul_le_mul_of_nonneg_left (tail_diffusion k s t J N hz n)
    (show 0 ≤ P.aE*c.D by positivity)
  have hy := mul_le_mul_of_nonneg_left (tail_diffusion k s t J N hz q)
    (show 0 ≤ P.aQ*c.D by positivity)
  obtain ⟨_,hc,hc'⟩ := tail_common_loss P c hP k s t J N hz n q
  have hr := (tail_resistive_bound P c hP k s t J N hz n q).2
  have hzeta := tail_enstrophy_mixed P c hP k N x y
  have hw : P.γ*(p*Y^2) ≤ P.γ*TailSteps.weighted P N y := by
    rcases hp with h|h
    · simp [h]
    exact mul_le_mul_of_nonneg_left (tail_weight_floor P hP p h N y) hg
  have hu := (abs_le.mp (tail_constant_bound (-P.aE*c.G+P.lam/2) (P.aQ*c.G)
    k s t J N hz n q)).1
  have hv := (abs_le.mp (tail_oscillatory_bound P hP k s t J N hz n q)).1
  rw [tail_decomposition, Profile.tailA, TailSteps.coeffB, Profile.tailC]
  simp only [div_eq_mul_inv, mul_inv_rev] at hr hu ⊢
  linarith only [hn,hy,hc'.trans hc,hr,hzeta,hw,hu,hv]

theorem tail_general_margin (P : Profile) (c : Params) (hP : P.Valid)
    (p : ℝ) (hp : P.γ = 0 ∨ ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (htest : TailSteps.Test P c s t p) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    0 < TailSteps.margin P c s t p ∧
    TailSteps.margin P c s t p * modeMass N x y ≤ P.block c k N x y := by
  intro x y
  obtain ⟨hδ,hf⟩ := tail_floor _ _ _ (TailSteps.size N x) (TailSteps.size N y)
    htest.1 htest.2.1 htest.2.2
  refine ⟨hδ, ?_⟩
  rw [modeMass, sum_add_distrib, ← size_sq, ← size_sq]
  exact hf.trans (tail_quadratic P c hP p hp k s t J N hz n q)

theorem tail_enstrophy_square (ν α s : ℝ) (n z : ℂ) (hs : 0 < s) (hν : 0 < ν) :
    ν*s*‖z‖^2 + α*realPair n z =
      ν*s*‖z + (↑(α/(2*ν*s)):ℂ)*n‖^2 - α^2/(4*ν*s)*‖n‖^2 := by
  simp only [realPair, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

namespace TailEstimate

private lemma charged (P : Profile) (c : Params) (hζ : 0 ≤ P.cζ) (r s : ℝ)
    (hs : 0 < s) (hr : s ≤ r) (n z : ℂ) :
    -(P.cζ*c.α^2/(4*c.D*s)*‖n‖^2) ≤
    P.cζ*(c.D*r*‖z‖^2 + c.α*r*‖-z/(r:ℂ)‖^2 + c.α*realPair n z) := by
  have hd := c.diff_pos
  have ha := c.coupling_nonneg
  have hr' := hs.trans_le hr
  have hx : 0 ≤ c.α*r*‖-z/(r:ℂ)‖^2 := by positivity
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hd.le) (sq_nonneg ‖z‖)
  have hm : -(c.α^2/(4*c.D*s)*‖n‖^2) ≤ c.D*s*‖z‖^2+c.α*realPair n z := by
    rw [tail_enstrophy_square _ _ _ _ _ hs hd]
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (by positivity)
  have hp := mul_le_mul_of_nonneg_left
    (hm.trans (add_le_add (le_add_of_le_of_nonneg hz hx) le_rfl)) hζ
  exact le_trans (le_of_eq (by ring)) hp

end TailEstimate

theorem tail_secondary (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let base := (TailSteps.withoutEnstrophy P).block c k N x y
    let loss := P.cζ*c.α^2/(4*c.D*s)
    base - loss*TailSteps.size N x^2 ≤ P.block c k N x y ∧
    ∀ δ : ℝ, δ * modeMass N x y ≤ base → (δ-loss) * modeMass N x y ≤ P.block c k N x y := by
  intro x y base loss
  have hζ := hP.2.2.2.1
  have hs := hz.1
  have hd := c.diff_pos
  have h : base - loss*TailSteps.size N x^2 ≤ P.block c k N x y := by
    unfold base
    rw [size_sq, Profile.block, Profile.block, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    simp only [TailSteps.withoutEnstrophy, zero_mul, add_zero]
    by_cases hj : i < J
    · have hx : x i = 0 := ite_eq_left hj
      have hy : y i = 0 := ite_eq_left hj
      simp [hx, hy, realPair]
    have hr := (hz.2.2 i (le_of_not_gt hj) (mem_range.mp hi)).1
    have hi' := charged P c hζ _ _ hs hr (x i) (x i + y i)
    unfold loss
    linarith only [hi']
  refine ⟨h, ?_⟩
  intro δ hδ
  have hl : 0 ≤ loss := by unfold loss; positivity
  have hn : TailSteps.size N x^2 ≤ modeMass N x y := by
    rw [size_sq,modeMass,sum_add_distrib]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  rw [sub_mul]
  exact (sub_le_sub hδ (mul_le_mul_of_nonneg_left hn hl)).trans h

end Transport.Proofs
end
