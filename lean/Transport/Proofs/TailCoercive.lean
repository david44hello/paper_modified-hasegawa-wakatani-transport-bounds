/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailLower
import Transport.Proofs.Arithmetic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Finset
namespace Transport.Proofs
namespace Tail

private lemma summed_lower (P : Profile) (c : Params) (hP : P.Valid)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (N : ℕ) (x y : ℕ → ℂ) :
    P.tailA c s t * length₂ N x ^ 2 + P.tailB c s t * length₂ N y ^ 2 -
      2 * P.tailC c s t * length₂ N x * length₂ N y ≤
    ∑ i ∈ range N, lower P c s t (x i) (y i) (cosAction P.a N x i)
      (cosAction P.b N y i) (cosAction P.p N y i) := by
  obtain ⟨he,hf,hb,hz,hg,_⟩ := hP
  have hc : 0 ≤ cross P c s t := by
    have hD := c.diff_pos
    have ha := c.coupling_nonneg
    unfold cross Profile.commonLoss
    positivity
  simp only [lower,sum_sub_distrib,sum_add_distrib,← mul_sum,← length_sq]
  have hu := mul_le_mul_of_nonneg_left
    (add_le_add (action_product P.a N x x) (action_product P.a N x y))
    (show 0 ≤ 2*t*P.aE by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (add_le_add (action_product P.b N y x) (action_product P.b N y y))
    (show 0 ≤ 2*t*P.aQ by positivity)
  have hw := mul_le_mul_of_nonneg_left (action_product P.p N y y) hg
  have hm := mul_le_mul_of_nonneg_left (length_product N x y) hc
  refine le_trans ?_ (sub_le_sub (sub_le_sub (sub_le_sub
    (sub_le_sub (le_refl _) hm) hw) hu) hv)
  apply le_of_eq
  unfold Profile.tailA Profile.tailB Profile.tailC diagN diagQ cross
  ring

lemma high_bound (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (hk : 0 < k) (hs : 0 < s) (ht : 0 ≤ t)
    (J N : ℕ) (n q : ℕ → ℂ)
    (hspec : ∀ i : ℕ, J ≤ i → i < N →
      s ≤ spectrum (i+1) k ∧ k / spectrum (i+1) k ≤ t) :
    let x := high J n
    let y := high J q
    P.tailA c s t * length₂ N x ^ 2 + P.tailB c s t * length₂ N y ^ 2 -
      2 * P.tailC c s t * length₂ N x * length₂ N y ≤ P.block c k N x y := by
  intro x y
  refine (summed_lower P c hP hs ht N x y).trans ?_
  unfold Profile.block
  apply sum_le_sum
  intro i hi
  change lower P c s t (x i) (y i) _ _ _ ≤ entry P c k (spectrum (i+1) k)
    (x i) (y i) (cosAction P.a N x i) (cosAction P.b N y i) (cosAction P.p N y i)
  by_cases h : i < J
  · have hx : x i = 0 := ite_eq_left h
    have hy : y i = 0 := ite_eq_left h
    rw [hx,hy,zero_entry]
    simp [lower]
  · obtain ⟨hr,ht'⟩ := hspec i (le_of_not_gt h) (mem_range.mp hi)
    exact entry_floor P c hP hk hs hr ht' _ _ _ _ _

end Tail
open Tail

theorem tail_coercivity (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (hk : 0 < k) (hs : 0 < s) (ht : 0 ≤ t) (hpos : P.TailTest c s t)
    (J N : ℕ) (n q : ℕ → ℂ)
    (hspec : ∀ i : ℕ, J ≤ i → i < N →
      s ≤ spectrum (i+1) k ∧ k / spectrum (i+1) k ≤ t) :
    0 < P.tailMargin c s t ∧
    P.tailMargin c s t * modeMass N (high J n) (high J q) ≤
      P.block c k N (high J n) (high J q) := by
  obtain ⟨hp,hb⟩ := tail_floor _ _ _ (length₂ N (high J n)) (length₂ N (high J q))
    hpos.1 hpos.2.1 hpos.2.2
  refine ⟨hp,?_⟩
  rw [modeMass,sum_add_distrib,← length_sq,← length_sq]
  exact hb.trans (high_bound P c hP k s t hk hs ht J N n q hspec)

end Transport.Proofs
end
