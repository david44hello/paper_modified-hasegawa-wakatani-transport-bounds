/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Finset
namespace Transport.Proofs.Tail

/-- Coefficients before charging the three nonconstant harmonic profiles. -/
def diagN (P : Profile) (c : Params) (s : ℝ) :=
  P.aE*(c.D*s+c.α) + P.commonLoss c s + P.cζ*c.α

def diagQ (P : Profile) (c : Params) (s : ℝ) :=
  P.aQ*c.D*s + P.γ + P.commonLoss c s

def cross (P : Profile) (c : Params) (s t : ℝ) :=
  2*P.commonLoss c s + P.cζ*c.α + P.aE*c.α*(1+P.cφ)*s⁻¹ +
    2*t*|-P.aE*c.G+P.lam/2-P.aQ*c.G|

def lower (P : Profile) (c : Params) (s t : ℝ) (n q u v w : ℂ) :=
  diagN P c s*‖n‖^2 + diagQ P c s*‖q‖^2 - cross P c s t*(‖n‖*‖q‖) -
    P.γ*(‖w‖*‖q‖) -
    2*t*P.aE*(‖u‖*‖n‖+‖u‖*‖q‖) - 2*t*P.aQ*(‖v‖*‖n‖+‖v‖*‖q‖)

private lemma product_floor {a b x y : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hy : 0 ≤ y)
    (hx : -y ≤ x) : -(b*y) ≤ a*x :=
  (neg_le_neg (mul_le_mul_of_nonneg_right hb hy)).trans
    (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hx ha)

private lemma drift_floor (k r t e f a : ℝ) (n q u v : ℂ)
    (hk : 0 < k) (hr : 0 < r) (ht : k/r ≤ t) (he : 0 ≤ e) (hf : 0 ≤ f) :
    -(t*(|a| * (‖n‖*‖q‖) + e*(‖u‖*‖n‖ + ‖u‖*‖q‖) + f*(‖v‖*‖n‖ + ‖v‖*‖q‖))) ≤
    k/r*(a*realPair n (Complex.I*q) + e*realPair u (Complex.I*(n+q)) +
      f*realPair v (Complex.I*(n+q))) := by
  apply product_floor (by positivity) ht (by positivity)
  have ha : |a*realPair n (Complex.I*q)| ≤ |a| * (‖n‖*‖q‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (pair_I n q) (abs_nonneg _)
  have hx (z : ℂ) : -(‖z‖*‖n‖ + ‖z‖*‖q‖) ≤ realPair z (Complex.I*(n+q)) := by
    rw [← mul_add]
    exact (abs_le.mp ((pair_I z _).trans
      (mul_le_mul_of_nonneg_left (norm_add_le n q) (norm_nonneg z)))).1
  rw [neg_add,neg_add,← mul_neg e,← mul_neg f]
  exact add_le_add (add_le_add (abs_le.mp ha).1 (mul_le_mul_of_nonneg_left (hx u) he))
    (mul_le_mul_of_nonneg_left (hx v) hf)

private lemma resistive_floor {s r b : ℝ} (hs : 0 < s) (hr : s ≤ r) (hb : 0 ≤ b)
    (n q : ℂ) :
    ‖n‖^2 - (1+b)*s⁻¹*(‖n‖*‖q‖) ≤ ‖n‖^2 + (1+b)*r⁻¹*(‖n‖^2+realPair n q) +
      b*(r⁻¹)^2*‖n+q‖^2 := by
  have hr' := hs.trans_le hr
  have hi := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs hr)
    (show 0 ≤ 1+b by positivity)
  simp only [one_div] at hi
  have hp := product_floor (by positivity) hi (by positivity)
    ((abs_le.mp (pair_bound n q)).1.trans (le_add_of_nonneg_left (sq_nonneg ‖n‖)))
  rw [sub_eq_add_neg]
  exact le_add_of_le_of_nonneg (add_le_add le_rfl hp) (by positivity)

private lemma loss_floor (P : Profile) (c : Params) (hP : P.Valid)
    {s r : ℝ} (hs : 0 < s) (hr : s ≤ r) (n q : ℂ) :
    P.commonLoss c s * (‖n‖^2 + ‖q‖^2 - 2*(‖n‖*‖q‖)) ≤
    P.commonLoss c r * ‖n+q‖^2 := by
  obtain ⟨he,_,hb,hz,_⟩ := hP
  have hD := c.diff_pos
  have hl : P.commonLoss c s ≤ P.commonLoss c r :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖n+q‖))
  apply mul_le_mul_of_nonneg_left _ (by unfold Profile.commonLoss; positivity)
  rw [sq_sum]
  linarith only [(abs_le.mp (pair_bound n q)).1]

set_option maxHeartbeats 600000 in
theorem entry_floor (P : Profile) (c : Params) (hP : P.Valid)
    {k r s t : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : s ≤ r) (ht : k/r ≤ t)
    (n q u v w : ℂ) : lower P c s t n q u v w ≤ entry P c k r n q u v w := by
  have hl := loss_floor P c hP hs hr n q
  obtain ⟨he,hf,hb,hz,hg,_⟩ := hP
  have ha := c.coupling_nonneg
  have hD := c.diff_pos
  have hr' := hs.trans_le hr
  have hd (a : ℝ) (h : 0 ≤ a) (x : ℂ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (show 0 ≤ a*c.D by positivity)) (sq_nonneg ‖x‖)
  have hres := mul_le_mul_of_nonneg_left (resistive_floor hs hr hb n q)
    (show 0 ≤ P.aE*c.α by positivity)
  have hen := mul_le_mul_of_nonneg_left
    (add_le_add (show 0 ≤ c.α*r*‖-(n+q)/(r:ℂ)‖^2 by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (‖n‖^2)) (abs_le.mp (pair_bound n q)).1) ha)) hz
  have hv := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (‖q‖^2)) (abs_le.mp (pair_bound q w)).1) hg
  have ho := drift_floor k r t P.aE P.aQ (-P.aE*c.G+P.lam/2-P.aQ*c.G) n q u v hk hr' ht he hf
  rw [entry_exact]
  unfold lower diagN diagQ cross
  linarith only [hd _ he n, hd _ hf q, hl, hres, hen, hv, ho]

end Transport.Proofs.Tail
end
