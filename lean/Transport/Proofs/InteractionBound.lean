/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.BlockInteraction
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Real
namespace Transport.Proofs.Tail

def charge (P : Profile) (r : ℝ) :=
  P.γ * amplitude P.p + 4*r*(P.aE*amplitude P.a + P.aQ*amplitude P.b)

def fee (P : Profile) (r : ℝ) (n q u v w : ℂ) :=
  P.γ*(‖w‖*‖q‖) + 2*r*P.aE*(‖u‖*‖n‖ + ‖u‖*‖q‖) +
    2*r*P.aQ*(‖v‖*‖n‖ + ‖v‖*‖q‖)

lemma fee_nonneg (P : Profile) (hP : P.Valid) {r : ℝ} (hr : 0 ≤ r) (n q u v w : ℂ) :
    0 ≤ fee P r n q u v w := by
  obtain ⟨he,hq,_,_,hg,_⟩ := hP
  unfold fee
  positivity

lemma link_bound (P : Profile) (hP : P.Valid) {t r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r)
    (n q u v w : ℂ) : |link P t n q u v w| ≤ fee P r n q u v w := by
  obtain ⟨he,hq,_,_,hg,_⟩ := hP
  have hu (x : ℂ) : |realPair x (Complex.I*(n+q))| ≤ ‖x‖*‖n‖ + ‖x‖*‖q‖ := by
    rw [← mul_add]
    exact (pair_I x _).trans (mul_le_mul_of_nonneg_left (norm_add_le n q) (norm_nonneg x))
  have hw : |P.γ*realPair q w| ≤ P.γ*(‖w‖*‖q‖) := by
    rw [abs_mul,abs_of_nonneg hg,mul_comm ‖w‖]
    exact mul_le_mul_of_nonneg_left (pair_bound _ _) hg
  have hx (e : ℝ) (h : 0 ≤ e) (x : ℂ) :
      |2*t*e*realPair x (Complex.I*(n+q))| ≤ 2*r*e*(‖x‖*‖n‖ + ‖x‖*‖q‖) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*t*e by positivity)]
    exact mul_le_mul (by gcongr) (hu x) (abs_nonneg _) (by have := ht.trans hr; positivity)
  unfold link fee
  rw [mul_add,← mul_assoc (2*t),← mul_assoc (2*t),← add_assoc]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hw (hx _ he u))) (hx _ hq v))

lemma action_mass (N : ℕ) (a : Harmonics) {x y : ℕ → ℂ} {X Y : ℝ}
    (hx : length₂ N x ≤ X) (hy : length₂ N y ≤ Y) :
    ∑ i ∈ range N, ‖cosAction a N x i‖*‖y i‖ ≤ amplitude a*X*Y := by
  have ha := amp_nonneg a
  have hX := (length_nonneg _ _).trans hx
  have hy' := length_nonneg N y
  exact (action_product a N x y).trans (by gcongr)

lemma component_bound (N : ℕ) (x y : ℕ → ℂ) :
    length₂ N x ≤ √(modeMass N x y) ∧ length₂ N y ≤ √(modeMass N x y) := by
  rw [modeMass,sum_add_distrib]
  exact ⟨Real.sqrt_le_sqrt (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)),
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))⟩

lemma interaction_bound (P : Profile) (k : ℝ) (hP : P.Valid) (hk : 0 < k)
    {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (n q x y : ℕ → ℂ)
    (hearly : ∀ i < N, interaction P k N n q x y i = 0 ∨ k/spectrum (i+1) k ≤ r) :
    -(charge P r * √(modeMass N x y) * √(modeMass N n q)) ≤
      ∑ i ∈ range N, interaction P k N n q x y i := by
  apply (abs_le.mp _).1
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let F := fun i => fee P r (n i) (q i) (cosAction P.a N x i) (cosAction P.b N y i)
    (cosAction P.p N y i)
  have hb (i : ℕ) (hi : i ∈ range N) : |interaction P k N n q x y i| ≤ F i := by
    rcases hearly i (mem_range.mp hi) with h|h
    · rw [h,abs_zero]
      exact fee_nonneg P hP hr _ _ _ _ _
    · exact link_bound P hP (by unfold spectrum; positivity) h _ _ _ _ _
  refine (sum_le_sum hb).trans ?_
  obtain ⟨he,hf,_,_,hg,_⟩ := hP
  obtain ⟨hx,hy⟩ := component_bound N x y
  obtain ⟨hn,hq⟩ := component_bound N n q
  have hb₁ := mul_le_mul_of_nonneg_left (action_mass N P.p hy hq) hg
  have hb₂ := mul_le_mul_of_nonneg_left
    (add_le_add (action_mass N P.a hx hn) (action_mass N P.a hx hq))
    (show 0 ≤ 2*r*P.aE by positivity)
  have hb₃ := mul_le_mul_of_nonneg_left
    (add_le_add (action_mass N P.b hy hn) (action_mass N P.b hy hq))
    (show 0 ≤ 2*r*P.aQ by positivity)
  simp only [F,fee,sum_add_distrib,← mul_sum]
  exact (add_le_add (add_le_add hb₁ hb₂) hb₃).trans_eq (by unfold charge; ring)

end Transport.Proofs.Tail
end
