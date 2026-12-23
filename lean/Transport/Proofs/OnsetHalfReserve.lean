/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetRatios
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

private lemma pair_charge {A B C w κ x y : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hw : w/√(A*B) ≤ 1/C) (he : 0 ≤ η) (hu : η ≤ κ/4*C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    η*w*x*y ≤ κ/4*(√A*x)*(√B*y) := by
  have hbnd := mul_le_mul_of_nonneg_left hw he
  have hi : η*(w/√(A*B)) ≤ κ/4 := by
    refine hbnd.trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hc]
    exact hu
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),Real.sqrt_mul ha.le] at hi
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hx) hy).trans_eq (by ring)

private lemma twice_charged (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (J N : ℕ) :
    (∑ i ∈ Finset.Ico J (N-2), (f i + f (i+2))) ≤ 2*∑ i ∈ Finset.Ico J N, f i := by
  let S := Finset.Ico J (N-2)
  have hs : S ⊆ Finset.Ico J N := by
    intro i hi
    simp only [S, Finset.mem_Ico] at hi ⊢
    omega
  have hsi : S.image (fun i => i+2) ⊆ Finset.Ico J N := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    simp only [S,Finset.mem_Ico] at hx ⊢
    omega
  rw [Finset.sum_add_distrib,two_mul]
  apply add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i))
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsi (fun i _ _ => hf i)
  rw [Finset.sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)] at ht
  exact ht

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_pair_budget (c : Params) (r δ η k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : δ ∈ Ioc (0:ℝ) 1) (he : η ∈ Icc 0 (Onset.etaMax c r δ)) (hk : 0 < k)
    (n φ : ℕ → ℂ) (i : ℕ) :
    let κ := Onset.kappa c r δ
    let U := Onset.U c r k n
    let V := Onset.V c r k φ
    let T := κ/4*(U i*V (i+2)+U (i+2)*V i+V i*V (i+2))
    |Onset.edge r η k n φ i| ≤ T ∧
    T ≤ κ/8*(U i^2+U (i+2)^2+2*V i^2+2*V (i+2)^2) := by
  intro κ U V T
  have hκ : 0 < κ := (kappa_range c hr hd).1
  have hd' := c.diff_pos
  have hr' := hr.1
  have hx : η ≤ κ/4*(2*π^3*c.D*√r) := he.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (by positivity : 0 ≤ κ/4))
  have hy : η ≤ κ/4*(π^3*c.D/4) := he.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity : 0 ≤ κ/4))
  let s := spectrum (i+1) k
  let t := spectrum (i+3) k
  have hs : 0 < s := spectral_pos (Nat.succ_pos i) k
  have ht : 0 < t := spectral_pos (by omega : 1 ≤ i+3) k
  have ha := a_pos c hr hs
  have hb := b_pos c hr hs
  have ha' := a_pos c hr ht
  have hb' := b_pos c hr ht
  obtain ⟨h₁,h₂,h₃⟩ := onset_pair_ratios c r k hr hk _ (Nat.succ_pos i)
  have h₄ : 4*π^2*r*((i:ℝ)+2)*k / √(b c r s*b c r t) ≤ 1/(π^3*c.D/4) := by
    rw [show (i:ℝ)+2 = ↑(i+1:ℕ)+1 by push_cast; ring]
    refine (h₂.trans h₃).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show 0 < π^3*c.D by positivity]
  have he₁ := pair_charge ha hb' (by positivity) ((le_max_left _ _).trans h₁) he.1 hx
    (norm_nonneg (n i)) (norm_nonneg (φ (i+2)))
  have he₂ := pair_charge ha' hb (by positivity) ((le_max_right _ _).trans h₁) he.1 hx
    (norm_nonneg (n (i+2))) (norm_nonneg (φ i))
  have he₃ := pair_charge hb hb' (by positivity) h₄ he.1 hy
    (norm_nonneg (φ i)) (norm_nonneg (φ (i+2)))
  constructor
  · refine (onset_pair r η k hr he.1 hk n φ i).2.trans ?_
    rw [norm_mul,norm_mul,norm_mul]
    change _ ≤ κ/4*(√(a c r s)*‖n i‖*(√(b c r t)*‖φ (i+2)‖) +
      √(a c r t)*‖n (i+2)‖*(√(b c r s)*‖φ i‖) +
      √(b c r s)*‖φ i‖*(√(b c r t)*‖φ (i+2)‖))
    linarith only [he₁,he₂,he₃]
  · unfold T
    linarith only [mul_nonneg hκ.le (sq_nonneg (U i-V (i+2))),
      mul_nonneg hκ.le (sq_nonneg (U (i+2)-V i)),
      mul_nonneg hκ.le (sq_nonneg (V i-V (i+2)))]

theorem onset_half_reserve (c : Params) (r δ K₀ η k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : δ ∈ Ioc (0:ℝ) 1) (he : η ∈ Icc 0 (Onset.etaMax c r δ)) (hk : 0 < k)
    (n φ : ℕ → ℂ) (N : ℕ) :
    let J : ℕ := if k ≤ K₀ then 1 else 0
    (∑ i ∈ Finset.Ico J (N-2), |Onset.edge r η k n φ i|) ≤
      Onset.kappa c r δ/2 *
        ∑ i ∈ Finset.Ico J N, (Onset.U c r k n i ^ 2 + Onset.V c r k φ i ^ 2) := by
  intro J
  let U := Onset.U c r k n
  let V := Onset.V c r k φ
  let f (i : ℕ) := U i^2+V i^2
  let κ := kappa c r δ
  have hκ : 0 < κ := (kappa_range c hr hd).1
  calc
    _ ≤ ∑ i ∈ Finset.Ico J (N-2), κ/4*(f i+f (i+2)) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨ha,hb⟩ := onset_pair_budget c r δ η k hr hd he hk n φ i
      refine (ha.trans hb).trans ?_
      change κ/8*(U i^2+U (i+2)^2+2*V i^2+2*V (i+2)^2) ≤ _
      unfold f
      linarith only [mul_nonneg hκ.le (sq_nonneg (U i)),mul_nonneg hκ.le (sq_nonneg (U (i+2)))]
    _ ≤ κ/4*(2*∑ i ∈ Finset.Ico J N, f i) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (twice_charged f (fun i => by unfold f; positivity) J N)
        (by positivity)
    _ = κ/2*∑ i ∈ Finset.Ico J N, f i := by ring

end Transport.Proofs
end
