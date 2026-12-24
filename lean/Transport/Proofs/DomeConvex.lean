/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeLimit
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Mul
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

/-- After division by the squared frequency, one strictly convex reciprocal
and a convex polynomial remain. The cubic coefficient can vanish. -/
lemma reciprocal_sum {a b c d e : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    StrictConvexOn ℝ (Ioi (0:ℝ)) (fun x => a/x+b+c*x+d*x^2+e*x^3) := by
  have h₁ : StrictConvexOn ℝ (Ioi (0:ℝ)) (fun x => a/x) := by
    have h := strictConvexOn_zpow (m := -1) (by decide) (by decide)
    refine ⟨h.1, ?_⟩
    intro x hx y hy hn u v hu hv huv
    have hlt := mul_lt_mul_of_pos_left (h.2 hx hy hn hu hv huv) ha
    simp only [zpow_neg_one, smul_eq_mul, div_eq_mul_inv] at hlt ⊢
    linarith only [hlt]
  have h₂ := (convexOn_id (convex_Ioi (0:ℝ)) : ConvexOn ℝ _ _).smul hc
  have h₃ := ((convexOn_pow (𝕜 := ℝ) 2).subset Ioi_subset_Ici_self (convex_Ioi _)).smul hd
  have h₄ := ((convexOn_pow (𝕜 := ℝ) 3).subset Ioi_subset_Ici_self (convex_Ioi _)).smul he
  exact (((h₁.add_const b).add_convexOn h₂).add_convexOn h₃).add_convexOn h₄

lemma H_convex : StrictConvexOn ℝ (Ioi (0:ℝ)) Dome.H := by
  let x : ℝ := 197/20
  let a := x*(13+6*x)
  let b := 13+12*x
  let c := 1+x+x^2/50
  let d := 1+x/25
  let u : ℝ := 28/169
  have hx : 0 < x := by unfold x; norm_num
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have hu : 0 < u := by unfold u; norm_num
  refine (reciprocal_sum (a := u*a*c) (b := u*(b*c+a*d))
    (c := u*(6*c+b*d+a/50)) (d := u*(6*d+b/50)) (e := u*6/50)
    (by positivity) (by positivity) (by positivity) (by positivity)).congr ?_
  intro t ht
  have hp : 0 < t := ht
  unfold Dome.H a b c d u x
  field_simp
  ring

/-- On the positive square lattice, the next secant endpoints after 4 are
9 and larger. Strict convexity transfers the gap at 9 to every larger point. -/
lemma minimum_four {f : ℝ → ℝ} (hc : StrictConvexOn ℝ (Ioi 0) f)
    (h₁ : f 4 < f 1) (h₉ : f 4 < f 9) (m : ℕ) (hm : 1 ≤ m) (hne : m ≠ 2) :
    f 4 < f ((m:ℝ)^2) := by
  rcases (show m = 1 ∨ m = 3 ∨ 4 ≤ m by omega) with h|h|h
  · simpa [h] using h₁
  · norm_num [h]
    exact h₉
  have ht : 9 < (m:ℝ)^2 := by nlinarith [show 4 ≤ (m:ℝ) by exact_mod_cast h]
  have ha := hc.secant_strict_mono_aux2 (show (4:ℝ) ∈ Ioi 0 by norm_num)
    (show (m:ℝ)^2 ∈ Ioi 0 by exact (by linarith : (0:ℝ) < (m:ℝ)^2))
    (by norm_num : (4:ℝ) < 9) ht
  have hp := lt_trans (div_pos (sub_pos.mpr h₉) (by norm_num : 0 < (9:ℝ)-4)) ha
  rw [lt_div_iff₀ (by linarith : 0 < (m:ℝ)^2-4), zero_mul, sub_pos] at hp
  exact hp

end Comparison
open Comparison Stability

theorem dome_convex :
    StrictConvexOn ℝ (Ioi (0:ℝ)) Dome.F ∧ StrictConvexOn ℝ (Ioi (0:ℝ)) Dome.H := by
  obtain ⟨a,b,c,d,ha,_,hc,hd,hf⟩ := dome_discrete_formula.2.2.2.2
  refine ⟨(reciprocal_sum (b := b) ha hc.le hd.le (le_refl 0)).congr ?_, H_convex⟩
  intro x hx
  simpa only [zero_mul,add_zero] using (hf x hx).symm

theorem dome_ray_margins :
    1500 < Dome.H 1 ∧ Dome.H 4 ∈ Ioo (1025:ℝ) 1040 ∧ 1100 < Dome.H 9 ∧
    32^2 < Dome.H 4 ∧ IsLeast (Set.range (fun i : ℕ => Dome.H ((↑(i+1):ℝ)^2))) (Dome.H 4) ∧
    ∀ k : ℕ, 1 ≤ k → k ≠ 2 → Dome.H 4 < Dome.H ((k:ℝ)^2) := by
  have h₁ : 1500 < Dome.H 1 := by norm_num [Dome.H]
  have h₄ : Dome.H 4 ∈ Ioo (1025:ℝ) 1040 := by norm_num [Dome.H]
  have h₉ : 1100 < Dome.H 9 := by norm_num [Dome.H]
  have hm := minimum_four H_convex (by linarith [h₄.2]) (by linarith [h₄.2])
  refine ⟨h₁,h₄,h₉,by linarith [h₄.1], ⟨⟨1,by norm_num⟩, ?_⟩, hm⟩
  rintro _ ⟨i,rfl⟩
  by_cases h : i+1 = 2
  · norm_num [h]
  exact (hm _ (Nat.succ_pos i) h).le

end Transport.Proofs
end
