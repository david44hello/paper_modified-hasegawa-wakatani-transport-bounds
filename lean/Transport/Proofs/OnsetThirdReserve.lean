/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetHalfReserve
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

private lemma third_costs (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    1/b c r (spectrum 3 k) ≤ thirdCost c r ∧
    1/(2*a c r (spectrum 3 k)) + 64*π^4*r^2/b c r (spectrum 3 k) ≤ thirdCost c r := by
  have hs := spectral_pos (by decide : 1 ≤ 3) 0
  have ht : spectrum 3 0 ≤ spectrum 3 k := by simp [spectrum,sq_nonneg k]
  have ha := a_pos c hr hs
  have hb := b_pos c hr hs
  have h₁ := a_mono c r ht
  have h₂ := b_mono c hr hs ht
  unfold thirdCost
  exact ⟨le_trans (by gcongr) (le_max_left _ _), le_trans (by gcongr) (le_max_right _ _)⟩

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_third_reserve (c : Params) (r δ η k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : δ ∈ Ioc (0:ℝ) 1) (he : 0 ≤ η) (hk : 0 < k) (n φ : ℕ → ℂ) :
    let κ := Onset.kappa c r δ
    let U := Onset.U c r k n 2
    let V := Onset.V c r k φ 2
    let a := Onset.a c r (spectrum 3 k)
    let b := Onset.b c r (spectrum 3 k)
    k*η*‖n 0*φ 2‖ ≤ κ/4*V^2 + k^2*η^2/(κ*b)*‖n 0‖^2 ∧
    k*η*‖n 2*φ 0‖ ≤ κ/2*U^2 + k^2*η^2/(2*κ*a)*‖φ 0‖^2 ∧
    8*π^2*r*k*η*‖φ 0*φ 2‖ ≤ κ/4*V^2 + 64*π^4*r^2*k^2*η^2/(κ*b)*‖φ 0‖^2 ∧
    |Onset.edge r η k n φ 0| ≤ κ/2*(U^2+V^2) +
      k^2*η^2*Onset.thirdCost c r/κ*(‖n 0‖^2+‖φ 0‖^2) := by
  intro κ U V a b
  have hκ : 0 < κ := (kappa_range c hr hd).1
  have hs := spectral_pos (by decide : 1 ≤ 3) k
  have ha : 0 < a := a_pos c hr hs
  have hb : 0 < b := b_pos c hr hs
  have hU : U^2 = a*‖n 2‖^2 := by
    change (√a*‖n 2‖)^2 = _
    rw [mul_pow, Real.sq_sqrt ha.le]
  have hV : V^2 = b*‖φ 2‖^2 := by
    change (√b*‖φ 2‖)^2 = _
    rw [mul_pow, Real.sq_sqrt hb.le]
  have h₁ : k*η*‖n 0*φ 2‖ ≤ κ/4*V^2 + k^2*η^2/(κ*b)*‖n 0‖^2 := by
    rw [hV,norm_mul]
    have h := young (A := k^2*η^2/(κ*b)) (B := κ/4*b) (X := k*η)
      (x := ‖n 0‖) (y := ‖φ 2‖) (by positivity) (by positivity) (le_of_eq (by field_simp))
    linarith only [h]
  have h₂ : k*η*‖n 2*φ 0‖ ≤ κ/2*U^2 + k^2*η^2/(2*κ*a)*‖φ 0‖^2 := by
    rw [hU,norm_mul]
    have h := young (A := k^2*η^2/(2*κ*a)) (B := κ/2*a) (X := k*η)
      (x := ‖φ 0‖) (y := ‖n 2‖) (by positivity) (by positivity) (le_of_eq (by field_simp; norm_num))
    linarith only [h]
  have h₃ : 8*π^2*r*k*η*‖φ 0*φ 2‖ ≤ κ/4*V^2 + 64*π^4*r^2*k^2*η^2/(κ*b)*‖φ 0‖^2 := by
    rw [hV,norm_mul]
    have h := young (A := 64*π^4*r^2*k^2*η^2/(κ*b)) (B := κ/4*b) (X := 8*π^2*r*k*η)
      (x := ‖φ 0‖) (y := ‖φ 2‖) (by positivity) (by positivity) (le_of_eq (by field_simp; ring))
    linarith only [h]
  refine ⟨h₁,h₂,h₃,?_⟩
  have hc : 1/b ≤ thirdCost c r ∧ 1/(2*a)+64*π^4*r^2/b ≤ thirdCost c r :=
    third_costs c hr k
  have hx := mul_le_mul_of_nonneg_left hc.1 (by positivity : 0 ≤ k^2*η^2/κ*‖n 0‖^2)
  have hy := mul_le_mul_of_nonneg_left hc.2 (by positivity : 0 ≤ k^2*η^2/κ*‖φ 0‖^2)
  have he₀ := (onset_pair r η k hr he hk n φ 0).2
  simp only [Nat.cast_zero,zero_add] at he₀
  simp only [div_eq_mul_inv,mul_inv_rev] at hx hy h₁ h₂ h₃ he₀ ⊢
  linarith only [he₀,h₁,h₂,h₃,hx,hy]

theorem onset_third_mono (c : Params) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fun k => Onset.a c r (spectrum 3 k)) (Ici 0) ∧
    StrictMonoOn (fun k => Onset.b c r (spectrum 3 k)) (Ici 0) := by
  have hd := c.diff_pos
  have h₀ := hr.1
  have h₁ := sub_pos.mpr hr.2
  have hs : StrictMonoOn (spectrum 3) (Ici 0) := by
    intro x hx y _ h
    exact add_lt_add_right (pow_lt_pow_left₀ h (mem_Ici.mp hx) (by decide : 2 ≠ (0:ℕ))) _
  constructor
  · intro x hx y hy h
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hs hx hy h) hd) _
  · intro x hx y hy h
    have hst := hs hx hy h
    have hu := spectral_pos (by decide : 1 ≤ 3) x
    have hv := hu.trans hst
    dsimp only [b]
    gcongr

end Transport.Proofs
end
