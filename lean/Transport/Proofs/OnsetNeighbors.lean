/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetEdge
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
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

def halfShare (c : Params) (r δ k : ℝ) (n φ : ℕ → ℂ) (i : ℕ) :=
  kappa c r δ/2 * energyAt c r (spectrum (i+1) k) (n i) (φ i)

variable (H : Setup c r δ K₀ h η)

include H in
lemma Setup.ordinary_edge (hk : 0 < k) (n φ : ℕ → ℂ) (i : ℕ) :
    -edge r η k n φ i ≤ halfShare c r δ k n φ i + halfShare c r δ k n φ (i+2) := by
  have hκ := H.fraction.1
  let s := spectrum (i+1) k
  let t := spectrum (i+3) k
  have hs : 0 < s := spectral_pos (by omega : 1 ≤ i+1) _
  have ht : s ≤ t := spectrum_mono k (by omega)
  have ha := a_pos c H.hr hs
  have hb := b_pos c H.hr hs
  have h1 := H.edge_limits hk i
  have hA := young (x := ‖n i‖) (y := ‖φ (i+2)‖) (by positivity) (by positivity) h1.1
  have hB := young (x := ‖n (i+2)‖) (y := ‖φ i‖) (by positivity) (by positivity) h1.1
  have hC := young (x := ‖φ i‖) (y := ‖φ (i+2)‖) (by positivity) (by positivity) h1.2
  have hm : energyAt c r s (n (i+2)) (φ (i+2)) ≤ energyAt c r t (n (i+2)) (φ (i+2)) :=
    add_le_add (mul_le_mul_of_nonneg_right (a_mono c r ht) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (b_mono c H.hr hs ht) (sq_nonneg _))
  refine (edge_lower H.hr H.amplitude.1 hk n φ i).trans ?_
  unfold halfShare
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity)))
  unfold energyAt s
  unfold s at ha hb
  linarith only [hA,hB,hC,mul_nonneg (mul_nonneg hκ.le ha.le) (sq_nonneg ‖n i‖),
    mul_nonneg (mul_nonneg hκ.le ha.le) (sq_nonneg ‖n (i+2)‖),
    mul_nonneg (mul_nonneg hκ.le hb.le) (sq_nonneg ‖φ i‖),
    mul_nonneg (mul_nonneg hκ.le hb.le) (sq_nonneg ‖φ (i+2)‖)]

include H in
lemma Setup.special_edge (hk : 0 < k) (n φ : ℕ → ℂ) :
    -edge r η k n φ 0 ≤
      firstCost c r δ η k*(‖n 0‖^2+‖φ 0‖^2) + halfShare c r δ k n φ 2 := by
  let κ := kappa c r δ
  let A := a c r (spectrum 3 0)
  let B := b c r (spectrum 3 0)
  let X := k^2*η^2/κ
  have hκ : 0 < κ := H.fraction.1
  have hη := H.amplitude.1
  have hs := spectral_pos (by decide : 1 ≤ 3) 0
  have hA : 0 < A := a_pos c H.hr hs
  have hB : 0 < B := b_pos c H.hr hs
  have hX : 0 < X := by unfold X; positivity
  have h1 := young (A := X/B) (B := κ/4*B) (X := k*η) (x := ‖n 0‖) (y := ‖φ 2‖)
    (by positivity) (by positivity) (by unfold X; apply le_of_eq; field_simp)
  have h2 := young (A := X/(2*A)) (B := κ/2*A) (X := k*η) (x := ‖φ 0‖) (y := ‖n 2‖)
    (by positivity) (by positivity) (by unfold X; apply le_of_eq; field_simp; norm_num)
  have h3 := young (A := X*(64*π^4*r^2/B)) (B := κ/4*B) (X := 8*π^2*r*k*η)
    (x := ‖φ 0‖) (y := ‖φ 2‖) (by positivity) (by positivity)
      (by unfold X; apply le_of_eq; field_simp; ring)
  have hc1 : X/B ≤ firstCost c r δ η k := by
    calc
      _ = X*(1/B) := by ring
      _ ≤ X*thirdCost c r := mul_le_mul_of_nonneg_left (le_max_left _ _) hX.le
      _ = _ := by unfold X firstCost κ; ring
  have hc2 : X/(2*A)+X*(64*π^4*r^2/B) ≤ firstCost c r δ η k := by
    calc
      _ = X*(1/(2*A)+64*π^4*r^2/B) := by ring
      _ ≤ X*thirdCost c r := mul_le_mul_of_nonneg_left (le_max_right _ _) hX.le
      _ = _ := by unfold X firstCost κ; ring
  have hst : spectrum 3 0 ≤ spectrum 3 k := by unfold spectrum; simp [sq_nonneg k]
  have hlow := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (a_mono c r hst) (sq_nonneg ‖n 2‖))
      (mul_le_mul_of_nonneg_right (b_mono c H.hr hs hst) (sq_nonneg ‖φ 2‖)))
    (show 0 ≤ κ/2 by positivity)
  have he := edge_lower H.hr hη hk n φ 0
  simp only [Nat.cast_zero,zero_add] at he
  refine he.trans ?_
  refine le_trans ?_ (add_le_add le_rfl hlow)
  change _ ≤ _ + κ/2*(A*‖n 2‖^2+B*‖φ 2‖^2)
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖n 0‖),
    mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖φ 0‖)]

end Near
end Transport.Proofs
