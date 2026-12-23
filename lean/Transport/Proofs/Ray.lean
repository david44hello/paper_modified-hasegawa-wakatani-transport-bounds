/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Dissipation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real Set
namespace Transport.Proofs

/-- On the integer lattice the first two poloidal modes are isolated.
For all remaining modes shift the squared frequency by nine. -/
private lemma lattice_gap (m : ℕ) (hm : 1 ≤ m) :
    let t := (m:ℝ)^2
    let s := 197/20 + t
    1025 * t ≤ 28/169 * s * (13+6*s) * (1+s+s^2/50) := by
  rcases m with _ | _ | _ | m
  · exact False.elim (by cases hm)
  · norm_num
  · norm_num
  dsimp only
  have hm' : 3 ≤ ((m+1+1+1 : ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have ht : 9 ≤ ((m+1+1+1 : ℕ):ℝ)^2 := by nlinarith
  let u := ((m+1+1+1 : ℕ):ℝ)^2 - 9
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have eq : ((m+1+1+1 : ℕ):ℝ)^2 = 9+u := by unfold u; ring
  rw [eq, ← sub_nonneg]
  ring_nf
  positivity

private lemma det_gap (ν α k s : ℝ) (hν : 0 < ν) (hα : 0 < α) (hR : α ≤ 50*ν)
    (hs : 197/20+k^2 ≤ s)
    (hgap : let a := 197/20+k^2
            1025*k^2 ≤ 28/169 * a * (13+6*a) * (1+a+a^2/50)) :
    k^2 / 4 * (1025*(α*ν)) ≤ dissDet ν α (6/13) s := by
  let a := 197/20+k^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hs' := ha.trans hs
  have hlast : α*(1+a+a^2/50) ≤ ν*s^2+α*(1+s) := by
    calc
      _ = α/50*a^2+α*(1+a) := by ring
      _ ≤ _ := by gcongr; linarith
  rw [determinant_factor]
  calc
    _ = ν/4*α*(1025*k^2) := by ring
    _ ≤ ν/4*α*(28/169*a*(13+6*a)*(1+a+a^2/50)) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = (1-6/13)*ν*a*(1+6/13*a)*(α*(1+a+a^2/50)) := by ring
    _ ≤ _ := by gcongr

theorem threshold_ray (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 2*π) (hR : c.R ≤ 50) :
    32*√(c.α*c.D) < threshold c (modeNL c (6/13)) := by
  have hd := c.diff_pos
  have hr : c.α ≤ 50*c.D := by
    rw [Params.R, he, div_le_iff₀ hd] at hR
    exact hR
  have hπ : 197/20 ≤ π^2 := by nlinarith [Real.pi_gt_d4]
  have ht : 32*√(c.α*c.D) < √(1025*(c.α*c.D)) := by
    apply (Real.lt_sqrt (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [mul_pos ha hd]
  refine ht.trans_le (le_ciInf fun j => le_ciInf fun m => ?_)
  have hw : wave c (m+1) = ((m+1 : ℕ):ℝ) := by
    rw [wave, hL]
    field_simp
  rw [hw]
  let k : ℝ := ↑(m+1)
  let s := spectrum (j+1) k
  have hk : 0 < k := by unfold k; positivity
  have hs : 0 < s := by unfold s spectrum; positivity
  have hs' : 197/20+k^2 ≤ s := by
    unfold s spectrum
    apply add_le_add_left
    exact hπ.trans (pow_le_pow_left₀ Real.pi_pos.le
      (le_mul_of_one_le_left Real.pi_pos.le (show (1:ℝ) ≤ ↑(j+1) by simp)) 2)
  have hh := det_gap c.D c.α k s hd ha hr hs' (lattice_gap (m+1) (by simp))
  rw [determinant_threshold c he ha _ _ k (by constructor <;> norm_num) hs hk] at hh
  apply Real.sqrt_le_iff.mpr
  exact ⟨by unfold modeNL; positivity, le_of_mul_le_mul_left hh (by positivity)⟩

end Transport.Proofs
