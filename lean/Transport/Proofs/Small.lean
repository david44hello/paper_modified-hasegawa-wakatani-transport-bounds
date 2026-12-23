/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Modes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Max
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

private lemma wave_data (c : Params) (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    4 ≤ spectrum j (wave c m) ∧ (wave c m)^2 ≤ spectrum j (wave c m) ∧
    (j:ℝ) ≤ spectrum j (wave c m) ∧
    (m:ℝ) ≤ spectrum j (wave c m)*c.Ly/(2*π) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 2 ≤ (j:ℝ)*π := by
    exact (show 2 ≤ π by linarith [Real.pi_gt_three]).trans
      (le_mul_of_one_le_left Real.pi_pos.le hj')
  have hL := c.period_pos
  have hw : 0 < wave c m := by unfold wave; positivity
  have hkj : (j:ℝ) ≤ (j:ℝ)*π :=
    le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
  have hkw : wave c m ≤ spectrum j (wave c m) := by
    unfold spectrum
    nlinarith [sq_nonneg (wave c m - 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spectrum; nlinarith [sq_nonneg (wave c m)]
  · unfold spectrum; exact le_add_of_nonneg_left (sq_nonneg _)
  · unfold spectrum; nlinarith [sq_nonneg (wave c m)]
  · rw [le_div_iff₀ (by positivity), mul_comm (m:ℝ)]
    exact (div_le_iff₀ hL).mp hkw

private def numerator (c : Params) (ε k : ℝ) :=
  ε^2*c.G^2*k^2 + c.α^2*(1+ε)^2

private def denominator (c : Params) (ε s : ℝ) :=
  4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α)

private lemma lower (c : Params) {ε s : ℝ} (he : 0 < ε) (hs : 0 < s) :
    4*ε*c.D*c.μ*s^3 ≤ denominator c ε s := by
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have hα := c.coupling_nonneg
  calc
    _ = 4*ε*(c.D*s)*(c.μ*s^2) := by ring
    _ ≤ _ := by unfold denominator; gcongr <;> linarith

private lemma denom_pos (c : Params) {ε s : ℝ} (he : 0 < ε) (hs : 0 < s) :
    0 < denominator c ε s := by
  have hD := c.diff_pos
  have hμ := c.visc_pos
  exact lt_of_lt_of_le (by positivity) (lower c he hs)

theorem small_explicit (c : Params) (ha : 0 < c.α) (ha' : c.α ≤ √(c.D*c.μ))
    (hG : c.G ≤ c.D*c.μ/c.α) : smallTest c (c.α^2/(c.D*c.μ)) := by
  let ε := c.α^2/(c.D*c.μ)
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have hG' := c.drop_pos
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := (div_le_one (by positivity)).mpr ((Real.le_sqrt ha.le (by positivity)).mp ha')
  have hprod : ε*c.G ≤ c.α := by
    calc
      _ ≤ ε*(c.D*c.μ/c.α) := mul_le_mul_of_nonneg_left hG he.le
      _ = c.α := by unfold ε; field_simp
  intro j m hj hm
  obtain ⟨hs,hk,-,-⟩ := wave_data c j m hj hm
  let s := spectrum j (wave c m)
  have hs' : 0 < s := by unfold s; linarith
  change ε^2*c.G^2*(wave c m)^2+c.α^2*(1+ε)^2 < denominator c ε s
  calc
    _ = (ε*c.G)^2*(wave c m)^2 + c.α^2*(1+ε)^2 := by ring
    _ ≤ c.α^2*s + c.α^2*(1+1)^2 := by gcongr
    _ = c.α^2*(s+4) := by ring
    _ < c.α^2*(4*s^3) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      have hs4 : 4 ≤ s := hs
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs4)]
    _ = 4*ε*c.D*c.μ*s^3 := by unfold ε; field_simp
    _ ≤ _ := lower c he hs'

private def cutoff (c : Params) (ε : ℝ) :=
  (ε^2*c.G^2 + c.α^2*(1+ε)^2)/(2*ε*c.D*c.μ)

private lemma tail (c : Params) {ε s k : ℝ} (he : 0 < ε)
    (hs : 4 ≤ s) (hk : k^2 ≤ s) (ht : cutoff c ε ≤ s) :
    numerator c ε k / denominator c ε s ≤ 1/2 := by
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have hs' : 0 < s := by linarith
  rw [cutoff, div_le_iff₀ (by positivity)] at ht
  rw [div_le_iff₀ (denom_pos c he hs')]
  calc
    _ ≤ (ε^2*c.G^2 + c.α^2*(1+ε)^2)*s := by
      rw [numerator, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hk (by positivity))
        (le_mul_of_one_le_right (by positivity) (by linarith))
    _ ≤ s*(2*ε*c.D*c.μ)*s := mul_le_mul_of_nonneg_right ht hs'.le
    _ = 2*ε*c.D*c.μ*s^2 := by ring
    _ ≤ 2*ε*c.D*c.μ*s^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ (3:ℕ))) (by positivity)
    _ = 1/2*(4*ε*c.D*c.μ*s^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower c he hs') (by norm_num)

/-- The only modes outside the half-margin tail lie in a finite rectangle. -/
theorem small_margin (c : Params) (ε : ℝ) (hε : 0 < ε) (h : smallTest c ε) :
    ∃ ρ ∈ Ico (0:ℝ) 1, allModes c (fun s k =>
      ε^2*c.G^2*k^2 + c.α^2*(1+ε)^2 ≤ ρ^2*(4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α))) := by
  let B := cutoff c ε
  let row := Finset.Icc 1 (⌊B⌋₊+1)
  let col := Finset.Icc 1 (⌊B*c.Ly/(2*π)⌋₊+1)
  let grid := row ×ˢ col
  let f (q : ℕ × ℕ) := numerator c ε (wave c q.2) /
    denominator c ε (spectrum q.1 (wave c q.2))
  have hgrid : grid.Nonempty := ⟨(1,1), by simp [grid, row, col]⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image grid f hgrid
  obtain ⟨hj,hm⟩ := Finset.mem_product.mp hq
  have hj' := (Finset.mem_Icc.mp hj).1
  have hm' := (Finset.mem_Icc.mp hm).1
  have hpos := (wave_data c q.1 q.2 hj' hm').1
  have hf : f q < 1 := (div_lt_one (denom_pos c hε
    (show 0 < spectrum q.1 (wave c q.2) by linarith))).mpr (h _ _ hj' hm')
  let M := max (1/2:ℝ) (f q)
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM' : M < 1 := max_lt (by norm_num) hf
  refine ⟨√M, ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · exact (Real.sqrt_lt (by positivity) (by norm_num)).mpr (by simpa using hM')
  intro j m hjm hmm
  obtain ⟨hs,hk,hjB,hmB⟩ := wave_data c j m hjm hmm
  let s := spectrum j (wave c m)
  have hs' : 0 < s := by unfold s; linarith
  rw [Real.sq_sqrt hM]
  change numerator c ε (wave c m) ≤ M * denominator c ε s
  apply (div_le_iff₀ (denom_pos c hε hs')).mp
  rcases le_total B s with htail | hbox
  · exact (tail c hε hs hk htail).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply hmax (j,m)
    have hL := c.period_pos
    have hmc : (m:ℝ) ≤ B*c.Ly/(2*π) :=
      hmB.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbox hL.le)
        (by positivity))
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hjm, Nat.le_succ_of_le (Nat.le_floor (hjB.trans hbox))⟩,
       Finset.mem_Icc.mpr ⟨hmm, Nat.le_succ_of_le (Nat.le_floor hmc)⟩⟩

end Transport.Proofs
