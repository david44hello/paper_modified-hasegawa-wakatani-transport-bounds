/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralSmallLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Proofs
namespace Stability
open Neutral

variable {c : Params} {r s t k R h : ℝ} {j m : ℕ}

lemma scalar_constants :
    2 < crossing ∧ crossing < 2*scalarRatio ∧ crossing < 4 ∧
    scalarLimit ∈ Ioo (0:ℝ) 1 := by
  have hl : 986/100 < π^2 := by nlinarith [pi_gt_d4]
  have hu : π^2 < 988/100 := by nlinarith [pi_lt_d4,pi_pos]
  have hh : scalarRatio ∈ Ioo (206/100:ℝ) (210/100) := by
    have h1 : 1273/1000 ≤ (π^2+4)/(π^2+1) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hu])
    have h2 : (π^2+4)/(π^2+1) ≤ 1277/1000 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hl])
    exact ⟨lt_of_lt_of_le (by norm_num : (206:ℝ)/100 < (1273/1000)^3)
      (pow_le_pow_left₀ (by norm_num) h1 _),
      lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h2 _)
        (by norm_num : ((1277:ℝ)/1000)^3 < 210/100)⟩
  have hx : 2 < crossing := by unfold crossing; linarith [hh.2]
  have hy : crossing < 2*scalarRatio := by unfold crossing; linarith [hh.1]
  have hz : crossing < 4 := by unfold crossing; linarith [hh.1]
  have hp : 0 < 4*crossing-crossing^2 := by nlinarith
  refine ⟨hx,hy,hz,div_pos (Real.sqrt_pos.mpr hp) (by norm_num),?_⟩
  rw [scalarLimit,div_lt_one (by norm_num : (0:ℝ) < 2)]
  exact (Real.sqrt_lt hp.le (by norm_num)).mpr (by nlinarith)

lemma two_parabolas {g B S : ℝ} (hS : 0 < S)
    (h1 : g^2+B^2 ≤ 4*B*S) (h2 : 4*g^2+B^2 ≤ 4*B*(scalarRatio*S)) :
    g ≤ scalarLimit*(2*S) := by
  obtain ⟨hx,hy,hz,hx'⟩ := scalar_constants
  have hpos : 0 < 4*crossing-crossing^2 := by nlinarith
  have he : 4*scalarRatio = 16-3*crossing := by unfold crossing; ring
  apply le_of_sq_le_sq _ (mul_nonneg hx'.1.le (by positivity))
  rw [mul_pow,scalarLimit,div_pow,Real.sq_sqrt hpos.le]
  rcases le_total (crossing*S) B with h|h
  · have hb : 0 ≤ (B-crossing*S)*(B+crossing*S-4*S) :=
      mul_nonneg (sub_nonneg.mpr h) (by nlinarith)
    linarith only [h1,hb]
  · have hb : 0 ≤ (crossing*S-B)*(4*scalarRatio*S-crossing*S-B) :=
      mul_nonneg (sub_nonneg.mpr h) (by nlinarith)
    linarith only [hb,h2,congrArg (fun w => w*crossing*S^2) he]

lemma small_constraint (he : c.μ = c.D) (ha : 0 < c.α) {ε : ℝ} (hε : 0 < ε)
    (hs : smallTest c ε) (hL : c.Ly = 2*π) (hm : 1 ≤ m) :
    let s := π^2+(m:ℝ)^2
    let B := c.R^2/ε
    (c.α/c.D^2*c.G)^2*(m:ℝ)^2 + B^2 ≤ 4*B*(s^3*(1+c.R)^2) := by
  let s := π^2+(m:ℝ)^2
  let B := c.R^2/ε
  have hD := c.diff_pos
  have hr : 0 < c.R := div_pos ha c.visc_pos
  have hB : 0 < B := by unfold B; positivity
  have h := hs 1 m le_rfl hm
  rw [lattice_integer hL,he,show spectrum 1 (m:ℝ) = s by simp [s,spectrum]] at h
  have h1 : (c.α/c.D^2*c.G)^2*(m:ℝ)^2 + B^2*(1+ε)^2 ≤ 4*B*((s+c.R)*(s^2+c.R)) := by
    unfold B Params.R
    rw [he]
    field_simp
    linarith only [h]
  have h2 : 1 ≤ s := by unfold s; nlinarith [pi_gt_three,sq_nonneg (m:ℝ)]
  have h3 : s+c.R ≤ s*(1+c.R) := by nlinarith
  have h4 : s^2+c.R ≤ s^2*(1+c.R) := by
    nlinarith [le_mul_of_one_le_left hr.le (one_le_pow₀ h2 (n := 2))]
  refine le_trans (add_le_add le_rfl (le_mul_of_one_le_right (sq_nonneg B)
    (one_le_pow₀ (le_add_of_nonneg_right hε.le)))) (h1.trans ?_)
  have hy : 0 < s := zero_lt_one.trans_le h2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul h3 h4 (by positivity) (by positivity)).trans_eq (by ring)

end Stability
end Transport.Proofs
