/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralShape
public import Transport.Proofs.NeutralSmall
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

def target := π^2+4
def preferred := matching target

lemma target_pos : 0 < target := by unfold target; positivity
lemma preferred_in : preferred ∈ Ioo (0:ℝ) 1 :=
  matching_range (by unfold target; linarith [sq_nonneg π])

lemma preferred_bracket : preferred ∈ Icc (463/1000:ℝ) (465/1000) := by
  have h := target_pos
  unfold preferred matching
  rw [mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  unfold target
  constructor <;> nlinarith [pi_gt_d4,pi_lt_d4,pi_pos]

lemma target_value : lead target 2 < √850 := by
  have hs := target_pos
  have hu : 1+target ≤ 15 := by unfold target; nlinarith [pi_lt_d4,pi_pos]
  apply (Real.lt_sqrt (lead_pos hs (by norm_num)).le).mpr
  rw [lead,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) hu 3]

def minorant (s : ℝ) := (1+s)*(4*(1-465/1000)*s*(1+463/1000*s))

lemma minorant_mono (hs : 0 < s) (hst : s ≤ t) : minorant s ≤ minorant t := by
  have ht := hs.trans_le hst
  unfold minorant
  gcongr

lemma minorant_bound (hs : 0 < s) :
    minorant s ≤ (1+s)*(4*(1-preferred)*s*(1+preferred*s)) := by
  obtain ⟨ha,hb⟩ := preferred_bracket
  have h1 := sub_pos.mpr preferred_in.2
  unfold minorant
  gcongr

lemma minorant_high (m : ℕ) (hm : 3 ≤ m) :
    850*(m:ℝ)^2 ≤ minorant (493/50+(m:ℝ)^2) := by
  have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  let t := (m:ℝ)^2-9
  have ht : 0 ≤ t := by unfold t; nlinarith
  rw [show (m:ℝ)^2 = 9+t by unfold t; ring,← sub_nonneg,minorant]
  ring_nf
  positivity

lemma minorant_discrete (hj : 1 ≤ j) (hm : 1 ≤ m) (hn : j ≠ 1 ∨ m ≠ 2) :
    850*(m:ℝ)^2 ≤ minorant (spectrum j m) := by
  have hπ : 493/50 ≤ π^2 := by nlinarith [pi_gt_d4]
  have hu : 493/50+(m:ℝ)^2 ≤ spectrum j m := by
    refine le_trans ?_ (radial_compare hj (m:ℝ))
    simpa only [spectrum,Nat.cast_one,one_mul] using add_le_add_left hπ ((m:ℝ)^2)
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h|h|h
  · subst m
    exact le_trans (by norm_num [minorant]) (minorant_mono (by positivity) hu)
  · subst m
    have h2 : spectrum 2 2 ≤ spectrum j (↑(2:ℕ)) := by
      have : (2:ℕ) ≤ j := by omega
      simp only [spectrum,Nat.cast_ofNat]
      gcongr
      exact_mod_cast this
    have h3 : 40 ≤ spectrum 2 2 := by
      simp only [spectrum,Nat.cast_ofNat]
      linarith only [hπ]
    exact le_trans (by norm_num [minorant]) (minorant_mono (by norm_num) (h3.trans h2))
  · exact (minorant_high m h).trans (minorant_mono (by positivity) hu)

lemma away (hL : c.Ly = 2*π) (hj : 1 ≤ j) (hm : 1 ≤ m) (hn : j ≠ 1 ∨ m ≠ 2) :
    √850 ≤ coupled preferred (spectrum j (wave c m)) (wave c m) := by
  have hv := coupled_nonneg c preferred j m hj hm
  apply Real.sqrt_le_iff.mpr
  refine ⟨hv,?_⟩
  have hs := Near.spectral_pos hj (m:ℝ)
  have hk : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  rw [lattice_integer hL,coupled_factor (Ioo_subset_Icc_self preferred_in) hs,
    le_div_iff₀ (sq_pos_of_pos hk)]
  exact (minorant_discrete hj hm hn).trans (minorant_bound hs)

end Stability
end Transport.Proofs
