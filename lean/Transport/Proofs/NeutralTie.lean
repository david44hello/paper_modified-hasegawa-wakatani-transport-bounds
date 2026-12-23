/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralOrdering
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

def leftWave (m : ℕ) (h : ℝ) := (m:ℝ)*h
def rightWave (m : ℕ) (h : ℝ) := ((m:ℝ)+1)*h
def crossingValue (m : ℕ) (h : ℝ) := pivot (leftWave m h) (rightWave m h)

lemma left_pos (hm : 1 ≤ m) (hh : 0 < h) : 0 < leftWave m h := by
  have h0 : 0 < m := hm
  unfold leftWave
  positivity

lemma between (m : ℕ) (hh : 0 < h) : leftWave m h < rightWave m h := by
  unfold leftWave rightWave
  linarith

lemma crossing_strict (hm : 1 ≤ m) : StrictMonoOn (crossingValue m) (Ioi 0) := by
  intro a ha b _ hab
  have h1 : leftWave m a < leftWave m b := mul_lt_mul_of_pos_left hab (by exact_mod_cast
    (show 0 < m from hm))
  have h2 : rightWave m a < rightWave m b := mul_lt_mul_of_pos_left hab (by positivity)
  exact pivot_strict (left_pos hm ha) ((left_pos hm ha).trans (between m ha))
    h1.le h2.le (.inl h1)

lemma tie_criterion (hm : 1 ≤ m) (hh : 0 < h) : tie m h ↔ crossingValue m h = base^3 :=
  tone_eq (left_pos hm hh) (between m hh)

lemma straddle (hm : 1 ≤ m) (hh : 0 < h) (ht : tie m h) :
    leftWave m h < √stationary ∧ √stationary < rightWave m h := by
  have hc := (tie_criterion hm hh).mp ht
  have hx := left_pos hm hh
  have hy := between m hh
  have h0 := Real.sqrt_pos.mpr stationary_pos
  constructor
  · by_contra! hn
    have h := pivot_strict h0 h0 hn (hn.trans hy.le) (.inr (hn.trans_lt hy))
    rw [pivot_center] at h
    exact h.ne hc.symm
  · by_contra! hn
    have h := pivot_strict hx (hx.trans hy) (hy.le.trans hn) hn (.inl (hy.trans_le hn))
    rw [pivot_center] at h
    exact h.ne hc

lemma tie_exists (hm : 1 ≤ m) : ∃ h > 0, tie m h := by
  let z := √stationary
  let x := z/((m:ℝ)+1)
  let y := z/(m:ℝ)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hz : 0 < z := Real.sqrt_pos.mpr stationary_pos
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : x ≤ y := by unfold x y; gcongr; linarith
  have h1 : rightWave m x = z := mul_div_cancel₀ _ (by positivity)
  have h2 : leftWave m y = z := mul_div_cancel₀ _ hm'.ne'
  have hc : Continuous (crossingValue m) := by unfold crossingValue pivot leftWave rightWave; fun_prop
  have hL : crossingValue m x ≤ base^3 := by
    have hlt := (between m hx).trans_eq h1
    unfold crossingValue
    rw [h1,← pivot_center]
    exact (pivot_strict (left_pos hm hx) hz hlt.le le_rfl (.inl hlt)).le
  have hR : base^3 ≤ crossingValue m y := by
    have hlt := h2.symm.trans_lt (between m hy)
    unfold crossingValue
    rw [h2,← pivot_center]
    exact (pivot_strict hz hz le_rfl hlt.le (.inr hlt)).le
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hxy hc.continuousOn
    (show base^3 ∈ Icc _ _ from ⟨hL,hR⟩)
  exact ⟨t,hx.trans_le ht.1,(tie_criterion hm (hx.trans_le ht.1)).mpr he⟩

end Stability
end Transport.Proofs
