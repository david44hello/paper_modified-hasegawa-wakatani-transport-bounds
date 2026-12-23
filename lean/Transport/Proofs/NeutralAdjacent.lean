/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralTie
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

def best (m : ℕ) (h : ℝ) := min (tone (leftWave m h)) (tone (rightWave m h))

def Bracket (m : ℕ) (h : ℝ) : Prop :=
  leftWave m h < √stationary ∧ √stationary < rightWave m h

lemma spacing (hL : c.Ly = 2*π/h) (hh : 0 < h) (m : ℕ) : wave c m = leftWave m h := by
  rw [wave,hL,leftWave]
  field_simp

lemma spacing_next (hL : c.Ly = 2*π/h) (hh : 0 < h) (m : ℕ) :
    wave c (m+1) = rightWave m h := by
  rw [spacing hL hh,leftWave,rightWave]
  push_cast
  rfl

lemma compare_neighbors (hm : 1 ≤ m) (hh : 0 < h) (hb : Bracket m h)
    {l : ℕ} (hl : 1 ≤ l) :
    best m h ≤ tone (leftWave l h) ∧
    (best m h = tone (leftWave l h) → l = m ∨ l = m+1) := by
  have hz := Real.sqrt_pos.mpr stationary_pos
  have hx := left_pos hm hh
  have hy := hx.trans (between m hh)
  rcases (show l < m ∨ l=m ∨ l=m+1 ∨ m+1 < l by omega) with hlt|heq|hnext|h'
  · have ht : leftWave l h < leftWave m h := mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hh
    have hp := pivot_strict (left_pos hl hh) hx (ht.trans hb.1).le hb.1.le (.inr hb.1)
    have hr := (tone_gt (left_pos hl hh) ht).mpr (hp.trans_eq pivot_center)
    have he : best m h < tone (leftWave l h) := lt_of_le_of_lt (min_le_left _ _) hr
    exact ⟨he.le,fun h' => (he.ne h').elim⟩
  · subst l
    exact ⟨min_le_left _ _,fun _ => .inl rfl⟩
  · subst l
    rw [show leftWave (m+1) h = rightWave m h by simp [leftWave,rightWave]]
    exact ⟨min_le_right _ _,fun _ => .inr rfl⟩
  · have ht : rightWave m h < leftWave l h :=
      mul_lt_mul_of_pos_right (by exact_mod_cast h') hh
    have hp := pivot_strict hz hz hb.2.le (hb.2.trans ht).le (.inl hb.2)
    have hr := (tone_lt hy ht).mpr (pivot_center.symm.trans_lt hp)
    have he : best m h < tone (leftWave l h) := lt_of_le_of_lt (min_le_right _ _) hr
    exact ⟨he.le,fun h' => (he.ne h').elim⟩

lemma lead_strict (hk : 0 < k) (hs : 0 < s) (hle : s < t) : lead s k < lead t k := by
  have ht := hs.trans hle
  unfold lead
  gcongr

lemma bracket_minimum (hm : 1 ≤ m) (hh : 0 < h) (hb : Bracket m h) (hL : c.Ly = 2*π/h) :
    threshold c lead = best m h := by
  apply le_antisymm
  · have hl := threshold_upper (lead_nonneg c) le_rfl hm
    have hr := threshold_upper (lead_nonneg c) le_rfl (by omega : 1 ≤ m+1)
    rw [spacing hL hh m] at hl
    rw [spacing_next hL hh m] at hr
    exact le_min hl hr
  · refine threshold_lower fun j l hj hl => ?_
    rw [spacing hL hh l]
    refine (compare_neighbors hm hh hb hl).1.trans ?_
    unfold tone lead
    have h0 := left_pos hl hh
    have h1 := Near.spectral_pos le_rfl (leftWave l h)
    have h2 := Near.spectral_pos hj (leftWave l h)
    have h3 := radial_compare hj (leftWave l h)
    gcongr

lemma bracket_indices (hm : 1 ≤ m) (hh : 0 < h) (hb : Bracket m h) (hL : c.Ly = 2*π/h)
    {j l : ℕ} (hv : Minimum c lead j l) : j=1 ∧ (l=m ∨ l=m+1) := by
  obtain ⟨hj,hl,he⟩ := hv
  rw [bracket_minimum hm hh hb hL,spacing hL hh l] at he
  have hn := compare_neighbors hm hh hb hl
  rcases hj.eq_or_lt with hj|hj
  · subst j
    exact ⟨rfl,hn.2 he.symm⟩
  have ht := lead_strict (left_pos hl hh) (Near.spectral_pos le_rfl _) (radial_strict hj (leftWave l h))
  exact ((hn.1.trans_lt ht).ne he.symm).elim

end Stability
end Transport.Proofs
