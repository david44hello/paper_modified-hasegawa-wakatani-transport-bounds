/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailStrict
public import Transport.Proofs.MatrixB5
public import Transport.Proofs.CheckedB5
public import Transport.Proofs.FixtureData
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


open Finset

namespace RationalTest

lemma strict_safe (f : Fixture) (c : Params) (hc : f.At c f.G) (hf : (f.profile 1).Valid)
    (k J d L : ℕ) (m : ℚ) (hk : 1 ≤ k) (hb : (f.profile 1).Band d)
    (h : passes f k J d L m = true) (hmpos : 0 < m)
    (n q : ℕ → ℂ) (hz : ∃ i < J, n i ≠ 0 ∨ q i ≠ 0)
    (hmatrix : (∃ i < L, n i ≠ 0 ∨ q i ≠ 0) →
      0 < (f.profile 1).augmented c k L d m n q) :
    0 < (f.profile 1).augmented c k J d (Tail.margin (f.profile 1) c k J) n q := by
  simp only [passes,decide_eq_true_eq] at h
  obtain ⟨hl,hD,hE,_,hme,hh⟩ := h
  obtain ⟨_,hd⟩ := reserve_safe f c hc hf k J hD
  obtain ⟨hs,he⟩ := reserve_safe f c hc hf k L hE
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd' : 0 < (reserve f k J:ℝ) := Rat.cast_pos.mpr hD
  have hm' : 0 < (m:ℝ) := Rat.cast_pos.mpr hmpos
  have hme' : 0 ≤ (reserve f k L:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast hme)
  have hh' : (charge f (ratio k (J-d)):ℝ)^2 ≤
      ((reserve f k L:ℝ)-m)*(reserve f k J:ℝ) := by exact_mod_cast hh
  rw [charge_real] at hh'
  have hh₁ := charge_mono _ hf (by unfold Tail.ratio spectrum; positivity) (ratio_le k (J-d))
  have hh₂ := mul_le_mul (sub_le_sub he (le_refl (m:ℝ))) hd hd'.le
    (hme'.trans (sub_le_sub he (le_refl (m:ℝ))))
  exact Tail.strict_reduce _ c hf k hk' J d L hb hl hs m hm' (hd'.trans_le hd)
    (hh₁.trans (hh'.trans hh₂)) n q hz hmatrix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma reserves :
    (List.range' 1 36).all (fun k => decide (0 < planB5.floor k)) = true := by
  decide +kernel

lemma strict_B5 (c : Params) (hc : B5.At c B5.G) (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 36)
    (n q : ℕ → ℂ) (hz : ∃ i < 64, n i ≠ 0 ∨ q i ≠ 0) :
    0 < (B5.profile 1).augmented c k 64 16 (Tail.margin (B5.profile 1) c k 64) n q := by
  have hu' : k ≤ 64 := by omega
  have ha := Plan.checked_mode checkedB5 k hk hu'
  have hm : 0 < planB5.floor k := of_decide_eq_true
    (List.all_eq_true.mp reserves k (List.mem_range'.mpr ⟨k-1,by omega,by omega⟩))
  have hb : (B5.profile 1).Band 16 := by
    norm_num [B5,Profile.Band,Fixture.profile,scaleHarmonics]
  have he : Parity.evenHarmonics (B5.profile 1) := by
    norm_num [B5,Parity.evenHarmonics,Fixture.profile,scaleHarmonics]
  refine strict_safe B5 c hc (fixture_valid B5 (by simp) 1).1 k 64 16 (planB5.cut k)
    (planB5.floor k) hk hb (Bool.and_eq_true_iff.mp ha).1 hm n q hz ?_
  exact Grid.strict_cut planB5 c hc hb he (by decide) k hu' Grid.readyB5
    (Grid.successB5 k hk hu') ha n q

end RationalTest

end Transport.Proofs
end
