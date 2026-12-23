/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrictReserve
public import Transport.Proofs.StrictB5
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

lemma high_eq {J : ℕ} {x : ℕ → ℂ} (h : ∀ i < J, x i = 0) : high J x = x := by
  funext i
  by_cases hi : i < J
  · simp [high,hi,h i hi]
  · exact ite_eq_right hi

lemma margin_positive {P : Profile} {c : Params} {k : ℝ} {J : ℕ}
    (h : Tail.passes P c k J) : 0 < Tail.margin P c k J :=
  div_pos (sub_pos.mpr h.2.2) (add_pos h.1 h.2.1)

theorem strict_plan (p : Plan) (c : Params) (hc : p.f.At c p.f.G)
    (hv : (p.f.profile 1).Valid) (hb : (p.f.profile 1).Band p.d)
    (he : Parity.evenHarmonics (p.f.profile 1)) (hd : p.d % 2 = 0)
    (ht : p.Checked) (hr : Grid.Ready p.f) (hw : Grid.Success p) (hx : Extra p)
    (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 64)
    (n q : ℕ → ℂ) (hz : ∃ i < p.J+p.d, n i ≠ 0 ∨ q i ≠ 0) :
    0 < (p.f.profile 1).augmented c k p.J p.d (Tail.margin (p.f.profile 1) c k p.J) n q := by
  have ha := Plan.checked_mode ht k hk hu
  have h := extra_at hx k hk hu
  by_cases low : ∃ i < p.J, n i ≠ 0 ∨ q i ≠ 0
  · unfold extraAt at h
    split at h
    · exact strict_safe p.f c hc hv k p.J p.d 0 _ hk hb h
        (by norm_num [scale]) n q low (by simp)
    · exact strict_safe p.f c hc hv k p.J p.d (p.cut k) (p.floor k) hk hb
        (Bool.and_eq_true_iff.mp ha).1 (of_decide_eq_true h) n q low
        (Grid.strict_cut p c hc hb he hd k hu hr (hw k hk hu) ha n q)
  · push Not at low
    have hn : high p.J n = n := high_eq fun i hi => (low i hi).1
    have hq : high p.J q = q := high_eq fun i hi => (low i hi).2
    have hp := (Bool.and_eq_true_iff.mp ha).1
    simp only [passes,decide_eq_true_eq] at hp
    have hm := (reserve_safe p.f c hc hv k p.J hp.2.1).1
    rw [Profile.augmented,hn,hq,sub_self,zero_add]
    exact mul_pos (margin_positive hm) (Tail.nonzero_mass _ _ _ hz)

end RationalTest

end Transport.Proofs
end
