/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ReducedCharge
public import Transport.Defs.Reduced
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


open Reduced Finset

namespace Elimination

lemma mass_nn (N : ℕ) (q : ℕ → ℂ) : 0 ≤ Reduced.mass N q :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma loss_nn (k : ℝ) (N M : ℕ) (q : ℕ → ℂ) : 0 ≤ loss k N M q :=
  sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (cp k i).le

lemma high_norm (k : ℝ) (hk : 0 < k) (hu : k ≤ 36) (q : ℕ → ℂ) :
    Reduced.mass 96 (adjoint k 96 (high 64 q)) ≤ Reduced.mass 96 (high 64 q) := by
  have hh := adjoint_bound k (k/spectrum 49 k) hk (div_pos hk (sp k 48)).le 64 96 q
    (by
      intro i hi _
      apply div_le_div_of_nonneg_left hk.le (sp k 48)
      unfold spectrum
      gcongr
      omega)
  have h₁ := (radial_data k hk hu).2.1
  rw [mass_sq,mass_sq]
  exact pow_le_pow_left₀ (Tail.length_nonneg _ _) (hh.trans
    (mul_le_of_le_one_left (Tail.length_nonneg _ _) (by linarith))) 2

lemma high_difference (c : Params) (hc : B5.At c 2) (k : ℝ) (hk : 0 < k) (hu : k ≤ 36)
    (n q : ℕ → ℂ) :
    let P := Archive.reduced.profile 1
    let u := high 64 n
    let x := high 64 q
    H k 96 x + Tail.margin P c k 64 * modeMass 80 u x ≤
      P.block c k 96 u x + radial k * Reduced.mass 96 x := by
  intro P u x
  have hd := mul_le_mul_of_nonneg_right (full_margin c hc k hk hu) (Tail.mass_pos 80 u x)
  have hm := mul_le_mul_of_nonneg_left (mass_mono (by decide : 80 ≤ 96) u x) (by norm_num : (0:ℝ) ≤ 11)
  have hr := mul_le_mul_of_nonneg_right (radial_data k hk hu).1.le (mass_nn 96 x)
  have h := high_charge k hk hu n q
  have hn := high_norm k hk hu q
  rw [H,reduced_form c hc]
  dsimp only at h
  dsimp only [u,x,P] at hd hm hr ⊢
  linarith only [hd,hm,hr,h,hn,loss_nn k 96 96 (high 64 q)]

end Elimination

end Transport.Proofs
end
