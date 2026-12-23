/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModeParseval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport.Proofs.Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

theorem wall_base (h0 : WallZero f) (ht : 0 ≤ t) : baseZero f t := h0 t ht 0 (by simp)

theorem wall_sub (hf : WallZero f) (hg : WallZero g) : WallZero (f-g) := by
  intro t ht x hx y
  simp [hf t ht x hx y,hg t ht x hx y]

def loss (c : Params) (f : Field) (t : ℝ) (p : Index) :=
  if p.1 = 0 then 0 else eigen c p * ‖mode c f t p‖^2

theorem mode_gradient (hf : smooth f) (h0 : WallZero f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    ∃ B ≤ gradSq c f t, HasSum (loss c f t) B := by
  have hg : HasSum (gradient c f t) (gradSq c f t) :=
    (moments_exact hf.dx c ht).add (moments_exact hf.dy c ht)
  have hnn : 0 ≤ loss c f t := by
    intro p
    simp only [loss,Pi.zero_apply,eigen,spectrum]
    split <;> positivity
  let S (m : ℤ) := ∑' i, loss c f t (m,i)
  have hb (m : ℤ) : Summable (fun i => loss c f t (m,i)) ∧ S m ≤ gradient c f t m := by
    by_cases hm : m = 0
    · subst m
      simp [loss,S,gradient_nonneg]
    · have hs : HasSum (fun i => loss c f t (m,i))
          (gradient c f t m - ‖reflectCoef 1 (yCoef c (dx f) t m) 0‖^2) := by
        simpa only [loss,hm,↓reduceIte,eigen,mode] using gradient_sine hf h0 pf ht hm
      exact ⟨hs.summable, hs.tsum_eq.le.trans (sub_le_self _ (sq_nonneg _))⟩
  have hle (m : ℤ) := (hb m).2
  have hs : Summable S := Summable.of_nonneg_of_le
    (fun m => tsum_nonneg fun i => hnn (m,i)) hle hg.summable
  have hsum : Summable (loss c f t) :=
    (summable_prod_of_nonneg hnn).mpr ⟨fun m => (hb m).1,hs⟩
  refine ⟨_,?_,hsum.hasSum⟩
  rw [hsum.tsum_prod,← hg.tsum_eq]
  exact hs.tsum_le_tsum hle hg.summable

theorem mode_sub (hf : smooth f) (hg : smooth g) (hf0 : WallZero f) (hg0 : WallZero g)
    (c : Params) (ht : 0 ≤ t) (p : Index) :
    mode c (f-g) t p = mode c f t p - mode c g t p := by
  rw [mode_linear (h := f-g) hf hg (wall_base hf0 ht) (wall_base hg0 ht) ht c (-1)
    (fun _ _ _ => by simp [sub_eq_add_neg]) p]
  simp [sub_eq_add_neg]

lemma eigen_pos (c : Params) (p : Index) : 0 < eigen c p := by
  unfold eigen spectrum; positivity

lemma lattice (c : Params) (m : ℤ) : |signedWave c m| = wave c m.natAbs := by
  unfold signedWave wave
  rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2*π by positivity),abs_of_pos c.period_pos]
  simp

end Transport.Proofs.Channel
