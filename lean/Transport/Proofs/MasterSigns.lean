/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterCutoff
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
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Master
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

lemma action_conj (a : Harmonics) (N : ℕ) (v : ℕ → ℂ) (i : ℕ) :
    cosAction a N (fun j => conj (v j)) i = conj (cosAction a N v i) := by
  simp [cosAction]

lemma pair_conj (v w : ℂ) : realPair (conj v) (conj w) = realPair v w := by
  simp [realPair]

lemma block_conj (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    P.block c (-k) N (fun i => conj (n i)) (fun i => conj (q i)) =
      P.block c k N n q := by
  unfold Profile.block
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [show spectrum (i+1) (-k) = spectrum (i+1) k by simp [spectrum]]
  let z := n i + q i
  let s := spectrum (i+1) k
  let φ := -z / (s:ℂ)
  have hz : conj (n i) + conj (q i) = conj z := by simp [z]
  have hφ : -conj z / (s:ℂ) = conj φ := by simp [φ]
  have hc (a : ℝ) (x : ℂ) : (a:ℂ)*conj x = conj ((a:ℂ)*x) := by simp
  have hv : -Complex.I * ((↑(-k):ℂ)) * conj φ =
      conj (-Complex.I * (k:ℂ) * φ) := by simp
  rw [hz,hφ,hv]
  simp only [action_conj,hc,← map_sub,← map_add,Complex.norm_conj,pair_conj]
  rfl

theorem signed_block (hp : P.BlocksPositive c) (hm : m ≠ 0) (N : ℕ) (n q : ℕ → ℂ) :
    0 ≤ P.block c (signedWave c m) N n q := by
  have h := hp m.natAbs (by omega)
  rw [← Channel.lattice] at h
  rcases le_total 0 (signedWave c m) with hpos | hneg
  · rw [abs_of_nonneg hpos] at h
    exact h N n q
  rw [abs_of_nonpos hneg] at h
  rw [← block_conj]
  exact h N _ _

end Transport.Proofs.Master
