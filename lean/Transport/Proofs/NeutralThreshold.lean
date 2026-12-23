/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralLattice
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

lemma linear_positive (ha : 0 < c.α) : 0 < linear c := by
  obtain ⟨m,_,hm,h⟩ := linear_minimum ha
  exact (linear_pos ha (Near.spectral_pos le_rfl _) (Near.wave_pos c hm)).trans_eq h

end Stability
open Stability

theorem linear_threshold (c : Params) (he : c.μ = c.D) (ha : 0 < c.α) :
    0 < Neutral.linear c ∧ (∃ m, Neutral.Minimum c (modeLinear c) 1 m) ∧
    (c.G = Neutral.linear c → ∃ m : ℕ, 1 ≤ m ∧ ∃ ω : ℝ,
      Neutral.Eigen c (spectrum 1 (wave c m)) (wave c m) (Complex.I*(ω:ℂ))) ∧
    ((∃ j m : ℕ, 1 ≤ j ∧ 1 ≤ m ∧ ∃ z : ℂ,
      Neutral.Eigen c (spectrum j (wave c m)) (wave c m) z ∧ 0 < z.re) ↔
      Neutral.linear c < c.G) := by
  obtain ⟨m,h⟩ := linear_minimum ha
  have hs := Near.spectral_pos le_rfl (wave c m)
  have hk := Near.wave_pos c h.2.1
  refine ⟨linear_positive ha,⟨m,h⟩,?_,?_⟩
  · intro hG
    exact ⟨m,h.2.1,_,((linear_neutral c he ha _ _ hs hk).1 _).mpr
      ⟨hG.trans h.2.2.symm,rfl⟩⟩
  · constructor
    · rintro ⟨j,l,hj,hl,z,hz,hx⟩
      have hu := (unstable_above he ha (Near.spectral_pos hj _) (Near.wave_pos c hl)).mp
        ⟨z,hz,hx⟩
      exact (threshold_upper (linear_nonneg ha) hj hl).trans_lt hu
    · intro hG
      exact ⟨1,m,le_rfl,h.2.1,(unstable_above he ha hs hk).mpr (h.2.2.trans_lt hG)⟩

end Transport.Proofs
