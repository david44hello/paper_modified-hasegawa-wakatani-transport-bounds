/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialBounds
public import Transport.Proofs.KineticEnvelope
public import Transport.Proofs.CosineWeights
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open Weight

private theorem kinetic_improved (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (n : ℕ) (f : ℝ) (hf : 0 ≤ f)
    (h : Dominates (cosine n) f envelope) :
    Upper (avg (flux c u)) (kineticCost c * f * c.G^2/4) := by
  have hD := c.diff_pos
  have hC : 0 < kineticCost c := by unfold kineticCost; positivity
  refine kinetic_weight c u hu he ha _ (weight_minima n).1 (π/(√3*c.α))
    (kineticCost c*f) (by positivity) (by positivity) ?_
  intro m hm N v
  have hk : 0 < wave c m := by
    have := c.period_pos
    unfold wave
    positivity
  obtain ⟨h₁,h₂⟩ := kinetic_envelope c ha (wave c m) hk
  refine le_trans ?_ (Radial.scaled_test h hC.le N v)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hi : i = 0
  · subst i
    simpa [envelope] using h₁
  · obtain ⟨hl,hu,hD⟩ := h₂ (i+1) (by omega)
    dsimp only
    rw [mul_comm (kineticCost c)]
    exact (div_le_iff₀ hC).mp (hl.trans (hu.le.trans hD.le))

lemma kinetic_from_cosines (h1 : Dominates (cosine 1) (17/20) envelope)
    (h8 : Dominates (cosine 8) (8283/10000) envelope)
    (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    Upper (avg (flux c u)) (153*c.α*c.G^2/(2560*√3*π^3*c.D)) ∧
    Upper (avg (flux c u)) ((8283/10000)*9*c.α*c.G^2/(128*√3*π^3*c.D)) := by
  have hD := c.diff_pos
  constructor
  · convert kinetic_improved c u hu he ha _ _ (by norm_num) h1 using 1
    unfold kineticCost
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  · convert kinetic_improved c u hu he ha _ _ (by norm_num) h8 using 1
    unfold kineticCost
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring

lemma pv_from_cosines (h1 : Dominates (cosine 1) (17/20) envelope)
    (h8 : Dominates (cosine 8) (8283/10000) envelope)
    (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) :
    ∀ f ∈ ([17/20,8283/10000] : List ℝ),
      Upper (avg (flux c u)) (f*c.G^3*Weight.B c/4) ∧
      f*c.G^3*Weight.B c/4 ≤ f*c.G^3/(16*(1+π^2)*c.α) ∧
      Upper (fun T => c.nu (avg (flux c u)) T - 1) (f*c.G^2*Weight.B c/(4*c.D)) := by
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact weighted_pv c u hu he ha hL _ (weight_minima 1).1 _ (by norm_num [Ioo]) h1
  · exact weighted_pv c u hu he ha hL _ (weight_minima 8).1 _ (by norm_num [Ioo]) h8

end Transport.Proofs
end
