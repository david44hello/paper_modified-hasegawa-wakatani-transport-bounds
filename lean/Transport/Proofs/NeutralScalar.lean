/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralObstruction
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

lemma small_scalar_bound (he : c.μ = c.D) (ha : 0 < c.α) {ε : ℝ} (hε : 0 < ε)
    (hs : smallTest c ε) (hL : c.Ly = 2*π) :
    c.G ≤ (scalarLimit*(1+c.R)^2)*linear c := by
  let S := (π^2+1)^3*(1+c.R)^2
  have hR : 0 < c.R := div_pos ha c.visc_pos
  have hS : 0 < S := by unfold S; positivity
  have h1 := small_constraint he ha hε hs hL (by decide : 1 ≤ 1)
  have h2 := small_constraint he ha hε hs hL (by decide : 1 ≤ 2)
  simp only [Nat.cast_one,one_pow,mul_one] at h1
  simp only [Nat.cast_ofNat,show (2:ℝ)^2 = 4 by norm_num] at h2
  have heq : (π^2+4)^3*(1+c.R)^2 = scalarRatio*S := by
    unfold scalarRatio S
    field_simp
  rw [heq,mul_comm _ 4] at h2
  have hh := two_parabolas hS h1 h2
  have hx := scalar_constants.2.2.2.1
  have hD := c.diff_pos
  apply le_of_mul_le_mul_left _ (show 0 < c.α/c.D^2 by positivity)
  refine hh.trans ?_
  unfold S
  linarith only [mul_le_mul_of_nonneg_left (small_lower he ha hL)
    (by positivity : 0 ≤ scalarLimit*(1+c.R)^2)]

end Stability
open Stability

theorem scalar_obstruction :
    Neutral.scalarLimit ∈ Ioo (0:ℝ) 1 ∧
    ∀ ξ : ℝ, 0 < ξ → ∃ δ : ℝ, 0 < δ ∧ ∀ c : Params, c.μ = c.D → c.Ly = 2*π →
      c.R ∈ Ioo (0:ℝ) δ → ∀ ε : ℝ, 0 < ε → smallTest c ε →
      c.G ≤ (Neutral.scalarLimit+ξ)*Neutral.linear c := by
  have hx := scalar_constants.2.2.2
  refine ⟨hx,fun ξ hξ => ⟨min 1 (ξ/3),by positivity,fun c he hL hR ε hε hs => ?_⟩⟩
  have ha : 0 < c.α := by
    have hp := (lt_div_iff₀ c.visc_pos).mp hR.1
    simpa using hp
  have h0 := hR.1
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hR.2
  apply (small_scalar_bound he ha hε hs hL).trans
  apply mul_le_mul_of_nonneg_right _ (linear_positive ha).le
  nlinarith only [h0,h1,h2,mul_nonneg (sub_nonneg.mpr hx.2.le) (show 0 ≤ 2*c.R+c.R^2 by positivity),
    mul_nonneg h0.le (sub_nonneg.mpr h1.le)]

end Transport.Proofs
