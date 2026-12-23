/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralEquation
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

lemma eigen_criterion (he : c.μ = c.D) (ha : 0 < c.α) (hs : 0 < s) (k : ℝ)
    (z : ℂ) (hz : 0 ≤ z.re) :
    Eigen c s k z ↔ growth c s (z.re+c.D*s) = (k*c.G*c.α)^2 ∧
      z.im = -(k*c.G*c.α)/damping c s (z.re+c.D*s) := by
  rw [linear_characteristic c he ha]
  refine (real_system c s k z).trans ?_
  exact eliminate ha hs (add_pos_of_nonneg_of_pos hz (mul_pos c.diff_pos hs)) k

lemma unstable_above (he : c.μ = c.D) (ha : 0 < c.α) (hs : 0 < s) (hk : 0 < k) :
    (∃ z : ℂ, Eigen c s k z ∧ 0 < z.re) ↔ modeLinear c s k < c.G := by
  have hp := mul_pos c.diff_pos hs
  have hG := c.drop_pos
  have hb := linear_pos ha hs hk
  have h0 := at_neutral he ha hs hk
  constructor
  · rintro ⟨z,hz,hx⟩
    have hh := ((eigen_criterion he ha hs k z hx.le).mp hz).1
    have hl := strict_growth ha hs (show c.D*s ∈ Ioi 0 from hp)
      (show z.re+c.D*s ∈ Ioi 0 from add_pos hx hp) (lt_add_of_pos_left _ hx)
    rw [h0,hh] at hl
    by_contra! hn
    exact hl.not_ge (by gcongr)
  · intro hg
    let X := k*c.G*c.α
    let p := c.D*s + X/(c.α*(1+s))
    have hX : 0 < X := by unfold X; positivity
    have h1 : c.D*s < p := lt_add_of_pos_right _ (by positivity)
    have h2 := hp.trans h1
    have heq : growth c s (c.D*s) < X^2 := by rw [h0]; unfold X; gcongr
    have hupper : X^2 ≤ growth c s p := by
      have h3 : X/(c.α*(1+s)) ≤ p := le_add_of_nonneg_left hp.le
      have h4 : X ≤ p*damping c s p := ((div_le_iff₀ (by positivity)).mp h3).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) h2.le)
      refine (pow_le_pow_left₀ hX.le h4 2).trans ?_
      rw [mul_pow,growth]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    have hc : Continuous (growth c s) := by unfold growth damping; fun_prop
    obtain ⟨p',hp',hx⟩ := intermediate_value_Icc h1.le hc.continuousOn
      (show X^2 ∈ Icc _ _ from ⟨heq.le,hupper⟩)
    have hne : c.D*s ≠ p' := by rintro hh; rw [← hh] at hx; exact heq.ne hx
    let z : ℂ := ⟨p'-c.D*s, -X/damping c s p'⟩
    have hz : 0 < z.re := sub_pos.mpr (lt_of_le_of_ne hp'.1 hne)
    refine ⟨(z:ℂ),(eigen_criterion he ha hs k z hz.le).mpr ?_,hz⟩
    rw [show z.re+c.D*s=p' by change p'-c.D*s+c.D*s=p'; ring]
    exact ⟨hx,rfl⟩

end Stability
open Stability

theorem linear_neutral (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    (∀ ω : ℝ, Neutral.Eigen c s k (Complex.I*(ω:ℂ)) ↔
      c.G = modeLinear c s k ∧ ω = Neutral.frequency c s k) ∧
    ((∃ z : ℂ, Neutral.Eigen c s k z ∧ 0 < z.re) ↔ modeLinear c s k < c.G) := by
  refine ⟨fun ω => ?_,unstable_above he ha hs hk⟩
  have hx : (Complex.I*(ω:ℂ)).re = 0 := by simp
  have hy : (Complex.I*(ω:ℂ)).im = ω := by simp
  have hG := c.drop_pos
  have hL := linear_pos ha hs hk
  rw [eigen_criterion he ha hs k _ hx.ge,hx,hy,zero_add,at_neutral he ha hs hk]
  have heq : Stability.damping c s (c.D*s) = 2*c.D*s^2+c.α*(1+s) := by
    unfold Stability.damping
    ring
  rw [heq,Neutral.frequency,and_congr_left_iff]
  intro _
  constructor
  · intro h
    have hm := (sq_eq_sq₀ (by positivity) (by positivity)).mp h
    exact (mul_left_cancel₀ hk.ne' (mul_right_cancel₀ ha.ne' hm)).symm
  · intro h
    rw [h]

end Transport.Proofs
