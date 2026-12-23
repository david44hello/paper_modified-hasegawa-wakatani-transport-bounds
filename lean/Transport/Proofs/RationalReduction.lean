/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RationalTail
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real
namespace Transport.Proofs.RationalTest

lemma charge_mono (P : Profile) (hP : P.Valid) {t r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) :
    Tail.charge P t ^ 2 ≤ Tail.charge P r ^ 2 := by
  obtain ⟨he,hq,_,_,hg,_⟩ := hP
  have ha := Tail.amp_nonneg P.a
  have hb := Tail.amp_nonneg P.b
  have hp := Tail.amp_nonneg P.p
  unfold Tail.charge
  gcongr

lemma reserve_safe (f : Fixture) (c : Params) (hc : f.At c f.G) (hf : (f.profile 1).Valid)
    (k L : ℕ) (h : 0 < reserve f k L) :
    Tail.passes (f.profile 1) c k L ∧ (reserve f k L:ℝ) ≤ Tail.margin (f.profile 1) c k L :=
  safe f c hc hf k L _ _ (by unfold Tail.ratio spectrum; positivity) (ratio_le k L) h

lemma outer_safe (f : Fixture) (c : Params) (hc : f.At c f.G) (hf : (f.profile 1).Valid)
    (K : ℕ) (h : 0 < floorAt f (K+1) 0 (1/(↑(K+1)))) :
    (f.profile 1).TailTest c (spectrum 1 (↑(K+1))) (1/(↑(K+1))) := by
  exact (safe f c hc hf (K+1) 0 _ _ (by positivity) (by push_cast; exact le_rfl) h).1

theorem low_safe (f : Fixture) (c : Params) (hc : f.At c f.G) (hf : (f.profile 1).Valid)
    (k J d L : ℕ) (m : ℚ) (hk : 1 ≤ k) (hb : (f.profile 1).Band d)
    (h : passes f k J d L m = true)
    (hmatrix : L ≠ 0 → ∀ n q, 0 ≤ (f.profile 1).augmented c k L d m n q) :
    (f.profile 1).LowTest c k J d := by
  simp only [passes,decide_eq_true_eq] at h
  obtain ⟨hl,hD,hE,hm,hme,hh⟩ := h
  obtain ⟨hj,hd⟩ := reserve_safe f c hc hf k J hD
  obtain ⟨hs,he⟩ := reserve_safe f c hc hf k L hE
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd' : 0 < (reserve f k J:ℝ) := Rat.cast_pos.mpr hD
  have hm' : 0 ≤ (m:ℝ) := Rat.cast_nonneg.mpr hm
  have hme' : 0 ≤ (reserve f k L:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast hme)
  have hh' : (charge f (ratio k (J-d)):ℝ)^2 ≤
      ((reserve f k L:ℝ)-m)*(reserve f k J:ℝ) := by exact_mod_cast hh
  rw [charge_real] at hh'
  have hh₁ := charge_mono _ hf (by unfold Tail.ratio spectrum; positivity) (ratio_le k (J-d))
  have hh₂ := mul_le_mul (sub_le_sub he (le_refl (m:ℝ))) hd hd'.le
    (hme'.trans (sub_le_sub he (le_refl (m:ℝ))))
  refine ⟨hj,fun n q => ?_⟩
  refine le_trans ?_ (Tail.reduce _ c hf k hk' J d L hb hl hs m hm' (hd'.trans_le hd)
    (hh₁.trans (hh'.trans hh₂)) n q)
  by_cases hL : L = 0
  · subst L
    have hz (v : ℕ → ℂ) : high 0 v = v := by funext i; simp [high]
    rw [Profile.augmented,hz,hz,sub_self,zero_add]
    exact mul_nonneg hm' (Tail.mass_pos _ _ _)
  · exact hmatrix hL n q

end Transport.Proofs.RationalTest
