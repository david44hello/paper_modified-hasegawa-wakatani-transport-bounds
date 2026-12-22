/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Balances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real
namespace Transport.Proofs

theorem joint_enstrophy (q z p e : ℝ) (h : p^2 + z^2 ≤ q*z + e) :
    3*z*p ≤ q^2 + 5*e/2 := by
  linarith only [h, sq_nonneg (5*p-3*z), sq_nonneg (4*q-5*z), sq_nonneg z]

theorem solve_flux (L a b : ℝ) (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 ≤ b)
    (h : L^2 ≤ a^2 + b^2 * √L) :
    L ≤ a + min (b ^ ((4:ℝ)/3)) (b^2 / (2 * √a)) := by
  by_cases hsmall : L ≤ a
  · exact hsmall.trans (le_add_of_nonneg_right (le_min (by positivity) (by positivity)))
  have hd : 0 < L - a := sub_pos.mpr (lt_of_not_ge hsmall)
  have hl : 0 < L := by linarith
  have hs : 0 < √L := Real.sqrt_pos.2 hl
  have hfac : (L-a)*(L+a) ≤ b^2*√L := by linarith only [h]
  rw [← sub_le_iff_le_add', le_min_iff]
  constructor
  · have hroot : (L-a)*√L ≤ b^2 := by
      apply le_of_mul_le_mul_right _ hs
      rw [mul_assoc, Real.mul_self_sqrt hL]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith : L ≤ L+a) hd.le) hfac
    have hsq := pow_le_pow_left₀ (by positivity) hroot 2
    rw [mul_pow, Real.sq_sqrt hL, ← pow_mul] at hsq
    have hc : (L-a)^3 ≤ b^4 := by
      rw [pow_succ]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith : L-a ≤ L) (sq_nonneg _)) hsq
    have hpow := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast_mul hd.le, ← Real.rpow_natCast_mul hb] at hpow
    norm_num [← mul_div_assoc] at hpow
    exact sub_le_iff_le_add.mpr hpow
  · have ham : 2*√a*√L ≤ L+a := by
      linarith only [sq_nonneg (√L - √a), Real.sq_sqrt hL, Real.sq_sqrt ha.le]
    apply (le_div_iff₀ (by positivity : 0 < 2*√a)).2
    apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ham hd.le) hfac

theorem data_witness (c : Params) : WallData c (fun _ => 0) ∧ EnergyData c (fun _ => 0) := by
  have layer_cost {δ : ℝ} (hδ : layer δ) : 0 ≤ c.D*c.G^2*(1/(2*δ)-1) := by
    apply mul_nonneg (mul_nonneg c.diff_pos.le (sq_nonneg _))
    exact sub_nonneg.mpr ((le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hδ.1)).2
      (by linarith [hδ.2]))
  refine ⟨⟨⟨0, le_rfl, ?_⟩, 0, le_rfl, ?_⟩, ?_⟩
  · intro δ hδ T _
    refine ⟨0,0,0,le_rfl,le_rfl,?_⟩
    simpa using layer_cost hδ
  · intro δ hδ T _
    refine ⟨0,0,0,0,0,0,0,0,?_⟩
    simpa using And.intro (div_nonneg c.drop_pos.le (by norm_num : (0:ℝ) ≤ 2)) (layer_cost hδ)
  · intro r _ _
    refine ⟨0, le_rfl, ?_⟩
    intro T _
    exact ⟨0, 0, le_rfl, le_rfl, by simp⟩

end Transport.Proofs
end
