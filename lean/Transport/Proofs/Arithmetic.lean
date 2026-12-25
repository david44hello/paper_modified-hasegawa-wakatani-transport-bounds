/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Fixtures
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set
namespace Transport.Proofs

theorem fixture_arithmetic :
    B1.Arithmetic ∧ B2.Arithmetic ∧ B3.Arithmetic ∧ B4.Arithmetic ∧ B5.Arithmetic := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold Fixture.Arithmetic
    decide +kernel

theorem first_drive :
    (B1.G:ℝ)^2 - (√(512/5))^2 = 9/625 ∧ 0 < √(512/5) / B1.G ∧
      √(512/5) / B1.G < 1 := by
  have h : (B1.G:ℝ) = 253/25 := by norm_num [B1]
  rw [h, Real.sq_sqrt (by norm_num)]
  refine ⟨by norm_num, by positivity, ?_⟩
  rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

theorem conjugate_interpolation (R I t : ℝ) (hp : 0 ≤ R+I) (hm : 0 ≤ R-I)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    R + t*I = (1+t)/2*(R+I) + (1-t)/2*(R-I) ∧ 0 ≤ R + t*I := by
  have hid : R + t*I = (1+t)/2*(R+I) + (1-t)/2*(R-I) := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  exact add_nonneg (mul_nonneg (by linarith [ht.1]) hp) (mul_nonneg (by linarith [ht.2]) hm)

theorem tail_floor (A B C N Q : ℝ) (hA : 0 < A) (hB : 0 < B) (hd : C^2 < A*B) :
    0 < (A*B-C^2)/(A+B) ∧
      (A*B-C^2)/(A+B)*(N^2+Q^2) ≤ A*N^2 + B*Q^2 - 2*C*N*Q := by
  refine ⟨div_pos (sub_pos.mpr hd) (add_pos hA hB), ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hA hB)]
  linarith only [sq_nonneg (A*N-C*Q), sq_nonneg (B*Q-C*N)]

theorem tail_absorption (L E T n q δ : ℝ) (hδ : 0 < δ)
    (hL : E^2/δ ≤ L) (hT : δ*q^2 ≤ T) :
    0 ≤ L*n^2 + 2*E*n*q + T := by
  have hn := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hL) (sq_nonneg n)
  apply nonneg_of_mul_nonneg_right _ hδ
  linarith only [hn, mul_le_mul_of_nonneg_left hT hδ.le, sq_nonneg (E*n + δ*q)]

end Transport.Proofs
end
