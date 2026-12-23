/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SingleTruncation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace SingleCalculation
open SingleMode
open scoped ComplexConjugate

variable {c : Params} {A a : ℂ} {w x y t ν Γ G : ℝ}

private lemma share_bounds {b e : ℝ} (he : 0 < e)
    (hl : 96175/100000*(8/5*e) < -π*b) (hu : -π*b < 96185/100000*(8/5*e)) :
    b/(-(16/5)*e/(2*π)) ∈ Ioo (96175/100000:ℝ) (96185/100000) := by
  rw [show b/(-(16/5)*e/(2*π)) = -π*b/(8/5*e) by field_simp; ring]
  exact ⟨(lt_div_iff₀ (by positivity)).mpr hl,(div_lt_iff₀ (by positivity)).mpr hu⟩

end SingleCalculation
open SingleCalculation
open scoped ComplexConjugate

theorem single_measured (b e : ℝ) :
    let share := b/(-(16/5)*e/(2*π))
    (b ∈ Icc (-3024385/100000000:ℝ) (-3024375/100000000) →
      e ∈ Icc (61741055/1000000000:ℝ) (61741065/1000000000) →
      -π*b ∈ Ioo (950135/10000000:ℝ) (950145/10000000) ∧
      share ∈ Ioo (96175/100000:ℝ) (96185/100000)) ∧
    (b ∈ Icc (-3024245/100000000:ℝ) (-3024235/100000000) →
      e ∈ Icc (61737395/1000000000:ℝ) (61737405/1000000000) →
      -π*b ∈ Ioo (950085/10000000:ℝ) (950095/10000000) ∧
      share ∈ Ioo (96175/100000:ℝ) (96185/100000)) := by
  intro share
  have hp : 31415926/10000000 < π := by linarith only [pi_gt_d20]
  have hq : π < 31415927/10000000 := by linarith only [pi_lt_d20]
  constructor
  · intro hb he
    have hl : 950135/10000000 < -π*b := by
      nlinarith only [mul_lt_mul_of_pos_right hp (by linarith [hb.2] : 0 < -b), hb.2]
    have hu : -π*b < 950145/10000000 := by
      nlinarith only [mul_lt_mul_of_pos_right hq (by linarith [hb.2] : 0 < -b), hb.1]
    exact ⟨⟨hl,hu⟩,share_bounds (by linarith [he.1]) (by linarith [he.2]) (by linarith [he.1])⟩
  · intro hb he
    have hl : 950085/10000000 < -π*b := by
      nlinarith only [mul_lt_mul_of_pos_right hp (by linarith [hb.2] : 0 < -b), hb.2]
    have hu : -π*b < 950095/10000000 := by
      nlinarith only [mul_lt_mul_of_pos_right hq (by linarith [hb.2] : 0 < -b), hb.1]
    exact ⟨⟨hl,hu⟩,share_bounds (by linarith [he.1]) (by linarith [he.2]) (by linarith [he.1])⟩

end Transport.Proofs
end
