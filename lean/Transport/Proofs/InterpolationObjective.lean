/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InterpolationBlend
import Mathlib.Analysis.Real.Pi.Bounds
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
namespace Transport.Proofs.Interpolation
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

variable {r : ℝ}

lemma cost (r : ℝ) : (profile r).cost = r^2 * (B2.profile 1).cost := by
  simp only [Profile.cost,profile,Fixture.profile,cost_scaled]
  ring

private lemma quotient {G H D γ r V : ℝ} (hG : 0 < G) (hH : G ≤ H) (hD : 0 < D)
    (hγ : 0 ≤ γ) (hr : 0 < r) :
    1 + (r^2*V + r^2*γ*G^2/(4*D))/(G*(r*H)) ≤
      1 + r*(H/G)*((1 + (V + γ*H^2/(4*D))/(H*H)) - 1) := by
  have hH' := hG.trans_le hH
  apply add_le_add_right
  calc
    _ ≤ (r^2*V + r^2*γ*H^2/(4*D))/(G*(r*H)) := by gcongr
    _ = _ := by field_simp; ring

lemma objective (hc : B2.At c c.G) (hr : 0 < r) (hG : c.G ≤ 16/5)
    (hg : c.G = (1-r)*(57/20)+r*(16/5)) :
    (profile r).objective c ≤ 1 + r*((16/5)/c.G)*((B2.exactValue:ℝ)-1) := by
  obtain ⟨hd,ho⟩ := scaled_objective B2 (stored_arithmetic B2 (by simp)) (upper c) 1
    zero_lt_one (by rw [one_mul]; exact upper_at hc)
  rw [Profile.objective,hd] at ho
  rw [Profile.objective,denominator c r hg,cost,← ho]
  exact quotient c.drop_pos hG c.diff_pos (γ := (B2.γ:ℝ)) (by norm_num [B2]) hr

end Transport.Proofs.Interpolation
