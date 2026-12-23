/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.WeightedBounds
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

namespace Weighted

lemma reciprocal_frequency :
    Tendsto (fun k : ℝ => 1/k^2) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))

/-- Cancel the leading six powers of k before taking the limit. -/
private lemma normalized (c : Params) (j : ℕ) {k : ℝ} (hk : 0 < k) :
    let a := ((j:ℝ)*π)^2
    let t := 1/k^2
    c.D*k^4*d c j k =
      c.D / ((1+(1+a)*t)*(c.D*(1+a*t)^2 + c.α*t*(1+(1+a)*t))) := by
  intro a t
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have hai : 0 ≤ a := sq_nonneg _
  have ht : 0 < t := by unfold t; positivity
  change c.D*k^4*(k^2/((1+(a+k^2))^2*(c.α+c.D*(a+k^2)^2/(1+(a+k^2))))) = _
  unfold t
  field_simp
  ring

end Weighted

theorem weight_frequency (c : Params) (j : ℕ) (_hj : 1 ≤ j) :
    Tendsto (fun k => c.D*k^4*Weight.d c j k) atTop (𝓝 1) := by
  let a := ((j:ℝ)*π)^2
  let f (t : ℝ) := c.D / ((1+(1+a)*t)*(c.D*(1+a*t)^2 + c.α*t*(1+(1+a)*t)))
  have hd := c.diff_pos.ne'
  have hf : ContinuousAt f 0 := by
    unfold f
    exact continuousAt_const.div (by fun_prop) (by simp [hd])
  have h := hf.tendsto.comp Weighted.reciprocal_frequency
  rw [show f 0 = 1 by simp [f,hd]] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  exact (Weighted.normalized c j hk).symm

end Transport.Proofs
end
