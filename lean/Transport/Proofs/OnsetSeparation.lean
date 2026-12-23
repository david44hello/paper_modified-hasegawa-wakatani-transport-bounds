/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetLargeRatio
public import Transport.Proofs.NeutralSeparation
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
namespace OnsetEstimates
open Onset Near

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

open Stability Neutral

private lemma matching_gap (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    Tendsto (fun R => (linear (atRatio c R)-Neutral.energy (atRatio c R) preferred)/(c.D/√R))
      atTop (𝓝 (target^2*√(1+target))) := by
  have ht : Tendsto (fun R : ℝ => target^2/(1+target)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht' := (ht.const_add 1).sqrt.const_mul (target^2*√(1+target))
  rw [add_zero, Real.sqrt_one, mul_one] at ht'
  apply ht'.congr'
  filter_upwards [matching_separation c he hL, eventually_gt_atTop (0:ℝ)] with R h hR
  have hd := c.diff_pos
  have h₁ : linear (atRatio c R)-Neutral.energy (atRatio c R) preferred =
      target^2*√(1+target)/√R*c.D*√(1+target^2/((1+target)*R)) := h.2.2.2
  rw [h₁, div_div]
  field_simp

private lemma normalized_gap (he : c.μ = c.D) (hr : r ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun R => (linear (atRatio c R)-Neutral.energy (atRatio c R) r)/(c.D*√R))
      atTop (𝓝 (threshold c lead - threshold c (coupled r))) := by
  obtain ⟨_,hl,hq,_⟩ := adiabatic_limits c he r hr
  apply (hl.sub hq).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hd := c.diff_pos
  rw [← sub_div,show R*c.D*c.D = R*c.D^2 by ring,Real.sqrt_mul hR.le,Real.sqrt_sq hd.le,mul_comm (√R)]

end OnsetEstimates
open OnsetEstimates Near Onset Stability Neutral

theorem onset_width_separation (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    let s := π^2+4
    let r := Neutral.matching s
    let C := Neutral.atRatio c
    Tendsto (fun R => (Neutral.linear (C R)-Neutral.energy (C R) r)/(c.D/√R))
      atTop (𝓝 (s^2*√(1+s))) ∧
    ∀ᶠ R : ℝ in atTop, ∀ δ K₀, Onset.Gap (C R) r δ K₀ →
      Neutral.energy (C R) r + Onset.radius (C R) r δ K₀ < Neutral.linear (C R) := by
  intro s r C
  have h : Tendsto (fun R => (linear (C R)-Neutral.energy (C R) r)/(c.D/√R))
      atTop (𝓝 (s^2*√(1+s))) := matching_gap he hL
  refine ⟨h,?_⟩
  have hs : 0 < s := target_pos
  obtain ⟨B,_,hB⟩ := onset_width r preferred_in
  have hb : Tendsto (fun R : ℝ => B/√R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (1:ℝ),hb.eventually_lt h (by positivity)]
    with R hR hlt
  intro δ K₀ gap
  have hp := zero_lt_one.trans_le hR
  have hd := c.diff_pos
  have hr' : (C R).R = R := family_ratio c hp
  have hw : Onset.radius (C R) r δ K₀ ≤ B*c.D/(C R).R :=
    (hB (C R) he (hr'.symm ▸ hR) δ K₀ gap).2.2
  rw [hr'] at hw
  have hsg : 0 < c.D/√R := by positivity
  have heq : B*c.D/R = B/√R*(c.D/√R) := by
    rw [div_mul_div_comm,← sq,Real.sq_sqrt hp.le]
  have hg := (lt_div_iff₀ hsg).mp hlt
  rw [heq] at hw
  linarith only [hw,hg]

theorem onset_unmatched (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hne : r ≠ Neutral.matching (π^2+4)) :
    let C := Neutral.atRatio c
    let d := threshold c Neutral.lead - threshold c (Neutral.coupled r)
    0 < d ∧ Tendsto (fun R => (Neutral.linear (C R)-Neutral.energy (C R) r)/(c.D*√R))
      atTop (𝓝 d) := by
  intro C d
  refine ⟨sub_pos.mpr ?_, normalized_gap he hr⟩
  have hu := threshold_upper (coupled_nonneg c r) le_rfl (by decide : 1 ≤ 2)
  have hl := (matching_lattice c hL).2.1.1.2.2
  rw [(distinguished hL).2,(distinguished hL).1] at hu hl
  rw [← hl]
  exact hu.trans_lt (lt_of_le_of_ne (compare_lead r target_pos (by norm_num))
    (mt (match_iff (Ioo_subset_Icc_self hr) target_pos (by norm_num)).mp hne))

end Transport.Proofs
end
