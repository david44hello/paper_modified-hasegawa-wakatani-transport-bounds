/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralRatio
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

lemma shape_identity (r s : ℝ) :
    (1+s)^2-(1+(2*r-1)*s)^2 = 4*(1-r)*s*(1+r*s) := by ring

lemma ratio_pos (hr : r ∈ Icc (0:ℝ) 1) (hs : 0 < s) :
    0 ≤ 1-((1+(2*r-1)*s)/(1+s))^2 := by
  have hx := hr.1
  have hy := sub_nonneg.mpr hr.2
  rw [sub_nonneg,div_pow,div_le_one (by positivity),← sub_nonneg,shape_identity]
  positivity

lemma coupled_square (hr : r ∈ Icc (0:ℝ) 1) (hs : 0 < s) (k : ℝ) :
    coupled r s k^2 = (1+s)*((1+s)^2-(1+(2*r-1)*s)^2)/k^2 := by
  rw [coupled,lead,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (ratio_pos hr hs)]
  by_cases hk : k = 0
  · simp [hk]
  field_simp

lemma coupled_factor (hr : r ∈ Icc (0:ℝ) 1) (hs : 0 < s) (k : ℝ) :
    coupled r s k^2 = (1+s)*(4*(1-r)*s*(1+r*s))/k^2 := by
  rw [coupled_square hr hs,shape_identity]

lemma matching_range (hs : 1 < s) : matching s ∈ Ioo (0:ℝ) 1 := by
  have hp := zero_lt_one.trans hs
  unfold matching
  exact ⟨div_pos (sub_pos.mpr hs) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma match_condition (r : ℝ) (hs : 0 < s) :
    1+(2*r-1)*s = 0 ↔ r = matching s := by
  rw [matching,eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith only [h]

lemma match_eq (hs : 0 < s) (k : ℝ) : coupled (matching s) s k = lead s k := by
  simp [coupled,(match_condition (matching s) hs).mpr rfl]

lemma compare_lead (r : ℝ) (hs : 0 < s) (hk : 0 < k) : coupled r s k ≤ lead s k := by
  refine mul_le_of_le_one_right (lead_pos hs hk).le ?_
  exact (Real.sqrt_le_iff).mpr ⟨zero_le_one,by rw [one_pow]; exact sub_le_self _ (sq_nonneg _)⟩

lemma match_iff (hr : r ∈ Icc (0:ℝ) 1) (hs : 0 < s) (hk : 0 < k) :
    coupled r s k = lead s k ↔ r = matching s := by
  constructor
  · intro he
    have hx := congrArg (fun v : ℝ => v^2) he
    rw [coupled_square hr hs,lead,div_pow,mul_pow,Real.sq_sqrt (by positivity)] at hx
    apply (match_condition r hs).mp
    have hh := (div_left_inj' (pow_ne_zero 2 hk.ne')).mp hx
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ (show 1+s ≠ 0 by positivity)
    linarith only [hh]
  · rintro rfl
    exact match_eq hs k

lemma coupled_strict (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hst : s < t) (hk : 0 < k) :
    coupled r s k < coupled r t k := by
  have ht := hs.trans hst
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  have hpos : 0 ≤ coupled r t k := mul_nonneg (lead_pos ht hk).le (sqrt_nonneg _)
  apply lt_of_pow_lt_pow_left₀ 2 hpos
  rw [coupled_factor (Ioo_subset_Icc_self hr) hs,coupled_factor (Ioo_subset_Icc_self hr) ht]
  gcongr

lemma radial_strict (hj : 1 < j) (k : ℝ) : spectrum 1 k < spectrum j k := by
  unfold spectrum
  gcongr

end Stability
end Transport.Proofs
