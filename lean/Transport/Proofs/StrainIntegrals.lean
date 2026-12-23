/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Modes
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs.StrainKernel

private def primitive (z : ℝ) :=
  (z / (1+z^2)^2)/4 + (3/8)*(z / (1+z^2) + arctan z)

private lemma primitive_deriv (z : ℝ) :
    HasDerivAt primitive (1/(1+z^2)^3) z := by
  have h := hasDerivAt_id' z
  have hd := (h.pow 2).const_add 1
  have h₁ := h.div (hd.pow 2) (by dsimp; positivity)
  have h₂ := h.div hd (by dsimp; positivity)
  convert! (h₁.div_const 4).add ((h₂.add (Real.hasDerivAt_arctan z)).const_mul (3/8)) using 1
  norm_num
  field_simp
  ring

private lemma primitive_limit : Tendsto primitive atTop (𝓝 (3*π/16)) := by
  have hr (m : ℕ) (hm : 1 ≤ m) : Tendsto (fun z : ℝ => z/(1+z^2)^m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with z hz using by positivity
    filter_upwards [eventually_gt_atTop 0] with z hz
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← sq]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (by nlinarith [sq_nonneg z]) (by omega))
  have h₁ := hr 1 le_rfl
  simp only [pow_one] at h₁
  have ht := ((hr 2 (by decide)).div_const 4).add
    ((h₁.add (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)).const_mul (3/8))
  convert! ht using 2
  ring

private lemma scaled_deriv {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun x => primitive (x/√s)/(s^2*√s)) (1/(s+t^2)^3) t := by
  have hd := (primitive_deriv (t/√s)).comp t ((hasDerivAt_id' t).div_const (√s))
  convert! hd.div_const (s^2*√s) using 1
  rw [div_pow, Real.sq_sqrt hs.le]
  field_simp
  exact Real.sq_sqrt hs.le

lemma cubic_integral {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => 1/(s+t^2)^3) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), 1/(s+t^2)^3) = (3*π/16)/(s^2*√s) := by
  have hl : Tendsto (fun t => primitive (t/√s)/(s^2*√s)) atTop (𝓝 ((3*π/16)/(s^2*√s))) :=
    (primitive_limit.comp (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr hs))).div_const _
  have hn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ 1/(s+t^2)^3 := by intros; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _ => scaled_deriv hs t) hn hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => scaled_deriv hs t) hn hl]
  simp [primitive]

def radius (k t : ℝ) := √(k^2+t^2)
def density (k t : ℝ) := k^2 / radius k t ^ 3

theorem radius_pos {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < radius k t := by
  unfold radius; positivity

theorem radius_sq (k t : ℝ) : radius k t ^ 2 = k^2+t^2 := Real.sq_sqrt (by positivity)

private lemma density_deriv {k : ℝ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (fun x => x/radius k x) (density k t) t := by
  have hd := (((hasDerivAt_id' t).pow 2).const_add (k^2)).sqrt (by dsimp; positivity)
  convert! (hasDerivAt_id' t).div hd (radius_pos hk t).ne' using 1
  unfold density radius
  norm_num
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ k^2+t^2 by positivity)]

private lemma density_limit (k : ℝ) : Tendsto (fun t => t/radius k t) atTop (𝓝 1) := by
  have hi : Tendsto (fun t : ℝ => k/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hr := (((hi.pow 2).add_const 1).sqrt)
  have ht := hr.inv₀ (by norm_num)
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h : (k/t)^2+1 = (k^2+t^2)/t^2 := by field_simp
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le, inv_div, radius]

lemma density_integral {k : ℝ} (hk : 0 < k) :
    IntegrableOn (density k) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), density k t) = 1 := by
  have hn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ density k t := by intros; unfold density radius; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _ => density_deriv hk t) hn
    (density_limit k), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => density_deriv hk t) hn (density_limit k)]
  simp

end Transport.Proofs.StrainKernel
