/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetSpectrum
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
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

lemma a_pos (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) : 0 < a c r s := by
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have h1 := sub_pos.mpr hr.2
  unfold a
  positivity

lemma b_pos (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) : 0 < b c r s := by
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have h1 := sub_pos.mpr hr.2
  have h0 := hr.1
  unfold b
  positivity

lemma a_mono (c : Params) (r : ℝ) (hst : s ≤ t) : a c r s ≤ a c r t := by
  have hD := c.diff_pos
  unfold a
  gcongr

lemma b_mono (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hst : s ≤ t) :
    b c r s ≤ b c r t := by
  have hD := c.diff_pos
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  have ht := hs.trans_le hst
  unfold b
  gcongr

lemma det_identity (c : Params) (r s : ℝ) :
    dissDet c.D c.α r s = a c r s * b c r s - (r*c.D*s^2-(1-r)*c.α)^2 := rfl

def floorRatio (c : Params) (r : ℝ) := (1-r)*r*c.D^2/(c.D+c.α)^2

lemma floor_pos (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < floorRatio c r := by
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have h1 := sub_pos.mpr hr.2
  have h0 := hr.1
  unfold floorRatio
  positivity

lemma chi_range (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hs : π^2 ≤ s) :
    chi c r s ∈ Icc (floorRatio c r) 1 := by
  have h1 : 1 ≤ s := by nlinarith [pi_gt_three]
  have hp := zero_lt_one.trans_le h1
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hA := a_pos c hr hp
  have hB := b_pos c hr hp
  have ha' : a c r s ≤ (c.D+c.α)*s := by
    unfold a
    rw [add_mul]
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 1-r ≤ s) ha]
  have hb' : b c r s ≤ (c.D+c.α)*s^3 := by
    have hx : 1-r+r*s ≤ s := by nlinarith only [mul_nonneg hr1.le (sub_nonneg.mpr h1)]
    have hy : 1-r ≤ s^3 := by linarith [one_le_pow₀ h1 (n := 3)]
    unfold b
    calc
      _ ≤ s*c.D*s^2+s^3*c.α := by gcongr
      _ = _ := by ring
  constructor
  · rw [chi,le_div_iff₀ (mul_pos hA hB)]
    calc
      _ ≤ floorRatio c r * (((c.D+c.α)*s)*((c.D+c.α)*s^3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha' hb' hB.le (by positivity)) (floor_pos c hr).le
      _ = (1-r)*r*c.D^2*s^4 := by unfold floorRatio; field_simp
      _ ≤ _ := det_lower c hr hp.le
  · rw [chi,div_le_iff₀ (mul_pos hA hB),one_mul,det_identity]
    exact sub_le_self _ (sq_nonneg _)

lemma sigma_le (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hs : π^2 ≤ s) :
    Onset.sigma c r ≤ chi c r s := by
  apply csInf_le _ (show chi c r s ∈ chi c r '' Ici (π^2) from ⟨s,hs,rfl⟩)
  exact ⟨floorRatio c r,by rintro _ ⟨t,ht,rfl⟩; exact (chi_range c hr ht).1⟩

lemma sigma_range (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) : Onset.sigma c r ∈ Ioc (0:ℝ) 1 := by
  refine ⟨(floor_pos c hr).trans_le ?_,(sigma_le c hr le_rfl).trans (chi_range c hr le_rfl).2⟩
  apply le_csInf ((nonempty_Ici (a := π^2)).image (chi c r))
  rintro _ ⟨t,ht,rfl⟩
  exact (chi_range c hr ht).1

lemma fraction_range (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) :
    Onset.sigma c r*δ/4 ∈ Ioo (0:ℝ) 1 := by
  have hx := sigma_range c hr
  exact ⟨div_pos (mul_pos hx.1 hd.1) (by norm_num),by
    linarith only [mul_le_mul hx.2 hd.2 hd.1.le zero_le_one]⟩

lemma kappa_range (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) :
    kappa c r δ ∈ Ioc (0:ℝ) 1 := by
  have hx := fraction_range c hr hd
  unfold kappa
  exact ⟨sub_pos.mpr (by
    apply (Real.sqrt_lt (by linarith [hx.2]) (by norm_num)).mpr
    linarith [hx.1]),sub_le_self _ (Real.sqrt_nonneg _)⟩

lemma third_pos (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < thirdCost c r :=
  lt_of_lt_of_le (one_div_pos.mpr (b_pos c hr (spectral_pos (by decide : 1 ≤ 3) 0)))
    (le_max_left _ _)

end Near
open Near

theorem onset_constants (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀) :
    Onset.sigma c r ∈ Ioc (0:ℝ) 1 ∧ 0 < Onset.kappa c r δ ∧
    0 < Onset.K8 c r δ K₀ ∧ 0 < Onset.radius c r δ K₀ := by
  have hp := critical_pos he ha hr
  have hk := (kappa_range c hr gap.1).1
  have hD := c.diff_pos
  have hr0 := hr.1
  have hm : 0 < Onset.etaMax c r δ := by unfold Onset.etaMax; positivity
  have hs := spectral_pos le_rfl K₀
  have hK : 0 < Onset.K8 c r δ K₀ := by
    have ht := third_pos c hr
    have h1 := a_pos c hr hs
    have h2 := b_pos c hr hs
    unfold Onset.K8
    positivity
  refine ⟨sigma_range c hr,hk,hK,?_⟩
  have hd := gap.1.1
  unfold Onset.radius
  positivity

end Transport.Proofs
