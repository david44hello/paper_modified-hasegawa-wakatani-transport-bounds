/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.OnsetSteps
public import Transport.Proofs.DomeConvex
public import Transport.Proofs.InterpolationEndpoint
public import Transport.Proofs.DomeBalance
public import Transport.Proofs.InterpolationDecay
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
namespace DriveEstimates
open Channel Master

variable {c : Params} {u : Fields} {s k t ρ : ℝ} {j m : ℕ}

lemma L_convex : StrictConvexOn ℝ (Ioi (0:ℝ)) Drive.L := by
  let x : ℝ := 493/50
  let a := 1+4/5*(1+x)
  let b := 1+x
  let w : ℝ := 4/(901/500)^2
  have hx : 0 < x := by unfold x; norm_num
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hw : 0 < w := by unfold w; positivity
  refine (Comparison.reciprocal_sum (a := w*x*a*b) (b := w*(a*b+4/5*x*b+x*a))
    (c := w*(a+4/5*(x+b))) (d := w*(4/5)) (e := 0)
    (by positivity) (by positivity) (by positivity) le_rfl).congr ?_
  intro t ht
  have hp : 0 < t := ht
  unfold Drive.L a b w x
  field_simp
  ring

lemma L_lower (hk : 0 < k) (hs : 493/50+k^2 ≤ s) :
    Drive.L (k^2) ≤ 4*(1-Drive.ratio)*s*(1+Drive.ratio*s)*(1+s)/k^2 := by
  let t := 493/50+k^2
  have ht : 0 < t := by unfold t; positivity
  have hr : Drive.ratio ∈ Ioo (0:ℝ) 1 := Interpolation.ratio_range
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hs' := ht.trans_le hs
  have hw : (1+4/5*(1+t))/(901/500)^2 ≤ (1-Drive.ratio)*(1+Drive.ratio*t) := by
    rw [show Drive.ratio = 265863940/597751037 by norm_num [Drive.ratio,Drive.total,B2]]
    rw [← sub_nonneg]
    ring_nf
    positivity
  calc
    _ = 4*t*((1+4/5*(1+t))/(901/500)^2)*(1+t)/k^2 := by unfold Drive.L t; ring
    _ ≤ 4*t*((1-Drive.ratio)*(1+Drive.ratio*t))*(1+t)/k^2 := by gcongr
    _ = 4*(1-Drive.ratio)*t*(1+Drive.ratio*t)*(1+t)/k^2 := by ring
    _ ≤ _ := by gcongr

end DriveEstimates
open DriveEstimates Channel Master

theorem drive_parameters :
    (B2.aQ:ℝ)/B2.aE ∈ Ioo (4/5:ℝ) (401/500) ∧ 6 < (B2.aE:ℝ) ∧
    B2.cφ = 1 ∧ B2.cζ = 0 ∧ B2.γ = 101101/25000000000000 ∧
    B2.γ ∈ Ioo (0:ℚ) (5/1000000000) ∧
    (∀ x, (B2.profile 1).weight x = 1-91/101*Real.cos (2*π*x) ∧
      (B2.profile 1).weight x ∈ Ioo (0:ℝ) 2) ∧
    B2.exactValue = 298813656625050346524228917/220592028108955450000000000 ∧
    B2.exactValue ≤ 1354599/1000000 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [B2]
  intro x
  norm_num [Profile.weight,Fixture.profile,scaleHarmonics,cosSeries]
  constructor
  · ring
  · constructor <;> linarith only [Real.neg_one_le_cos (2*π*x),Real.cos_le_one (2*π*x)]

theorem drive_modal_floor (c : Params) (hc : B2.At c c.G) (j m : ℕ)
    (hj : 1 ≤ j) (hm : 1 ≤ m) :
    let k := wave c m
    let s := spectrum j k
    let r := Drive.ratio
    k = m ∧ Drive.L (k^2) ≤ 4*(1-r)*s*(1+r*s)*(1+s)/k^2 ∧
    4*(1-r)*s*(1+r*s)*(1+s)/k^2 ≤ (modeNL c r s k / √(c.α*c.D))^2 := by
  intro k s r
  obtain ⟨hd,he,ha,hl⟩ := Interpolation.parameters hc
  have hα : 0 < c.α := by rw [ha]; norm_num
  have hR : 0 < c.R := div_pos hα c.visc_pos
  have hk : 0 < k := Near.wave_pos c hm
  have hs : 0 < s := Near.spectral_pos hj k
  have hr : r ∈ Ioo (0:ℝ) 1 := Interpolation.ratio_range
  have hx : 493/50+k^2 ≤ s := by
    refine le_trans ?_ (Stability.radial_compare hj k)
    exact Interpolation.spectral_floor 0 k
  refine ⟨Stability.lattice_integer hl m, L_lower hk hx,?_⟩
  have hp := hr.1
  have hu := sub_pos.mpr hr.2
  rw [Stability.nl_scaled_square he hα hr hs hk]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem drive_lattice :
    StrictConvexOn ℝ (Ioi (0:ℝ)) Drive.L ∧
    1400 < Drive.L 1 ∧ Drive.L 4 ∈ Ioo (816:ℝ) 830 ∧ 850 < Drive.L 9 ∧
    IsLeast (Set.range (fun i : ℕ => Drive.L ((↑(i+1):ℝ)^2))) (Drive.L 4) ∧
    (57/2:ℝ)^2 < 816 ∧ 1/500 ≤ 1-(57/2)/√816 := by
  have h₁ : 1400 < Drive.L 1 := by norm_num [Drive.L]
  have h₄ : Drive.L 4 ∈ Ioo (816:ℝ) 830 := by norm_num [Drive.L]
  have h₉ : 850 < Drive.L 9 := by norm_num [Drive.L]
  refine ⟨L_convex,h₁,h₄,h₉,⟨⟨1,by norm_num⟩,?_⟩,by norm_num,?_⟩
  · rintro _ ⟨i,rfl⟩
    by_cases h : i+1 = 2
    · norm_num [h]
    exact (Comparison.minimum_four L_convex (by linarith [h₄.2])
      (by linarith [h₄.2]) _ (Nat.succ_pos i) h).le
  · have h : 57/2/√816 ≤ 499/500 := by
      rw [div_le_iff₀ (by positivity)]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    linarith only [h]

end Transport.Proofs
end
