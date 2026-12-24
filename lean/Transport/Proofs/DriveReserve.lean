/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DriveFlat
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

open Drive
open scoped ComplexConjugate

lemma dissipated (hu : Test c u) (ht : 0 ≤ t) :
    HasSum (fun p => total*Dome.loss c u ratio t p) (dissipation c u t) := by
  have he : total*(1-ratio) = B2.aE := Interpolation.density_share
  have hq : total*ratio = B2.aQ := Interpolation.pv_share
  have h : total*Comparison.projectedLoss c u ratio t = dissipation c u t := by
    unfold Comparison.projectedLoss dissipation
    rw [← he, ← hq]
    ring
  rw [← h]
  exact (Comparison.loss_series hu ht ratio).mul_left _

lemma dissipation_ratio (hc : B2.At c c.G) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    816/100 ≤ modeNL c ratio (spectrum j (wave c m)) (wave c m)^2 := by
  obtain ⟨_,_,h₄,_,hmin,_⟩ := drive_lattice
  have hl := drive_modal_floor c hc j m hj hm
  have hs : 816 ≤ (modeNL c ratio (spectrum j (wave c m)) (wave c m) / √(c.α*c.D))^2 := by
    refine h₄.1.le.trans ((hmin.2 ?_).trans (hl.2.1.trans hl.2.2))
    exact ⟨m-1,by simp only [Nat.sub_add_cancel hm,hl.1]⟩
  obtain ⟨hD,_,hα,_⟩ := Interpolation.parameters hc
  have he : c.α*c.D = 1/100 := by rw [hD,hα]; norm_num
  rw [div_pow,he,Real.sq_sqrt (by norm_num),le_div_iff₀ (by norm_num)] at hs
  linarith only [hs]

lemma pv_floor (hu : Test c u) (ht : 0 ≤ t) :
    9/10*(B2.aE:ℝ)*c.D*normSq c (SkewFlux.q c u) t ≤ dissipation c u t := by
  have hq : HasSum (fun z => ‖SkewFlux.coeff c (SkewFlux.q c u) t z‖^2)
      (normSq c (SkewFlux.q c u) t) := by
    have h := fluct_regular hu.q.cont c
    have h0 := fluct_base c hu.wq ht
    unfold SkewFlux.q
    simp_rw [SpectralFlux.coeff_mode h h0 c ht]
    exact regular_norm_sum h h0 c ht
  apply hasSum_le _ (hq.mul_left _) (dissipated hu ht)
  intro z
  have he : total*(1-ratio) = B2.aE := Interpolation.density_share
  have hT : 0 < total := Interpolation.total_pos
  have hr : ratio ∈ Ioo (0:ℝ) 1 := Interpolation.ratio_range
  have hr₀ := hr.1
  have hr₁ := sub_pos.mpr hr.2
  let s := SkewFlux.eigenvalue c z
  have hs : 9 ≤ s := le_trans (by nlinarith [pi_gt_three] : (9:ℝ) ≤ π^2)
    (Near.spectral_pi (Nat.succ_pos z.2) (SkewFlux.waveNumber c z.1))
  have hs' : 0 < s := by linarith
  have hd := c.diff_pos
  have ha := c.coupling_nonneg
  have hb : 9/10*(1-ratio) ≤ ((1-ratio)/(1+s)+ratio)*s := by
    have hx : 9/10 ≤ s/(1+s) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    refine (mul_le_mul_of_nonneg_right hx hr₁.le).trans ?_
    rw [add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  let q := SkewFlux.coeff c (SkewFlux.q c u) t z
  let w := SkewFlux.coeff c (Lifted.w c u) t z
  change 9/10*(B2.aE:ℝ)*c.D*‖q‖^2 ≤ total*Dome.diagonal c ratio s q w
  rw [← he, Dome.diagonal]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (show 0 ≤ (1-ratio)*(c.α+c.D*s^2/(1+s))*‖w‖^2 by positivity)) hT.le)
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ total*c.D*‖q‖^2 by positivity)]

end DriveEstimates
end Transport.Proofs
end
