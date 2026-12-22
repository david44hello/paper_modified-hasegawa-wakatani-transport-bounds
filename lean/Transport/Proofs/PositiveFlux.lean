/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SmoothModal
public import Transport.Defs.SkewFlux
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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
namespace SpectralFlux
open SkewFlux
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

open Channel Master FourierForm

def yPair (c : Params) (f g : Field) (t : ℝ) (m : ℤ) :=
  ∫ x in (0:ℝ)..1, realPair (yCoef c f t m x) (yCoef c g t m x)

lemma polar (v w : ℂ) :
    (‖v+w‖^2 - ‖v‖^2 - ‖w‖^2)/2 = realPair v w := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,realPair]
  ring

lemma moment_pair (hf : smooth f) (hg : smooth g) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    (moment c (f+g) t m - moment c f t m - moment c g t m)/2 = yPair c f g t m := by
  have hi {h : Field} (hh : smooth h) : IntervalIntegrable (fun x => ‖yCoef c h t m x‖^2)
      volume 0 1 := ((y_cont hh c ht m).norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  unfold moment mass yPair
  rw [← intervalIntegral.integral_sub (hi (hf.add hg)) (hi hf),
    ← intervalIntegral.integral_sub ((hi (hf.add hg)).sub (hi hf)) (hi hg),
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  have he : yCoef c (f+g) t m x = yCoef c f t m x + 1*yCoef c g t m x :=
    coeff_linear c.period_pos
      (Complex.continuous_ofReal.comp (hf.around ht (Ioo_subset_Icc_self hx))).continuousOn
      (Complex.continuous_ofReal.comp (hg.around ht (Ioo_subset_Icc_self hx))).continuousOn
      1 (by intros; simp) m
  dsimp only
  rw [he,one_mul,polar]

lemma y_sum (hf : smooth f) (hg : smooth g) (c : Params) (ht : 0 ≤ t) :
    HasSum (yPair c f g t) (mean c (f*g) t) := by
  have h := (((moments_exact (hf.add hg) c ht).sub (moments_exact hf c ht)).sub
    (moments_exact hg c ht)).div_const 2
  have he : (normSq c (f+g) t - normSq c f t - normSq c g t)/2 = mean c (f*g) t := by
    unfold normSq
    rw [add_mul,mul_add,mul_add,mean_add ((hf.mul hf).add (hf.mul hg))
      ((hg.mul hf).add (hg.mul hg)) c ht,mean_add (hf.mul hf) (hf.mul hg) c ht,
      mean_add (hg.mul hf) (hg.mul hg) c ht,mul_comm g f]
    ring
  rw [he] at h
  exact h.congr_fun (fun m => (moment_pair hf hg c ht m).symm)

lemma y_pair_neg (c : Params) (f g : Field) (t : ℝ) (m : ℤ) :
    yPair c f g t (-m) = yPair c f g t m := by
  simp only [yPair,conjugate_y,pair_conj]

lemma no_zonal (hu : Test c u) (ht : 0 ≤ t) :
    yPair c u.n (dy u.φ) t 0 = 0 := by
  refine Eq.trans (b := ∫ _ in (0:ℝ)..1, (0:ℝ)) ?_ (by simp)
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  simp [y_dy_zero hu.p hu.pp ht (Ioo_subset_Icc_self hx),realPair]

lemma modal_pair (hu : Test c u) (ht : 0 ≤ t) (m : ℕ) :
    -yPair c u.n (dy u.φ) t ((m:ℤ)+1) = modalFlux c u t m := by
  let l := (m:ℤ)+1
  let H (x : ℝ) := conj (yCoef c u.n t l x) *
    (-Complex.I * ↑(waveNumber c l) * yCoef c u.φ t l x)
  have hc : ContinuousOn H (Icc 0 1) :=
    (Complex.continuous_conj.comp_continuousOn (y_cont hu.n c ht l)).mul
      ((y_cont hu.p c ht l).const_mul _)
  have hi : IntegrableOn H (Ioc 0 1) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : (∫ x in (0:ℝ)..1, H x).re = ∫ x in (0:ℝ)..1, (H x).re := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact (integral_re hi).symm
  change -yPair c u.n (dy u.φ) t l = (∫ x in (0:ℝ)..1, H x).re
  rw [he,yPair,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  dsimp only [H]
  rw [y_dy hu.p hu.pp ht (Ioo_subset_Icc_self hx) (by unfold l; omega : l ≠ 0)]
  simp [realPair,waveNumber,signedWave]

end SpectralFlux
open SpectralFlux

theorem positive_modal_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun m : ℕ => 2*SkewFlux.modalFlux c u t m) (flux c u t) := by
  have hs := Master.test_of_spatial hu
  rw [flux,mean_neg]
  have h := Channel.pair_series (y_sum hs.n hs.p.dy c ht).neg
  simp only [no_zonal hs ht,neg_zero,sub_zero] at h
  refine h.congr_fun fun m => ?_
  rw [y_pair_neg,modal_pair hs ht m,two_mul]

end Transport.Proofs
end
