/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RealReconstruction
public import Transport.Proofs.SkewFlux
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
namespace Shared
open SkewFlux SharedSpectrum Master
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

open SpectralFlux Channel
variable {b : ℝ → ℝ}

lemma offset_coeff (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1)
    (hm : m ≠ 0) (c : Params) (b : ℝ → ℝ) :
    yCoeff c (Lifted.shifted f b) t m x = yCoeff c f t m x := by
  have hz : fourierCoeffOn c.period_pos (fun _ => (1:ℂ)) m = 0 := by
    simpa only [fourier_zero,ite_eq_right hm] using character_coefficient c 0 m
  have he := coeff_linear c.period_pos
    (F := fun y => (f t x y:ℂ)) (G := fun _ => (1:ℂ))
    (H := fun y => (Lifted.shifted f b t x y:ℂ))
    (Complex.continuous_ofReal.comp (hf.around ht hx)).continuousOn continuousOn_const
    (-(b x:ℂ)) (by intros; simp [Lifted.shifted,Lifted.radial,sub_eq_add_neg]) m
  rw [hz,mul_zero,add_zero] at he
  exact he

lemma offset_fluct (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1)
    (c : Params) (b : ℝ → ℝ) (y : ℝ) :
    fluct c (Lifted.shifted f b) t x y = fluct c f t x y := by
  simp only [fluct,zonal,Lifted.shifted,Lifted.radial,Pi.sub_apply]
  change f t x y - b x - (∫ r in (0:ℝ)..c.Ly, f t x r - b x)/c.Ly = _
  rw [intervalIntegral.integral_sub ((hf.around ht hx).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    sub_div,mul_div_cancel_left₀ _ c.period_pos.ne']
  ring

lemma lift_mode (hu : Test c u) (ht : 0 ≤ t) (b : ℝ → ℝ) (m : ℤ) :
    liftedFlux c u b t m = -yPair c u.n (dy u.φ) t m := by
  by_cases hm : m = 0
  · subst m
    rw [no_zonal hu ht]
    simp [liftedFlux,waveNumber]
  let H (x : ℝ) := conj (yCoef c u.n t m x) *
    (-Complex.I * ↑(waveNumber c m) * yCoef c u.φ t m x)
  have hc : ContinuousOn H (Icc 0 1) :=
    (Complex.continuous_conj.comp_continuousOn (y_cont hu.n c ht m)).mul
      ((y_cont hu.p c ht m).const_mul _)
  have hi : IntegrableOn H (Ioc 0 1) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : liftedFlux c u b t m = (∫ x in (0:ℝ)..1, H x).re := by
    unfold liftedFlux
    apply congrArg Complex.re
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    dsimp only
    rw [offset_coeff hu.n ht (Ioo_subset_Icc_self hx) hm c b]
    rfl
  have hr : (∫ x in (0:ℝ)..1, H x).re = ∫ x in (0:ℝ)..1, (H x).re := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact (integral_re hi).symm
  rw [he,hr,yPair,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  dsimp only [H]
  rw [y_dy hu.p hu.pp ht (Ioo_subset_Icc_self hx) hm]
  simp [realPair,waveNumber,signedWave]

end Shared
open Shared SpectralFlux

theorem real_fourier_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (b : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    let J := SharedSpectrum.liftedFlux c u b t
    (∀ x ∈ Icc (0:ℝ) 1, ∀ m : ℤ, m ≠ 0 →
      SkewFlux.yCoeff c (Lifted.shifted u.n b) t m x = SkewFlux.yCoeff c u.n t m x) ∧
    J 0 = 0 ∧ (∀ m, J (-m) = J m) ∧
    (∀ m : ℕ, J ((m:ℤ)+1) = SkewFlux.modalFlux c u t m) ∧
    HasSum J (flux c u t) ∧ HasSum (fun m : ℕ => 2*J ((m:ℤ)+1)) (flux c u t) := by
  have hs := Master.test_of_spatial hu
  have he := lift_mode hs ht b
  have hpos (m : ℕ) : SharedSpectrum.liftedFlux c u b t ((m:ℤ)+1) =
      SkewFlux.modalFlux c u t m := (he _).trans (modal_pair hs ht m)
  dsimp only
  refine ⟨fun _ hx _ hm => offset_coeff hs.n ht hx hm c b,?_,?_,hpos,?_,?_⟩
  · rw [he,no_zonal hs ht,neg_zero]
  · intro m
    rw [he,he,y_pair_neg]
  · rw [flux,mean_neg]
    exact (y_sum hs.n hs.p.dy c ht).neg.congr_fun he
  · simp_rw [hpos]
    exact positive_modal_flux c u hu t ht

theorem lifted_skew_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (b : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (∀ z, SkewFlux.symbol c z * ↑(1+SkewFlux.eigenvalue c z) =
      Complex.I * ↑(SkewFlux.waveNumber c z.1)) ∧
    flux c u t + mean c (fluct c (Lifted.shifted u.n b) * dy (fluct c u.φ)) t = 0 := by
  have hs := Master.test_of_spatial hu
  constructor
  · intro z
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (show 1+SkewFlux.eigenvalue c z ≠ 0 by have := SpectralFlux.eigen_pos c z; positivity))
  · have he : mean c (fluct c (Lifted.shifted u.n b) * dy u.φ) t =
        mean c (fluct c u.n * dy u.φ) t := by
      apply mean_congr
      intro x hx y
      simp only [Pi.mul_apply,offset_fluct hs.n ht (Ioo_subset_Icc_self hx) c b]
    rw [derivative_project,he,projected_velocity hs hs.n.cont ht,flux,mean_neg,neg_add_cancel]

end Transport.Proofs
end
