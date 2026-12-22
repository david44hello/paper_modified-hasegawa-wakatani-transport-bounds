/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.PositiveFlux
public import Transport.Defs.SharedSpectrum
import Mathlib.Analysis.PSeries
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

open Channel FourierForm

lemma abs_y (hf : smooth f) (hp : PeriodicY c f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    Summable (fun m => ‖yCoef c f t m x‖) := by
  have hd := (y_parseval c (hf.dy.around ht hx)).summable
  have hi := (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  apply Summable.of_norm_bounded_eventually ((hd.add (hi.mul_left ((c.Ly/(2*π))^2))).div_const 2)
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with m hm
  rw [Real.norm_of_nonneg (norm_nonneg _),y_dy hf hp ht hx hm,norm_mul,norm_mul,Complex.norm_I,
    mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hn : signedWave c m ≠ 0 := by
    unfold signedWave
    have := c.period_pos
    have h : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    positivity
  have he : (c.Ly/(2*π))^2 * (1/(m:ℝ)^2) = (1 / |signedWave c m|)^2 := by
    rw [div_pow,div_pow,sq_abs,signedWave]
    have := c.period_pos
    have h : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    field_simp
  rw [he]
  have hh := sq_nonneg (|signedWave c m| * ‖yCoef c f t m x‖ - 1 / |signedWave c m|)
  have h1 : |signedWave c m| * ‖yCoef c f t m x‖ * (1 / |signedWave c m|) =
      ‖yCoef c f t m x‖ := by
    have := abs_ne_zero.mpr hn
    field_simp
  linarith only [hh,h1]

lemma y_series (hf : smooth f) (hp : PeriodicY c f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1)
    (y : ℝ) :
    HasSum (fun m => yCoef c f t m x * fourier m (y : AddCircle c.Ly)) (↑(f t x y):ℂ) := by
  let _ : Fact (0 < c.Ly) := ⟨c.period_pos⟩
  let F := fun r => (f t x r : ℂ)
  have hper : Function.Periodic F c.Ly := fun r => congrArg Complex.ofReal (hp t ht x hx r)
  let g : C(AddCircle c.Ly,ℂ) := ⟨AddCircle.liftIoc c.Ly 0 F,
    AddCircle.liftIoc_continuous (hper 0).symm
      (Complex.continuous_ofReal.comp (hf.around ht hx)).continuousOn⟩
  have he : fourierCoeff g = fun m => yCoef c f t m x := by
    funext m
    change fourierCoeff (AddCircle.liftIoc c.Ly 0 F) m = fourierCoeffOn c.period_pos F m
    rw [fourierCoeff_liftIoc_eq]
    simp only [zero_add]
  have hv : (g : AddCircle c.Ly → ℂ) = hper.lift := by
    funext z
    obtain ⟨r,hr,rfl⟩ := AddCircle.eq_coe_Ioc z
    exact AddCircle.liftIoc_zero_coe_apply (f := F) hr
  have hs : Summable (fourierCoeff g) := by
    rw [he]
    exact summable_norm_iff.mp (abs_y hf hp ht hx)
  have h := has_pointwise_sum_fourier_series_of_summable hs (y : AddCircle c.Ly)
  rw [he,hv] at h
  exact h

lemma positive_term (c : Params) (m : ℕ) (y : ℝ) :
    fourier ((m:ℤ)+1) (y : AddCircle c.Ly) =
      Complex.exp (Complex.I*↑(wave c (m+1))*↑y) := by
  rw [fourier_coe_apply,wave]
  congr 1
  push_cast
  ring

lemma y_positive (hf : smooth f) (hp : PeriodicY c f) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    HasSum (fun m : ℕ => 2*(yCoef c f t ((m:ℤ)+1) x *
      Complex.exp (Complex.I*↑(wave c (m+1))*↑y)).re) (f t x y-zonal c f t x) := by
  have h := Channel.pair_series (Complex.hasSum_re (y_series hf hp ht hx y))
  rw [y_zero,fourier_zero,mul_one,Complex.ofReal_re,Complex.ofReal_re] at h
  refine h.congr_fun fun m => ?_
  rw [conjugate_y,fourier_neg,← map_mul,Complex.conj_re,positive_term,two_mul]

lemma mass_neg (c : Params) (f : Field) (t : ℝ) (m : ℤ) :
    SharedSpectrum.mass c f t (-m) = SharedSpectrum.mass c f t m := by
  change moment c f t (-m) = moment c f t m
  simp only [moment,Channel.mass,conjugate_y,RCLike.norm_conj]

end Shared
open Shared

theorem real_fourier_reconstruction (c : Params) (f : Field) (hf : smooth f)
    (hp : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (f t x) c.Ly)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let a := fun m => SkewFlux.yCoeff c f t m x
    a 0 = ↑(zonal c f t x) ∧ (∀ m, a (-m) = star (a m)) ∧
    Summable (fun m => ‖a m‖) ∧
    ∀ y : ℝ, HasSum (fun m : ℕ => 2*(a ((m:ℤ)+1) *
      Complex.exp (Complex.I * ↑(wave c (m+1)) * ↑y)).re)
      (f t x y - zonal c f t x) := by
  exact ⟨Channel.y_zero c f t x,fun m => FourierForm.conjugate_y c f t m x,
    abs_y hf hp ht hx,y_positive hf hp ht hx⟩

theorem real_fourier_norm (c : Params) (f : Field) (hf : smooth f)
    (t : ℝ) (ht : 0 ≤ t) :
    let E := SharedSpectrum.mass c f t
    (∀ m, E (-m) = E m) ∧ HasSum E (normSq c f t) ∧
    HasSum (fun m : ℕ => 2*E ((m:ℤ)+1))
      (normSq c f t - ∫ x in (0:ℝ)..1, (zonal c f t x)^2) := by
  have hs : HasSum (SharedSpectrum.mass c f t) (normSq c f t) := Channel.moments_exact hf c ht
  refine ⟨mass_neg c f t,hs,?_⟩
  have hh := Channel.pair_series hs
  have he : SharedSpectrum.mass c f t 0 = ∫ x in (0:ℝ)..1, (zonal c f t x)^2 := by
    change Channel.moment c f t 0 = _
    simp only [Channel.moment,Channel.mass,Channel.y_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [he] at hh
  exact hh.congr_fun fun m => by rw [mass_neg,two_mul]

end Transport.Proofs
end
