/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallInterpolation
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
namespace WallEstimate
open WallStrain Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {δ t x T : ℝ} {f g : Field} {m : ℤ}

lemma wall_sine (i : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |sin ((i:ℝ)*π*x)| ≤ (i:ℝ)*π*min x (1-x) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  have hl := hx.1
  have hr : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  apply le_min
  · exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
  · have he : |sin ((i:ℝ)*π*(1-x))| = |sin ((i:ℝ)*π*x)| := by
      rw [mul_sub, mul_one, Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [← he]
    exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))

lemma velocity_piece (k x : ℝ) (φ : ℕ → ℂ) (hk : 0 < k)
    (hx : x ∈ Icc (0:ℝ) 1) (i : ℕ) :
    ‖velocityTerm k x φ i‖ ≤ √(2*(min x (1-x))^2) *
      (√(strainTerm k i) * √(spectrum (i+1) k ^ 2 * √(spectrum (i+1) k) * ‖φ i‖^2)) := by
  have hs : 0 < spectrum (i+1) k := by unfold spectrum; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,
    Real.sq_sqrt (by unfold strainTerm; positivity), Real.sq_sqrt (by positivity)]
  simp only [velocityTerm, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    one_mul, mul_pow, sq_abs, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hw := sq_le_sq.mpr ((wall_sine (i+1) hx).trans (le_abs_self _))
  unfold strainTerm
  rw [← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (sq_nonneg k)) (sq_nonneg ‖φ i‖)]

lemma y_neg (c : Params) (f : Field) (t : ℝ) (m : ℤ) (x : ℝ) :
    SkewFlux.yCoeff c (-f) t m x = -yCoef c f t m x := by
  unfold SkewFlux.yCoeff yCoef
  simpa using fourierCoeffOn.const_mul (fun y => (f t x y:ℂ)) (-1) m c.period_pos

lemma half_eq (hu : Solution c u .stressFree) (ht : 0 ≤ t) (hm : m ≠ 0) (i : ℕ) :
    halfTerm c u t (m,i) =
      spectrum (i+1) |signedWave c m| ^ 2 * √(spectrum (i+1) |signedWave c m|) *
        ‖sine (yCoef c u.φ t m) i‖^2 := by
  simp only [halfTerm,power_eq hu ht,hm,↓reduceIte,SkewFlux.eigenvalue,
    SkewFlux.waveNumber,mode,spectrum,signedWave,sq_abs]

lemma wave_estimate (hu : Solution c u .stressFree) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (hm : m ≠ 0) :
    ‖yCoef c (dy u.φ) t m x‖^2 ≤
      2 * distance x ^ 2 * strainTermAt c u t m := by
  let k := |signedWave c m|
  let F := yCoef c u.φ t m
  let w := fun i => halfTerm c u t (m,i)
  have hk : 0 < k := abs_pos.mpr (wave_ne c hm)
  have hw (i) : 0 ≤ w i := half_nonneg _ _ _ _
  have hs : Summable w := (half_bound hu ht).1.prod_factor m
  have hn (i) : 0 ≤ strainTerm k i := by unfold strainTerm spectrum; positivity
  have hvel := root_bound (f := fun i => ‖velocityTerm k x (sine F) i‖) hn hw
    (fun _ => norm_nonneg _) (strain_elementary k hk).1.hasSum hs.hasSum
    (Real.sqrt_nonneg (2*(min x (1-x))^2)) (fun i => by
      unfold w
      rw [half_eq hu ht hm]
      exact velocity_piece k x (sine F) hk hx i)
  have hr := sine_reconstruct (y_cont hu.potential_smooth c ht m)
    (y_wall c hu.zeroφ ht (by simp) m) (y_wall c hu.zeroφ ht (by simp) m)
    (sine_summable (zeta_moment hu ht hm)) hx
  have he : HasSum (velocityTerm k x (sine F)) (-Complex.I * (k:ℂ) * F x) :=
    (hr.mul_left (-Complex.I * (k:ℂ))).congr_fun (fun _ => mul_assoc _ _ _)
  have hb := (norm_tsum_le_tsum_norm hvel.1).trans hvel.2
  rw [he.tsum_eq] at hb
  have hv : ‖yCoef c (dy u.φ) t m x‖ = ‖-Complex.I * (k:ℂ) * F x‖ := by
    rw [y_dy hu.potential_smooth hu.periodicφ ht hx hm]
    simp only [k,F,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_abs,
      Complex.norm_I,one_mul,mul_one]
  rw [hv]
  have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (tsum_nonneg hn),
    Real.sq_sqrt (tsum_nonneg hw)] at h
  exact h

end WallEstimate
open WallEstimate

theorem wall_distance_sine (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |Real.sin ((n:ℝ)*π*x)| ≤ (n:ℝ)*π*WallStrain.distance x := by
  exact wall_sine n hx

theorem wall_velocity_mode (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (m : ℤ) :
    Summable (fun i => WallStrain.halfTerm c u t (m,i)) ∧
    ‖SkewFlux.yCoeff c (-dy u.φ) t m x‖^2 ≤
      2 * WallStrain.distance x ^ 2 * WallStrain.strainTermAt c u t m := by
  refine ⟨(half_bound hu ht).1.prod_factor m,?_⟩
  rw [y_neg,norm_neg]
  by_cases hm : m = 0
  · subst m
    rw [Channel.y_dy_zero hu.potential_smooth hu.periodicφ ht hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (strain_term_nn _ _ _ _)
  exact wave_estimate hu ht hx hm

end Transport.Proofs
end
