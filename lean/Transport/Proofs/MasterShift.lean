/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterModes
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Master
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

/-- The lower sideband of a sine wave changes sign upon reflection in zero. -/
def sidebands (r : ℕ) (v : ℕ → ℂ) (i : ℕ) :=
  v (i+r) + (if r ≤ i then v (i-r) else 0) - (if i+2 ≤ r then v (r-(i+2)) else 0)

private lemma cosine_character (r : ℕ) (x : ℝ) :
    (↑(Real.cos ((r:ℝ)*π*x)) : ℂ) =
      (fourier (r:ℤ) (x : AddCircle ((1:ℝ)- -1)) +
        fourier (-(r:ℤ)) (x : AddCircle ((1:ℝ)- -1)))/2 := by
  rw [fourier_coe_apply,fourier_coe_apply]
  push_cast
  rw [show 2*(π:ℂ)*Complex.I*r*x/(1- -1) = (r*π*x:ℂ)*Complex.I by ring,
    show 2*(π:ℂ)*Complex.I*(-(r:ℂ))*x/(1- -1) = -(r*π*x:ℂ)*Complex.I by ring,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  ring

private lemma reflection_shift {F : ℝ → ℂ} (hf : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 0)
    (n : ℤ) (r : ℕ) :
    reflectCoef (-1) (fun x => ↑(Real.cos ((r:ℝ)*π*x))*F x) n =
      (reflectCoef (-1) F (n+r) + reflectCoef (-1) F (n-r))/2 := by
  let T : ℝ := 1- -1
  let W (j : ℤ) (x : ℝ) := fourier (-j) (x : AddCircle T) * reflect (-1) F x
  have hi (j : ℤ) : IntervalIntegrable (W j) volume (-1) 1 :=
    (((map_continuous (fourier (-j))).comp (AddCircle.continuous_mk' T)).continuousOn.mul
      (reflect_cont hf (by simp [h0]))).intervalIntegrable_of_Icc (by norm_num)
  have he (x : ℝ) :
      fourier (-n) (x : AddCircle T) *
        reflect (-1) (fun x => ↑(Real.cos ((r:ℝ)*π*x))*F x) x =
      (W (n+r) x + W (n-r) x)/2 := by
    have hr : reflect (-1) (fun x => ↑(Real.cos ((r:ℝ)*π*x))*F x) x =
        ↑(Real.cos ((r:ℝ)*π*x)) * reflect (-1) F x := by
      unfold reflect
      split
      · dsimp only
        rw [mul_neg,Real.cos_neg]
        ring
      · rfl
    rw [hr,cosine_character]
    unfold W
    rw [show -(n+(r:ℤ)) = -n + -r by omega,show -(n-(r:ℤ)) = -n + r by omega,
      fourier_add,fourier_add]
    unfold T
    ring
  simp only [reflectCoef,fourierCoeffOn_eq_integral,Complex.real_smul,smul_eq_mul]
  change (↑(1/T):ℂ) * (∫ x in (-1:ℝ)..1, fourier (-n) (x : AddCircle T) *
      reflect (-1) (fun x => ↑(Real.cos ((r:ℝ)*π*x))*F x) x) =
    ((↑(1/T):ℂ) * (∫ x in (-1:ℝ)..1, W (n+r) x) +
      (↑(1/T):ℂ) * (∫ x in (-1:ℝ)..1, W (n-r) x))/2
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hi _) (hi _)]
  ring

lemma sine_cosine {F : ℝ → ℂ} (hf : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 0)
    (r i : ℕ) :
    sine (fun x => ↑(Real.cos ((r:ℝ)*π*x))*F x) i = sidebands r (sine F) i / 2 := by
  unfold sidebands sine
  rw [reflection_shift hf h0, show (i:ℤ)+1+r = ↑(i+r)+1 by omega]
  by_cases hr : r ≤ i
  · rw [ite_eq_left hr, ite_eq_right (by omega : ¬i+2 ≤ r),
      show (i:ℤ)+1-r = ↑(i-r)+1 by omega]
    ring
  rw [ite_eq_right hr]
  by_cases hs : i+2 ≤ r
  · rw [ite_eq_left hs, show (i:ℤ)+1-r = -(↑(r-(i+2))+1) by omega,
      reflectCoef_neg (by norm_num : (-1:ℂ)* -1 = 1) (by simp [h0])]
    ring
  rw [ite_eq_right hs, show (i:ℤ)+1-r = 0 by omega, odd_zero h0]
  ring

private lemma sideband_kernel (r i j : ℕ) (hr : 0 < r) (v : ℕ → ℂ) :
    ((if (i-j)+(j-i) = r then (1:ℂ) else 0) - (if i+j+2 = r then (1:ℂ) else 0))*v j =
    (if j = i+r then v j else 0) +
      (if j = i-r then (if r ≤ i then v j else 0) else 0) -
      (if j = r-(i+2) then (if i+2 ≤ r then v j else 0) else 0) := by
  split_ifs <;> first | omega | ring

lemma cosine_head (r : ℕ) (b : ℝ) (a : Harmonics) (N : ℕ) (v : ℕ → ℂ) (i : ℕ)
    (hr : 0 < r) (hN : i+r < N) :
    cosAction ((r,b)::a) N v i = (b:ℂ)/2 * sidebands r v i + cosAction a N v i := by
  have he (j : ℕ) :
      (cosEntry ((r,b)::a) i j:ℂ)*v j =
        (b:ℂ)/2 * ((if j = i+r then v j else 0) +
          (if j = i-r then (if r ≤ i then v j else 0) else 0) -
          (if j = r-(i+2) then (if i+2 ≤ r then v j else 0) else 0)) +
        (cosEntry a i j:ℂ)*v j := by
    rw [← sideband_kernel r i j hr v]
    simp only [cosEntry,List.map_cons,List.sum_cons]
    push_cast
    simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
    ring
  unfold cosAction
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_range,ite_eq_left hN,ite_eq_left (by omega : i-r < N),
    ite_eq_left (by omega : r-(i+2) < N),sidebands]

end Transport.Proofs.Master
