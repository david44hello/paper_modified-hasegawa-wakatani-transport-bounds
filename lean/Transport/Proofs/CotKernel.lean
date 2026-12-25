/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Modes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs.StrainKernel

def freq (i : ℕ) : ℝ := (↑(i+1) : ℝ) * π

def coth (y : ℝ) : ℝ := (exp (-(2*y))+1)/(1-exp (-(2*y)))

def first (i : ℕ) (y : ℝ) := y / ((freq i)^2+y^2)

private lemma cot_summand {y : ℝ} (hy : 0 < y)
    (hz : (↑(y/π) : ℂ)*Complex.I ∈ Complex.integerComplement) (i : ℕ) :
    cotTerm ((↑(y/π) : ℂ)*Complex.I) i =
      (2*(π:ℂ)/Complex.I) * (↑(first i y) : ℂ) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI := Complex.I_ne_zero
  have ha : ((freq i:ℂ)^2+(y:ℂ)^2) ≠ 0 := by
    exact_mod_cast (show (freq i)^2+y^2 ≠ 0 by positivity)
  let z := (↑(y/π) : ℂ)*Complex.I
  have hprod : (z + (i+1)) * (z - (i+1)) =
      -((freq i:ℂ)^2+(y:ℂ)^2) / (π:ℂ)^2 := by
    rw [← sq_sub_sq, show z^2 = -((y:ℂ)^2 / (π:ℂ)^2) by
      unfold z; rw [mul_pow, Complex.I_sq, Complex.ofReal_div, div_pow]; ring]
    unfold freq
    push_cast
    field_simp
    ring
  rw [cotTerm_identity hz, hprod]
  unfold first
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_pow]
  field_simp
  simp [Complex.I_sq]

private lemma cot_value {y : ℝ} (hy : 0 < y) :
    (π:ℂ) * Complex.cot (π * ((↑(y/π) : ℂ)*Complex.I)) -
      1 / ((↑(y/π) : ℂ)*Complex.I) =
      (2*(π:ℂ)/Complex.I) * (↑((coth y - 1/y)/2) : ℂ) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI := Complex.I_ne_zero
  have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have he : (1:ℂ) - ↑(exp (-(2*y))) ≠ 0 := by
    exact_mod_cast (show 1 - exp (-(2*y)) ≠ 0 from
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne')
  rw [Complex.cot_eq_exp_ratio]
  have hex : 2*Complex.I*((π:ℂ) * ((↑(y/π) : ℂ)*Complex.I)) = ↑(-(2*y)) := by
    rw [Complex.ofReal_div]
    push_cast
    calc
      _ = 2*(y:ℂ)*Complex.I^2 := by field_simp
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hex, ← Complex.ofReal_exp]
  unfold coth
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  field_simp

/-- The cotangent partial fractions on the positive imaginary axis. -/
theorem first_sum {y : ℝ} (hy : 0 < y) :
    (∑' i, first i y) = (coth y - 1/y)/2 := by
  have hz : (↑(y/π) : ℂ)*Complex.I ∈ Complex.integerComplement :=
    UpperHalfPlane.coe_mem_integerComplement ⟨_, by
      show 0 < ((↑(y/π) : ℂ)*Complex.I).im
      simpa using div_pos hy Real.pi_pos⟩
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show (2*(π:ℂ)/Complex.I) ≠ 0 from
    div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero)
  rw [Complex.ofReal_tsum, ← tsum_mul_left, ← cot_value hy, cot_series_rep' hz]
  exact tsum_congr fun i => (cot_summand hy hz i).symm

end Transport.Proofs.StrainKernel
