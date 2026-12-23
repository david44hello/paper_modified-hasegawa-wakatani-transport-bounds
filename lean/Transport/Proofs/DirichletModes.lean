/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewFlux
public import Transport.Defs.Dirichlet
public import Transport.Proofs.OnsetWeak
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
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
namespace Shifted
open SkewFlux Dirichlet
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

open Channel Near

lemma weak_x (hf : smooth f) (c : Params) (m : ℤ) :
    Onset.WeakStep (yCoef c f 0 m) (yCoef c (dx f) 0 m) := by
  have h := y_cont hf c le_rfl m
  have hg := y_cont hf.dx c le_rfl m
  refine ⟨h,hg.integrableOn_Icc,(hg.norm.pow 2).integrableOn_Icc,?_⟩
  intro ψ ψ' hψ hψ' hd
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
  · rwa [uIcc_of_le zero_le_one]
  · rwa [uIcc_of_le zero_le_one]
  · rw [min_eq_left zero_le_one,max_eq_right zero_le_one]
    exact fun _ hx => y_dx hf c le_rfl m hx
  · rwa [min_eq_left zero_le_one,max_eq_right zero_le_one]
  · exact hg.intervalIntegrable_of_Icc zero_le_one
  · exact hψ'.intervalIntegrable_of_Icc zero_le_one

/-- Two integrations by parts use the value trace of the function and
the vanishing sine test. No trace condition on its Laplacian is needed. -/
lemma coeff_xx (hf : SmoothZero c f) (z : SkewFlux.Index) :
    coeff c (dx (dx f)) 0 z = -((frequency z.2:ℂ)^2) * coeff c f 0 z := by
  change Onset.sineCoeff (yCoef c (dx (dx f)) 0 z.1) z.2 =
    _ * Onset.sineCoeff (yCoef c f 0 z.1) z.2
  rw [sine_derivative (weak_x hf.1.dx c z.1),
    cosine_derivative (weak_x hf.1 c z.1)
      (y_wall c hf.2.2 le_rfl (by simp) _) (y_wall c hf.2.2 le_rfl (by simp) _)]
  ring

lemma coeff_y (hf : SmoothZero c f) (z : SkewFlux.Index) :
    coeff c (dy f) 0 z = Complex.I*↑(waveNumber c z.1)*coeff c f 0 z := by
  rw [SpectralFlux.coeff_mode hf.1.dy.cont (wall_base (WallZero.dy hf.2.2) le_rfl) c le_rfl,
    SpectralFlux.coeff_mode hf.1.cont (wall_base hf.2.2 le_rfl) c le_rfl,
    mode_dy hf.1 hf.2.1 le_rfl,mul_comm _ Complex.I]
  rfl

lemma coeff_yy (hf : SmoothZero c f) (z : SkewFlux.Index) :
    coeff c (dy (dy f)) 0 z = -((waveNumber c z.1:ℂ)^2)*coeff c f 0 z := by
  have hy : SmoothZero c (dy f) := ⟨hf.1.dy,PeriodicY.dy hf.2.1,WallZero.dy hf.2.2⟩
  rw [coeff_y hy,coeff_y hf,← mul_assoc,← sq,mul_pow,Complex.I_sq]
  ring

def weight (c : Params) (z : SkewFlux.Index) := 1+eigenvalue c z

lemma weight_ge (c : Params) (z : SkewFlux.Index) : 1+π^2 ≤ weight c z := by
  have hp : π^2 ≤ ((↑(z.2+1):ℝ)*π)^2 := by
    apply pow_le_pow_left₀ pi_pos.le
    apply le_mul_of_one_le_left pi_pos.le
    exact_mod_cast Nat.succ_pos z.2
  exact add_le_add_right (hp.trans (le_add_of_nonneg_right (sq_nonneg _))) _

lemma weight_pos (c : Params) (z : SkewFlux.Index) : 0 < weight c z :=
  lt_of_lt_of_le (by positivity) (weight_ge c z)

lemma weight_ne (c : Params) (z : SkewFlux.Index) : (weight c z:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (weight_pos c z).ne'

lemma coeff_shift (hf : SmoothZero c f) (z : SkewFlux.Index) :
    coeff c f 0 z - coeff c (dx (dx f)) 0 z - coeff c (dy (dy f)) 0 z =
      (weight c z:ℂ)*coeff c f 0 z := by
  rw [coeff_xx hf,coeff_yy hf]
  unfold weight eigenvalue spectrum frequency
  push_cast
  ring

end Shifted
end Transport.Proofs
end
