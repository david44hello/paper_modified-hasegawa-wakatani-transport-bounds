/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeLimit
public import Transport.Proofs.NeutralSmallLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

private lemma small_derivative (hk : π/√5 < k) :
    0 < deriv (fun x : ℝ => (π^2+x^2)^3/x) k := by
  have hp : 0 < k := lt_trans (by positivity) hk
  have h := (div_lt_iff₀ (by positivity : 0 < √(5:ℝ))).mp hk
  have hh := pow_lt_pow_left₀ h pi_pos.le (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hh
  have hd := (((hasDerivAt_id' k).pow 2).const_add (π^2) |>.pow 3).div
    (hasDerivAt_id' k) hp.ne'
  erw [hd.deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  convert div_pos (mul_pos (by positivity : 0 < (π^2+k^2)^2)
    (sub_pos.mpr hh)) (sq_pos_of_pos hp) using 1
  ring

end Comparison
open Comparison Stability Neutral

theorem dome_neutral_squares (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (s k ω : ℝ) (hs : 0 < s) (hk : 0 < k)
    (hz : Neutral.Eigen c s k (Complex.I*(ω:ℂ))) :
    ω = -(k*c.G*c.α)/(2*c.D*s^2+c.α*(1+s)) ∧
    ω^2 = c.D*c.α*(1+s+s^2/c.R) ∧
    c.G^2*k^2 = c.D*c.α*(1+s+2*s^2/c.R)^2*(1+s+s^2/c.R) := by
  obtain ⟨hG,hω⟩ := (linear_neutral c he ha s k hs hk).1 ω |>.mp hz
  have hD := c.diff_pos
  have hR : 0 < c.R := div_pos ha c.visc_pos
  refine ⟨hω, ?_, ?_⟩
  · have h := ((real_system c s k (Complex.I*(ω:ℂ))).mp
      ((linear_characteristic c he ha _ _ _).mp hz)).1
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im] at h
    rw [Params.R, he]
    field_simp
    apply mul_left_cancel₀ hs.ne'
    linarith only [h]
  · rw [hG, modeLinear, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp

theorem dome_small_order :
    StrictMonoOn (fun k : ℝ => (π^2+k^2)^3/k) (Ioi (π/√5)) ∧
    π/√5 < 2 ∧ (π^2+1)^3 < (π^2+4)^3/2 ∧
    ∀ k : ℝ, 0 < k → ∀ j : ℕ, 1 < j →
      Neutral.small (spectrum 1 k) k < Neutral.small (spectrum j k) k := by
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_, ?_, ?_, ?_⟩
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro k hk
    exact ne_of_gt (lt_trans (by positivity) (mem_Ioi.mp hk))
  · intro k hk
    exact small_derivative (interior_subset hk)
  · rw [div_lt_iff₀ (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  · have h := small_lattice (le_refl 2)
    norm_num at h
    linarith
  · intro k hk j hj
    have h := radial_strict hj k
    have hp := Near.spectral_pos le_rfl k
    unfold small
    gcongr

theorem dome_small_first (c : Params) (he : c.μ = c.D) :
    Tendsto (fun R => R/c.D * modeLinear (Neutral.atRatio c R) (π^2+1) 1)
      (𝓝[>] 0) (𝓝 (2*(1+π^2)^3)) := by
  have hf : Continuous (smallCap (1+π^2)) := by unfold smallCap; fun_prop
  have h0 : smallCap (1+π^2) 0 = 2*(1+π^2)^3 := by
    simp only [smallCap, zero_mul, zero_add, Real.sqrt_sq (by positivity : 0 ≤ 1+π^2)]
    ring
  rw [← h0]
  apply (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with R hR
  have hp : 0 < R := hR
  have hD := c.diff_pos
  have ha : 0 < (atRatio c R).α := by rw [family_alpha he hp]; positivity
  have hscale : R/c.D = (atRatio c R).α/(atRatio c R).D^2 := by
    rw [family_alpha he hp]
    change R/c.D = R*c.D/c.D^2
    field_simp
  rw [hscale, scaled_small (c := atRatio c R) he ha (by positivity) 1,
    family_ratio c hp, div_one, add_comm (π^2) 1]
  rfl

end Transport.Proofs
end
