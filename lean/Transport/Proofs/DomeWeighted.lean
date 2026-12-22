/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeBalance
public import Transport.Proofs.DecayWeighted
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

open Channel Master
variable {u : Fields}

lemma weighted_eq (c : Params) (u : Fields) (hε : 0 < ε) :
    Dome.weighted c u ε = weighted c u (√ε) := by
  funext x
  rw [Dome.weighted, weighted, Real.sq_sqrt hε.le]

lemma weighted_poincare (hu : Solution c u .stressFree) (ht : 0 ≤ t) (hε : 0 < ε) :
    2*min c.D c.μ*π^2 * Dome.weighted c u ε t ≤
      c.D*ε*gradSq c u.n t + c.μ*normSq c u.ζ t := by
  have hn := poincare hu.density_smooth hu.zeroN c ht
  have hp : π^2 * gradSq c u.φ t ≤ normSq c u.ζ t :=
    poincare_lap hu.potential_smooth hu.zeroφ hu.periodicφ ht
  have h₁ := mul_le_mul (min_le_left c.D c.μ) hn
    (mul_nonneg (sq_nonneg _) (normSq_nonneg _ _ _)) c.diff_pos.le
  have h₂ := mul_le_mul (min_le_right c.D c.μ) hp
    (mul_nonneg (sq_nonneg _) (gradSq_nonneg _ _ _)) c.visc_pos.le
  unfold Dome.weighted
  linarith only [mul_le_mul_of_nonneg_left h₁ hε.le,h₂]

end Comparison
open Comparison Channel Master
open scoped ComplexConjugate

theorem dome_weighted_balance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ε t : ℝ) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (Dome.weighted c u ε)
      (ε*c.G*flux c u t - ε*c.D*gradSq c u.n t - c.μ*normSq c u.ζ t +
        c.α*mean c ((fluct c u.φ - ε • fluct c u.n)*Lifted.w c u) t) t := by
  have hn := fluct_regular hu.density_smooth.cont c
  have hp := fluct_regular hu.potential_smooth.cont c
  have hw : Regular (Lifted.w c u) := hn.diff hp
  have he : fluct c u.φ - fluct c u.n = -Lifted.w c u := (neg_sub _ _).symm
  rw [weighted_eq c u hε]
  convert weighted_deriv hu (√ε) ht using 1
  rw [rate, work, Real.sq_sqrt hε.le,force_pair hu hu.density_smooth ht,
    force_pair hu hu.potential_smooth ht,he,mul_neg,mul_neg,mean_neg,mean_neg,sub_mul,
    smul_mul_assoc,regular_sub (hp.prod hw) ((hn.prod hw).scale _) c ht.le,mean_smul]
  ring

theorem dome_weighted_mode (c : Params) (ε s k : ℝ) (n φ : ℂ) :
    let a : ℂ := ↑(c.α*(1+ε))-Complex.I*↑(ε*c.G*k)
    ‖a‖^2 = ε^2*c.G^2*k^2+c.α^2*(1+ε)^2 ∧
    ε*c.G*(-(star n*(Complex.I*k*φ)).re) - ε*c.D*s*‖n‖^2 - c.μ*s^2*‖φ‖^2 +
      c.α*(star (φ-(ε:ℂ)*n)*(n-φ)).re =
      (star n*(a*φ)).re - ε*(c.D*s+c.α)*‖n‖^2 - (c.μ*s^2+c.α)*‖φ‖^2 := by
  intro a
  constructor <;> simp [a,Complex.sq_norm,Complex.normSq_apply] <;> ring

theorem dome_signed_pairs (c : Params) (f : Field) (t : ℝ) (m : ℤ) (i : ℕ) :
    SkewFlux.coeff c f t (-m,i) = star (SkewFlux.coeff c f t (m,i)) ∧
    ‖SkewFlux.coeff c f t (m,i)‖^2 + ‖SkewFlux.coeff c f t (-m,i)‖^2 =
      2*‖SkewFlux.coeff c f t (m,i)‖^2 := by
  have h : SkewFlux.coeff c f t (-m,i) = conj (SkewFlux.coeff c f t (m,i)) := by
    change Onset.sineCoeff (yCoef c f t (-m)) i = conj (Onset.sineCoeff (yCoef c f t m) i)
    simp only [Onset.sineCoeff,intervalIntegral.integral_of_le zero_le_one,← integral_conj,
      map_mul, Complex.conj_ofReal, FourierForm.conjugate_y c f t m]
  exact ⟨h,by rw [h,Complex.norm_conj,two_mul]⟩

theorem dome_weighted_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ε : ℝ) (hε : 0 < ε) (hs : smallTest c ε) :
    ∃ ρ ∈ Ico (0:ℝ) 1, ∀ t > 0, deriv (Dome.weighted c u ε) t ≤
      -2*min c.D c.μ*π^2*(1-ρ)*Dome.weighted c u ε t := by
  obtain ⟨ρ,hρ,h⟩ := small_margin c ε hε hs
  refine ⟨ρ,hρ, fun t ht => ?_⟩
  have hp := weighted_poincare hu ht.le hε
  have htr := sum_transfer hu ht (√ε)
  rw [Real.sq_sqrt hε.le] at htr
  have hi := ((sum_injection hu ht.le).mul_left (ε*c.G)).add htr
  have hn := FourierForm.gradient_exact hu.density_smooth hu.zeroN hu.periodicN ht.le
  have hz := mode_norm hu.potential_smooth.lap (wall_base (zeta_wall hu) ht.le) c ht.le
  have hd := ((hn.mul_left (c.D*ε)).add (hz.mul_left c.μ)).mul_left ρ
  have hle := hasSum_le (mode_bound_small hu ht hε hρ h) hi hd
  have hproj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (grad_project hu.density_smooth c ht.le) (mul_nonneg c.diff_pos.le hε.le)) hρ.1
  change ε*c.G*flux c u t + work c u (√ε) t ≤
    ρ*(c.D*ε*projectedGrad c u.n t+c.μ*normSq c u.ζ t) at hle
  rw [weighted_eq c u hε] at hp ⊢
  rw [(weighted_deriv hu (√ε) ht).deriv, rate, Real.sq_sqrt hε.le]
  linarith only [hle,hproj,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hρ.2.le)]

end Transport.Proofs
end
