/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Lyapunov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport.Proofs
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

private theorem weighted_rate_bound (hu : Solution c u .stressFree) (ht : 0 < t)
    {ε ρ : ℝ} (he : 0 < ε) (hr : ρ ∈ Ico (0:ℝ) 1)
    (h : allModes c (fun s k =>
      ε^2*c.G^2*k^2 + c.α^2*(1+ε)^2 ≤ ρ^2*(4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α)))) :
    rate c u (√ε) t ≤ -(1-ρ)*(c.D*ε*gradSq c u.n t + c.μ*normSq c u.ζ t) := by
  obtain ⟨B,hB,hs⟩ := mode_gradient hu.density_smooth hu.zeroN hu.periodicN ht.le
  have hz := mode_norm hu.potential_smooth.lap (wall_base (zeta_wall hu) ht.le) c ht.le
  have htr := sum_transfer hu ht (√ε)
  rw [Real.sq_sqrt he.le] at htr
  have hi := ((sum_injection hu ht.le).mul_left (ε*c.G)).add htr
  have hd := ((hs.mul_left (c.D*ε)).add (hz.mul_left c.μ)).mul_left ρ
  have hle := hasSum_le (mode_bound_small hu ht he hr h) hi hd
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB
    (mul_nonneg c.diff_pos.le he.le)) hr.1
  unfold rate
  rw [Real.sq_sqrt he.le]
  change ε*c.G*flux c u t + work c u (√ε) t ≤ ρ*(c.D*ε*B+c.μ*normSq c u.ζ t) at hle
  linarith only [hle,hl]

private theorem weighted_coercive (hu : Solution c u .stressFree) (ht : 0 ≤ t)
    {ε : ℝ} (he : 0 < ε) :
    2 * min c.D c.μ * π^2 * weighted c u (√ε) t ≤
      c.D*ε*gradSq c u.n t + c.μ*normSq c u.ζ t := by
  have hd := c.diff_pos
  have hμ := c.visc_pos
  have hn := poincare hu.density_smooth hu.zeroN c ht
  have hp : π^2 * gradSq c u.φ t ≤ normSq c u.ζ t :=
    poincare_lap hu.potential_smooth hu.zeroφ hu.periodicφ ht
  have h1 := mul_le_mul (min_le_left c.D c.μ) hn
    (mul_nonneg (sq_nonneg _) (normSq_nonneg _ _ _)) hd.le
  have h2 := mul_le_mul (min_le_right c.D c.μ) hp
    (mul_nonneg (sq_nonneg _) (gradSq_nonneg _ _ _)) hμ.le
  rw [weighted,Real.sq_sqrt he.le]
  linarith only [mul_le_mul_of_nonneg_left h1 he.le,h2]

theorem decay_weighted (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ε : ℝ) (hε : 0 < ε) (hs : smallTest c ε) : Decay c u := by
  obtain ⟨ρ,hρ,h⟩ := small_margin c ε hε hs
  have hd := c.diff_pos
  have hμ := c.visc_pos
  have hr := sub_pos.mpr hρ.2
  refine decay_of_lyapunov hu (H := rate c u (√ε)) (a := min ε 1)
    (γ := (1-ρ)*(2*min c.D c.μ*π^2))
    (by positivity) (by positivity) (weighted_cont hu (√ε)) ?_
    (fun _ ht => weighted_deriv hu _ ht) ?_
  · intro t _
    rw [energy,weighted,Real.sq_sqrt hε.le]
    linarith only [mul_le_mul_of_nonneg_right (min_le_left ε 1) (normSq_nonneg c u.n t),
      mul_le_mul_of_nonneg_right (min_le_right ε 1) (gradSq_nonneg c u.φ t)]
  · intro t ht
    linarith only [weighted_rate_bound hu ht hε hρ h,
      mul_le_mul_of_nonneg_left (weighted_coercive hu ht.le hε) hr.le]

end Transport.Proofs
