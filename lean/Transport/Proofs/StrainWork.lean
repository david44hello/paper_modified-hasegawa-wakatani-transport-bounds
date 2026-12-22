/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallSharp
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs.Layers

variable {δ t T : ℝ} {c : Params} {u : Fields}

private lemma avg_geom {X Y : ℝ → ℝ} (hx : ContinuousOn X (Ici 0)) (hy : ContinuousOn Y (Ici 0))
    (hx0 : ∀ t, 0 ≤ X t) (hy0 : ∀ t, 0 ≤ Y t) (hT : 0 < T) :
    avg (fun t => √(X t)*√(Y t)) T ≤ √(avg X T)*√(avg Y T) := by
  let B := fun t => √(X t)*√(Y t)
  have hB : ContinuousOn B (Ici 0) := hx.sqrt.mul hy.sqrt
  have h (a : ℝ) : 0 ≤ avg X T*(a*a)+(2*avg B T)*a+avg Y T := by
    have hq : 0 ≤ avg (fun t => (a*a)*X t + (2*a)*B t + Y t) T := by
      refine avg_nonneg (fun t => ?_) hT
      have hs := sq_nonneg (a*√(X t)+√(Y t))
      rw [add_sq,mul_pow,Real.sq_sqrt (hx0 _),Real.sq_sqrt (hy0 _)] at hs
      unfold B
      linarith only [hs]
    rw [avg_add (F := fun t => (a*a)*X t + (2*a)*B t)
      ((hx.const_mul (a*a)).add (hB.const_mul (2*a))) hy hT,
      avg_add (hx.const_mul _) (hB.const_mul _) hT,avg_mul,avg_mul] at hq
    linarith only [hq]
  have hd := discrim_le_zero h
  unfold discrim at hd
  rw [← Real.sqrt_mul (avg_nonneg hx0 hT)]
  apply Real.le_sqrt_of_sq_le
  change avg B T ^ 2 ≤ _
  linarith only [hd]

theorem strain_cont (hu : Solution c u .stressFree) : ContinuousOn (strain c u) (Ici 0) :=
  ((fluct_norm_cont hu.potential_smooth.lap c).sqrt.mul
    (grad_cont hu.potential_smooth.lap c).sqrt).const_mul _

theorem avg_strain (hu : Solution c u .stressFree) (hT : 0 < T) :
    avg (strain c u) T ≤ 2/(3*π)*√(avg (normSq c (fluct c u.ζ)) T)*√(avg (gradSq c u.ζ) T) := by
  unfold strain
  rw [avg_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (avg_geom (fluct_norm_cont hu.potential_smooth.lap c)
    (grad_cont hu.potential_smooth.lap c) (normSq_nonneg _ _) (gradSq_nonneg _ _) hT)
    (by positivity)

private theorem work_pointwise (hu : Solution c u .stressFree) (h : layer δ)
    (ht : 0 ≤ t) (k : ℝ) :
    2*k*wallWork c u δ t ≤ (k^2*(4*c.G^2*δ^3/15))*strain c u t + radialCost c u δ t := by
  have hd := h.1
  have hp := weighted_spatial hu h ht (-(c.G/δ)*k)
  have hb := mul_le_mul_of_nonneg_left (cap_speed_bound hu h ht)
    (sq_nonneg (-(c.G/δ)*k))
  have he : (-(c.G/δ)*k)^2*((4*δ^5/15)*strain c u t) =
      k^2*(4*c.G^2*δ^3/15)*strain c u t := by field_simp
  rw [he] at hb
  unfold wallWork
  linarith only [hp,hb]

theorem strain_work {c : Params} {u : Fields} (hu : Solution c u .stressFree)
    {δ T : ℝ} (h : layer δ) (hT : 0 < T) :
    15 * (avg (wallWork c u δ) T)^2 ≤
      4 * c.G^2 * δ^3 *
        (2/(3*Real.pi) * Real.sqrt (avg (normSq c (fluct c u.ζ)) T)
          * Real.sqrt (avg (gradSq c u.ζ) T)) * avg (radialCost c u δ) T := by
  let X := 2/(3*π)*√(avg (normSq c (fluct c u.ζ)) T)*√(avg (gradSq c u.ζ) T)
  have hd := h.1
  have hs (k : ℝ) :
      2*k*avg (wallWork c u δ) T ≤ k^2*(4*c.G^2*δ^3/15)*X + avg (radialCost c u δ) T := by
    let a := k^2*(4*c.G^2*δ^3/15)
    have ha := (strain_cont hu).const_mul a
    have hq := avg_mono ((work_continuous hu h).const_mul (2*k)) (ha.add (cost_continuous hu h))
      (fun _ ht => work_pointwise hu h ht.le k) hT
    change avg (fun t => 2*k*wallWork c u δ t) T ≤
      avg (fun t => a*strain c u t + radialCost c u δ t) T at hq
    rw [avg_mul,avg_add ha (cost_continuous hu h) hT,avg_mul] at hq
    exact hq.trans (add_le_add (mul_le_mul_of_nonneg_left (avg_strain hu hT)
      (by unfold a; positivity)) le_rfl)
  have hpoly (k : ℝ) : 0 ≤ (4*c.G^2*δ^3/15*X)*(k*k) +
      (-2*avg (wallWork c u δ) T)*k + avg (radialCost c u δ) T := by
    linarith only [hs k]
  have hc := discrim_le_zero hpoly
  unfold discrim X at hc
  linarith only [hc]

end Transport.Proofs.Layers
