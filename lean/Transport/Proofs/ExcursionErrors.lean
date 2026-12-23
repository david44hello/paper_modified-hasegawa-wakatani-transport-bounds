/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionQuadratic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


namespace Truncation
variable {c : Params} {u : Fields} {t : ℝ} {f g : Field} {F G : ℕ → Field}

open Excursions

lemma squared_decay (hu : Solution c u .stressFree) (he : c.μ = c.D) (ht : 0 ≤ t) :
    normSq c (residual c u) t ≤ 2*stored c u 0*Real.exp (-(2*(c.D*π^2))*t) := by
  obtain ⟨ha,hb⟩ := pv_overshoot c u hu he t ht
  have hx := pow_le_pow_left₀ (sqrt_nonneg _) ha 2
  have hy := pow_le_pow_left₀ (sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt (normSq_nonneg _ _ _),mul_pow,Real.sq_sqrt (normSq_nonneg _ _ _),
    neg_mul,exp_square] at hx hy
  rw [(excursion_poincare c u hu t ht).2.2]
  unfold stored
  linarith only [hx,hy]

lemma projected_sum (hu : Solution c u .stressFree) (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    fluct c (u.pv c) t x y =
      fluct c (clipped c u) t x y + fluct c (residual c u) t x y := by
  have he : u.pv c-residual c u = clipped c u := by
    funext s r z
    exact sub_eq_of_eq_add (Truncation.split _ (u.pv c s r z) c.drop_pos).2
  rw [← he,fluct_sub_eq c (pv_smooth hu).cont (residual_reg hu) ht hx,sub_add_cancel]

lemma cross_bound {G K a A B J : ℝ} (hG : 0 < G) (hK : 0 ≤ K)
    (ha : A ≤ G^2/4) (hb : 0 ≤ B) (hh : B ≤ K*Real.exp (-(2*a)*t))
    (hj : J^2 ≤ A*B) : 2*|J| ≤ G*√K*Real.exp (-a*t) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow,mul_pow,Real.sq_sqrt hK,exp_square]
  linarith only [hj.trans (mul_le_mul ha hh hb (by positivity))]

end Truncation
open Truncation

theorem excursion_errors (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (p : ℝ → ℝ) (hp : Weight.Admissible p) :
    let a := c.D*π^2
    let q := fluct c (u.pv c)
    let v := fluct c (Excursions.clipped c u)
    let w := fluct c (Excursions.residual c u)
    let A := mean c (radialWeight p (v*v))
    let B := mean c (radialWeight p (w*w))
    let J := mean c (radialWeight p (v*w))
    ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), p x ≤ M) ∧
      let K := 2*M*Excursions.stored c u 0
      ∀ t ≥ 0, mean c (radialWeight p (q*q)) t = A t + 2*J t + B t ∧
        J t ^ 2 ≤ A t * B t ∧ 0 ≤ B t ∧
        B t ≤ K*Real.exp (-(2*a)*t) ∧ 2*|J t| ≤ c.G*√K*Real.exp (-a*t) := by
  intro a q v w A B J
  obtain ⟨M,hM,hm⟩ := Radial.upper_bound hp
  refine ⟨M,hM,hm.mono (fun _ h => h.2),?_⟩
  intro K t ht
  have hv : Regular v := (Truncation.regular hu).project c
  have hw : Regular w := (residual_reg hu).project c
  have hk : 0 ≤ K := mul_nonneg (by positivity) (cost_nonneg c u 0)
  have hj : J t ^ 2 ≤ A t * B t := weighted_cauchy hp hv hw c ht
  have hb : 0 ≤ B t := weighted_norm hp w c t
  have hh : B t ≤ K*Real.exp (-(2*a)*t) := by
    refine (Truncation.weighted_bound hp hm hw c ht).trans ?_
    have h := (projected_le c (residual_reg hu) ht).trans (squared_decay hu he ht)
    refine (mul_le_mul_of_nonneg_left h hM).trans_eq ?_
    unfold K a
    ring
  refine ⟨?_,hj,hb,hh,cross_bound c.drop_pos hk (clipped_variance c u hu p hp t ht).2.2 hb hh hj⟩
  have hq : mean c (radialWeight p (q*q)) t =
      mean c (radialWeight p ((v+w)*(v+w))) t := by
    apply mean_congr
    intro x hx y
    simp only [radialWeight,Pi.add_apply,Pi.mul_apply,q,v,w,
      Truncation.projected_sum hu ht (Ioo_subset_Icc_self hx)]
  have hi := quadratic hp hv hw c ht 1
  rw [one_smul,one_mul,mul_one,one_mul] at hi
  exact hq.trans hi

end Transport.Proofs
end
