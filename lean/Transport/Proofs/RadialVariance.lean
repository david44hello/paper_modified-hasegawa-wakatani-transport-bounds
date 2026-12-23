/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialExcursion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
namespace Radial
open Master Clip Channel

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

theorem variance_exp {B : ℝ} (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (hp : Weight.Admissible p) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂interval, p x ∈ Icc 0 B) (ht : 0 ≤ t) :
    variance c u p t ≤ c.G^2/4 + (c.G^2/4 + 4*B*normSq c (u.pv c) 0) *
      Real.exp (-(damping c/2)*t) := by
  let l := Real.exp (-(damping c/2)*t)
  have hl : 0 < l := Real.exp_pos _
  have hle : l ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by have := damping_pos c; positivity)) ht)
  let J := fun ε : ℝ => (1+l)*(c.G/2+ε)^2 +
      (1+1/l)*B*(2*normSq c (u.pv c) 0*Real.exp (-(damping c)*t) + 4*ε^2)
  have hJ : Continuous J := by
    have hj : Continuous (fun ε : ℝ => (1+l)*(c.G/2+ε)^2) := by fun_prop
    exact hj.add (continuous_const.mul (continuous_const.add (by fun_prop)))
  have h0 : variance c u p t ≤ J 0 := by
    apply ge_of_tendsto (show Tendsto J (𝓝[>] 0) (𝓝 (J 0)) from hJ.continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin] with ε hε using variance_eps hu he hp hB hb hl hε ht
  apply h0.trans
  have heq : Real.exp (-(damping c)*t) = l^2 := by
    unfold l; rw [sq,← Real.exp_add]; congr 1; ring
  have hn := normSq_nonneg c (u.pv c) 0
  change J 0 ≤ c.G^2/4 + (c.G^2/4 + 4*B*normSq c (u.pv c) 0)*l
  unfold J
  rw [heq]
  have hk : (1+1/l)*B*(2*normSq c (u.pv c) 0*l^2) =
      (1+l)*B*(2*normSq c (u.pv c) 0*l) := by field_simp; ring
  simp only [add_zero, zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,hk]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 2*B*normSq c (u.pv c) 0*l by positivity)]

private lemma exp_average {T a : ℝ} (ha : 0 < a) (hT : 0 < T) :
    avg (fun t => Real.exp (-a*t)) T ≤ (1/a)/T := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (-a*t)/(-a)) (Real.exp (-a*t)) t := by
    convert! (((hasDerivAt_id' t).const_mul (-a)).exp.div_const (-a)) using 1
    field_simp
  have hi : Continuous (fun t => Real.exp (-a*t)) := by fun_prop
  rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (by fun_prop) (fun t _ => hd t) (hi.intervalIntegrable _ _)]
  simp only [mul_zero,Real.exp_zero,div_neg]
  exact div_le_div_of_nonneg_right (by linarith only [div_pos (Real.exp_pos (-a*T)) ha]) hT.le

theorem variance_time (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (hp : Weight.Admissible p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T > 0, avg (variance c u p) T ≤ c.G^2/4 + K/T := by
  obtain ⟨B,hB,hb⟩ := upper_bound hp
  let K := c.G^2/4 + 4*B*normSq c (u.pv c) 0
  let a := damping c/2
  have ha : 0 < a := half_pos (damping_pos c)
  have hK : 0 ≤ K := by
    have hn := normSq_nonneg c (u.pv c) 0
    unfold K; positivity
  refine ⟨K*(1/a),by positivity,fun T hT => ?_⟩
  have hexp : ContinuousOn (fun t => Real.exp (-a*t)) (Ici 0) := by fun_prop
  have hbnd : ContinuousOn (fun t => c.G^2/4 + K * Real.exp (-a*t)) (Ici 0) :=
    continuousOn_const.add (hexp.const_mul K)
  have hv := avg_mono (continuous_variance hu hp) hbnd (fun t ht => Radial.variance_exp hu he hp hB hb ht.le) hT
  rw [avg_add continuousOn_const (hexp.const_mul K) hT, avg_const _ hT,avg_mul] at hv
  exact hv.trans (add_le_add le_rfl (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (exp_average ha hT) hK))

end Radial

theorem weighted_variance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (p : ℝ → ℝ) (hp : Weight.Admissible p) :
    let q := fluct c (u.ζ-u.n)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0, avg (mean c (radialWeight p (q*q))) T ≤ c.G^2/4 + C/T := by
  exact Radial.variance_time hu he hp

end Transport.Proofs
