/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeightedVariance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
namespace Transport.Proofs
namespace Master

open Clip
variable {G ε t : ℝ} {c : Params} {u : Fields}

variable {P : Profile}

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
    (h : P.Valid) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ P.weight x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T > 0, avg (P.variance c u) T ≤ c.G^2/4 + K/T := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((prof_cont P).continuousOn (s := Icc (0:ℝ) 1))
  have hb : ∀ x ∈ Icc (0:ℝ) 1, P.weight x ∈ Icc 0 B := by
    intro x hx
    exact ⟨hp x hx,(le_abs_self _).trans (hB x hx)⟩
  let K := c.G^2/4 + 4*B*normSq c (u.pv c) 0
  let a := damping c/2
  have ha : 0 < a := half_pos (damping_pos c)
  have hK : 0 ≤ K := by
    have hn := normSq_nonneg c (u.pv c) 0
    have hB0 := (hp 0 ⟨le_rfl,zero_le_one⟩).trans (hb 0 ⟨le_rfl,zero_le_one⟩).2
    unfold K; positivity
  refine ⟨K*(1/a),by positivity,fun T hT => ?_⟩
  have hexp : ContinuousOn (fun t => Real.exp (-a*t)) (Ici 0) := by fun_prop
  have hbnd : ContinuousOn (fun t => c.G^2/4 + K * Real.exp (-a*t)) (Ici 0) :=
    continuousOn_const.add (hexp.const_mul K)
  have hv := avg_mono (variance_cont hu P) hbnd (fun t ht => variance_exp hu he h hb ht.le) hT
  rw [avg_add continuousOn_const (hexp.const_mul K) hT, avg_const _ hT,avg_mul] at hv
  exact hv.trans (add_le_add le_rfl (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (exp_average ha hT) hK))

end Master
open Master

theorem profile_variance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0, P.γ * avg (P.variance c u) T ≤ P.γ*c.G^2/4 + C/T := by
  have hvld := h
  obtain ⟨_,_,_,_,hγ,_,_,_,hp⟩ := hvld
  rcases hp with hz | ⟨b,hb,hp⟩
  · refine ⟨0,le_rfl,fun T _ => ?_⟩
    simp [hz]
  obtain ⟨K,hK,hv⟩ := variance_time hu he h (fun x hx => hb.le.trans (hp x hx))
  refine ⟨P.γ*K,mul_nonneg hγ hK,fun T hT => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hv T hT) hγ).trans_eq ?_
  ring

end Transport.Proofs
