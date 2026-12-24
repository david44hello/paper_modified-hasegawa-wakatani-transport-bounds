/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionErrors
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp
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

lemma exp_window {X : ℝ → ℝ} {K a T : ℝ} (hc : ContinuousOn X (Ici 0))
    (h : ∀ t ≥ 0, X t ≤ K * Real.exp (-a*t)) (ha : 0 < a) (hk : 0 ≤ K) (hT : 0 < T) :
    avg X T ≤ K/(a*T) := by
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hb : (∫ x in (0:ℝ)..T, Real.exp (-a*x)) ≤ 1/a := by
    rw [intervalIntegral.integral_of_le hT.le,← exp_integral ha]
    exact setIntegral_mono_set hi (Eventually.of_forall fun x => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx => hx.1)
  have h1 := avg_mono hc (show ContinuousOn (fun x => K*Real.exp (-a*x)) (Ici 0)
    by fun_prop) (fun x hx => h x hx.le) hT
  rw [avg_mul,avg] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb hT.le) hk).trans_eq ?_)
  ring

end Truncation
open Truncation

theorem excursion_averages (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (p : ℝ → ℝ) (hp : Weight.Admissible p) :
    let a := c.D*π^2
    let q := fluct c (u.pv c)
    let v := fluct c (Excursions.clipped c u)
    let w := fluct c (Excursions.residual c u)
    let B := mean c (radialWeight p (w*w))
    let J := mean c (radialWeight p (v*w))
    ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), p x ≤ M) ∧
      let K := 2*M*Excursions.stored c u 0
      ∀ T > 0, avg B T ≤ K/(2*a*T) ∧
        2*avg (fun t => |J t|) T ≤ c.G*√K/(a*T) ∧
        avg (mean c (radialWeight p (q*q))) T ≤ c.G^2/4 + (c.G*√K+K/2)/(a*T) := by
  intro a q v w B J
  obtain ⟨M,hM,hm,h⟩ := excursion_errors c u hu he p hp
  refine ⟨M,hM,hm,?_⟩
  intro K T hT
  have ha : 0 < a := mul_pos c.diff_pos (sq_pos_of_pos Real.pi_pos)
  have hk : 0 ≤ K := mul_nonneg (by positivity) (cost_nonneg c u 0)
  have hv : Regular v := (Truncation.regular hu).project c
  have hw : Regular w := (residual_reg hu).project c
  have hq : Regular q := fluct_regular (pv_smooth hu).cont c
  have hb : ContinuousOn B (Ici 0) := Radial.time_cont hp (hw.prod hw) c
  have hj : ContinuousOn J (Ici 0) := Radial.time_cont hp (hv.prod hw) c
  have hh := hj.abs.const_mul 2
  have h1 : avg B T ≤ K/(2*a*T) :=
    exp_window hb (fun t ht => (h t ht).2.2.2.1) (by positivity) hk hT
  have h2 := exp_window hh (fun t ht => (h t ht).2.2.2.2) ha
    (mul_nonneg c.drop_pos.le (sqrt_nonneg _)) hT
  rw [avg_mul] at h2
  refine ⟨h1,h2,?_⟩
  have h3 : avg (mean c (radialWeight p (q*q))) T ≤
      avg (fun t => c.G^2/4+2*|J t|+B t) T := by
    refine avg_mono (Radial.time_cont hp (hq.prod hq) c) ((continuousOn_const.add hh).add hb) ?_ hT
    intro t ht
    rw [(h t ht.le).1]
    exact add_le_add (add_le_add (clipped_variance c u hu p hp t ht.le).2.2
      (mul_le_mul_of_nonneg_left (le_abs_self (J t)) (by norm_num))) le_rfl
  rw [avg_add (F := fun t => c.G^2/4+2*|J t|) (continuousOn_const.add hh) hb hT,
    avg_add continuousOn_const hh hT,avg_mul,avg_const _ hT] at h3
  refine h3.trans ((add_le_add (add_le_add le_rfl h2) h1).trans_eq ?_)
  ring

end Transport.Proofs
end
