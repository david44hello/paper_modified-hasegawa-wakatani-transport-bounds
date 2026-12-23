/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModeCoercive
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

theorem abs_flux_le_energy (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    |flux c u t| ≤ energy c u t := by
  have hp := hu.potential_smooth.dy
  have hh := mean_cs hu.density_smooth hp c ht
  rw [flux,mean_neg,abs_neg,energy,gradSq]
  refine le_trans (b := (normSq c u.n t + normSq c (dy u.φ) t)/2) ?_ ?_
  · apply le_of_sq_le_sq _ (div_nonneg (add_nonneg (normSq_nonneg _ _ _)
      (normSq_nonneg _ _ _)) (by norm_num))
    rw [sq_abs]
    nlinarith only [hh,sq_nonneg (normSq c u.n t - normSq c (dy u.φ) t)]
  · rw [Pi.add_apply]
    linarith only [normSq_nonneg c (dx u.φ) t]

private theorem exp_window {γ T : ℝ} (hγ : 0 < γ) (hT : 0 < T) :
    (∫ t in (0:ℝ)..T, Real.exp (-γ*t)) ≤ 1/γ := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (-γ*t)/(-γ)) (Real.exp (-γ*t)) t := by
    convert! (((hasDerivAt_id' t).const_mul (-γ)).exp.div_const (-γ)) using 1
    field_simp
  have hi : Continuous (fun t => Real.exp (-γ*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (by fun_prop) (fun t _ => hd t) (hi.intervalIntegrable _ _)]
  simp only [mul_zero,Real.exp_zero,div_neg]
  linarith only [div_pos (Real.exp_pos (-γ*T)) hγ]

theorem decay_of_exp (hu : Solution c u .stressFree) {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ)
    (he : ∀ t ≥ 0, energy c u t ≤ M * Real.exp (-γ*t)) : Decay c u := by
  refine ⟨⟨M,γ,hM,hγ,he⟩,?_⟩
  have hb (T : ℝ) (hT : 0 < T) : |avg (flux c u) T| ≤ (M*(1/γ))/T := by
    apply (avg_abs _ hT).trans
    have h := avg_mono (flux_cont hu).abs
      (show ContinuousOn (fun t => M*Real.exp (-γ*t)) (Ici 0) by fun_prop)
      (fun t ht => (abs_flux_le_energy hu ht.le).trans (he t ht.le)) hT
    apply h.trans
    unfold avg
    rw [intervalIntegral.integral_const_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_window hγ hT) hM) hT.le
  have hF : Tendsto (avg (flux c u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := M*(1/γ))).div_atTop tendsto_id)
      (Eventually.of_forall fun _ => abs_nonneg _) ((eventually_gt_atTop 0).mono hb)
  simpa only [zero_div,add_zero] using! (hF.div_const (c.D*c.G)).const_add 1

theorem decay_of_lyapunov (hu : Solution c u .stressFree) {E H : ℝ → ℝ} {a γ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hc : ContinuousOn E (Ici 0))
    (he : ∀ t ≥ 0, a*energy c u t ≤ E t)
    (hd : ∀ t > 0, HasDerivAt E (H t) t)
    (hr : ∀ t > 0, H t + γ * E t ≤ 0) : Decay c u := by
  have hp : 0 ≤ E 0 := (mul_nonneg ha.le (energy_nonneg c u 0)).trans (he 0 le_rfl)
  refine decay_of_exp hu (div_nonneg hp ha.le) hγ (fun t ht => ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀' ha]
  exact (he t ht).trans (exponential_of_rate hc hd hr t ht)

end Transport.Proofs
