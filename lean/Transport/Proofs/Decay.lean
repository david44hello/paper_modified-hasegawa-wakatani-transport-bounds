/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Weighted
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
namespace Transport

namespace Proofs

variable {c : Params} {t : ℝ} {f g h : Field} {u : Fields} {wall : Wall}

private lemma flux_young {X Y F : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : |F| ≤ 2/(5*π^2)*(√X*√Y)) : 5*π^2 * |F| ≤ X+Y := by
  have hs := sq_nonneg (√X-√Y)
  rw [sub_sq,Real.sq_sqrt hX,Real.sq_sqrt hY] at hs
  have hp := Real.pi_pos
  field_simp at h
  linarith only [h,hs]

theorem energy_coercive (hu : Solution c u wall) (ht : 0 ≤ t) :
    2*π^2 * energy c u t ≤ gradSq c u.n t + normSq c u.ζ t := by
  have hn := poincare hu.density_smooth hu.zeroN c ht
  have hφ : π^2 * gradSq c u.φ t ≤ normSq c u.ζ t :=
    poincare_lap hu.potential_smooth hu.zeroφ hu.periodicφ ht
  unfold energy
  linarith only [hn,hφ]

private lemma decay_rate (hu : Solution c u wall) (he : c.μ = c.D)
    (hG : c.G < 4*π^2*c.D) (ht : 0 < t) :
    rate c u 1 t + (2*c.D*π^2/5)*energy c u t ≤ 0 := by
  have hd := c.diff_pos
  have hf := flux_young (gradSq_nonneg c u.n t) (normSq_nonneg c u.ζ t)
    (flux_pointwise hu ht.le)
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (flux c u t)) c.drop_pos.le
  have h2 := mul_le_mul_of_nonneg_right hG.le (abs_nonneg (flux c u t))
  have h3 := mul_le_mul_of_nonneg_left hf hd.le
  have h4 := mul_le_mul_of_nonneg_left (energy_coercive hu ht.le) hd.le
  unfold rate work
  rw [he]
  linarith only [h1,h2,h3,h4,dissipation_nonneg hu ht]

theorem exponential_of_rate {F H : ℝ → ℝ} {γ : ℝ}
    (hc : ContinuousOn F (Ici 0)) (hd : ∀ t > 0, HasDerivAt F (H t) t)
    (hr : ∀ t > 0, H t + γ * F t ≤ 0) :
    ∀ t ≥ 0, F t ≤ F 0 * Real.exp (-γ*t) := by
  let W (t : ℝ) := F t * Real.exp (γ*t)
  let W' (t : ℝ) := (H t + γ * F t) * Real.exp (γ*t)
  have hW : ContinuousOn W (Ici 0) := hc.mul (by fun_prop)
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt W (W' t) t := by
    convert! (hd _ ht).mul (((hasDerivAt_id' t).const_mul γ).exp) using 1
    unfold W'
    ring
  have hmono : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') (convex_Ici _) hW
    · rw [interior_Ici]
      exact fun s hs => (hD s hs).hasDerivWithinAt
    · rw [interior_Ici]
      exact fun s hs => mul_nonpos_of_nonpos_of_nonneg (hr s hs) (Real.exp_pos _).le
  intro t ht
  have h := hmono (show 0 ∈ Ici (0:ℝ) from le_rfl) ht ht
  simp only [W,mul_zero,Real.exp_zero,mul_one] at h
  rwa [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]

theorem energy_exp (hu : Solution c u wall) (he : c.μ = c.D) (hG : c.G < 4*π^2*c.D) :
    ∀ t ≥ 0, energy c u t ≤ energy c u 0 * Real.exp (-(2*c.D*π^2/5)*t) := by
  apply exponential_of_rate (H := rate c u 1) (energy_cont hu) _ (fun t ht => decay_rate hu he hG ht)
  intro t ht
  have hd := weighted_deriv hu 1 ht
  rwa [show weighted c u 1 = energy c u by funext t; simp [weighted, energy]] at hd

theorem energy_nu_limit (hu : Solution c u wall) (he : c.μ = c.D)
    (hG : c.G < 4*π^2*c.D) :
    Tendsto (c.nu (avg (flux c u))) atTop (𝓝 1) := by
  have hd := c.diff_pos
  have hp := Real.pi_pos
  obtain ⟨E,_,hE⟩ := energy_data hu 1 zero_lt_one le_rfl
  have hcut (T : ℝ) (hT : 0 < T) :
      |avg (flux c u) T| ≤ (E/T)/(c.D*π^2) := by
    obtain ⟨v,z,_,_,hf,hl⟩ := hE T hT
    simp only [he, ↓reduceIte, one_pow,mul_one,one_mul,add_zero] at hl
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (avg (flux c u) T)) c.drop_pos.le
    have h₂ := mul_le_mul_of_nonneg_right hG.le (abs_nonneg (avg (flux c u) T))
    field_simp at hf
    have h₃ := mul_le_mul_of_nonneg_left hf hd.le
    have h₄ := mul_nonneg hd.le (sq_nonneg (v-z))
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₁,h₂,h₃,h₄,hl]
  have hF : Tendsto (avg (flux c u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h := (tendsto_const_nhds (x := E)).div_atTop tendsto_id
    have h' := h.div_const (c.D*π^2)
    rw [zero_div] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (Eventually.of_forall fun _ => abs_nonneg _) ((eventually_gt_atTop 0).mono hcut)
  have h := (hF.div_const (c.D*c.G)).const_add 1
  simpa only [zero_div,add_zero] using! h

theorem decay_energy (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (_ha : 0 < c.α) (hG : c.G < 4*π^2*c.D) : Decay c u := by
  have hd := c.diff_pos
  exact ⟨⟨energy c u 0, 2*c.D*π^2/5,energy_nonneg _ _ _,by positivity,energy_exp hu he hG⟩,
    energy_nu_limit hu he hG⟩

end Proofs
end Transport
