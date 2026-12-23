/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeightNecessary
public import Transport.Proofs.NeutralThreshold
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Transport.Proofs.WeightFrequency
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
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs
open Weight

namespace Density
open Channel Radial

variable {s : Set ℝ}

open Finset Weighted

lemma thin_limit (c : Params) (ha : 0 < c.α) {u : ℝ} (hu : 0 < u) (j : ℕ) :
    Tendsto (fun k => thinPrice c (u/c.α) k j) atTop (𝓝 (1/(4*u))) := by
  let a := 1+((j:ℝ)*π)^2
  let F (x : ℝ) := (u^2*x + 1)/(4*u*(a*x+1))
  have hf : ContinuousAt F 0 := by
    unfold F
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hu.ne'])
  have ht := hf.tendsto.comp Weighted.reciprocal_frequency
  rw [show F 0 = 1/(4*u) by simp [F]] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  change F (1/k^2) = _
  have ha' : 0 < a := by unfold a; positivity
  unfold F thinPrice spectrum
  rw [div_pow,div_mul_cancel₀ _ (by positivity),mul_assoc 4 _ c.α,div_mul_cancel₀ _ ha.ne',
    ← add_assoc 1]
  change _ = (u^2+k^2)/(4*u*(a+k^2))
  field_simp

lemma thin_test (c : Params) (ha : 0 < c.α) {u : ℝ} (hu : 0 < u) (γ : ℝ) (p : ℝ → ℝ)
    (hd : ∀ m : ℕ, 1 ≤ m → Dominates p γ (thinPrice c (u/c.α) (wave c m))) :
    Dominates p γ (fun _ => 1/(4*u)) := by
  intro n v
  have ht : Tendsto (fun m => ∑ i ∈ range n,
      thinPrice c (u/c.α) (wave c m) (i+1)*‖v i‖^2) atTop
      (𝓝 (∑ i ∈ range n, 1/(4*u)*‖v i‖^2)) :=
    tendsto_finsetSum _ fun i _ =>
      ((thin_limit c ha hu (i+1)).comp (Stability.wave_tendsto c)).mul_const _
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with m hm using hd m hm n v

lemma lower_ae {p : ℝ → ℝ} (hp : Admissible p) {a γ : ℝ}
    (hd : Dominates p γ (fun _ => a)) :
    ∀ᵐ x ∂interval, a ≤ γ*p x := by
  refine ae_le_of_forall_setIntegral_le (f := fun _ => a) (g := fun x => γ*p x)
    (integrable_const _) (hp.1.const_mul γ) ?_
  intro s hs _
  have ht := (series hs).tendsto_sum_nat.const_mul a
  rw [mass_flag s hs,← integral_const_mul] at ht
  simp only [mul_one] at ht
  refine transfer hs hp γ ht ?_
  filter_upwards with n
  rw [mul_sum]
  exact hd n (sine (flag s))

lemma strict_cost {p : ℝ → ℝ} (hp : Admissible p) {a γ : ℝ} (ha : 0 < a)
    (hlo : ∀ᵐ x ∂interval, a ≤ γ*p x)
    (hne : ¬ (∀ᵐ x ∂interval, p x = 1)) : a < γ := by
  by_contra! h
  have h1 : (fun _ => (1:ℝ)) ≤ᵐ[interval] p := by
    filter_upwards [hlo,positive_ae hp] with x hx hx'
    exact le_of_mul_le_mul_left ((mul_one a).trans_le
      (hx.trans (mul_le_mul_of_nonneg_right h hx'))) ha
  have hi : (∫ _x, (1:ℝ) ∂interval) = ∫ x, p x ∂interval := by
    rw [← interval_eq,← interval_eq,hp.2.2]
    simp
  have he := (integral_eq_iff_of_ae_le (integrable_const _) hp.1 h1).mp hi
  exact hne he.symm

end Density
open Density

theorem kinetic_obstruction (c : Params) (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (γ : ℝ) (_hg : 0 ≤ γ) :
    let u := √(1+π^2)
    let β := u/c.α
    (∀ j : ℕ, 1 ≤ j → Tendsto (fun k => Weight.thinPrice c β k j) atTop (𝓝 (1/(4*u)))) ∧
    ((∀ m : ℕ, 1 ≤ m → Weight.Dominates p γ (Weight.thinPrice c β (wave c m))) →
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Icc (0:ℝ) 1), 1/(4*u) ≤ γ*p x) ∧
      (¬ (∀ᵐ x ∂MeasureTheory.volume.restrict (Icc (0:ℝ) 1), p x = 1) → 1/(4*u) < γ)) := by
  intro u β
  have hu : 0 < u := by unfold u; positivity
  refine ⟨fun j _ => thin_limit c ha hu j,fun hd => ?_⟩
  have hl := lower_ae hp (thin_test c ha hu γ p hd)
  exact ⟨hl,strict_cost hp (by positivity) hl⟩

end Transport.Proofs
end
