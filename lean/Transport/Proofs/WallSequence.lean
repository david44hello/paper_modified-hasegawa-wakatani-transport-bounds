/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallError
public import Transport.Proofs.WallAbsorption
public import Transport.Proofs.Optimize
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



namespace WallLimits
open WallStrain
variable {c : Params} {u : Fields} {t : ℕ → ℝ} {L : ℝ}

lemma q_limit (hu : Solution c u .stressFree) (ht : ∀ n, 0 < t n)
    (hT : Tendsto t atTop atTop) (hF : Tendsto (avg (flux c u) ∘ t) atTop (𝓝 L)) :
    let Q := Variant.Q c u ∘ t
    IsBoundedUnder (· ≤ ·) atTop Q ∧
    0 ≤ limsup Q atTop ∧ √(limsup Q atTop) ≤ c.G/2 + c.d*√(c.G*L/c.D) := by
  intro Q
  have he := ((hF.const_mul c.G).add ((zero (energy c u 0)).comp hT)).div_const c.D
  have hq := ((((zero (normSq c (u.pv c) 0)).comp hT).div_const c.μ).sqrt).div_const c.κ
  have hh := ((((he.sqrt.const_mul c.d).const_add (c.G/2)).add hq).pow 2)
  simp only [add_zero,zero_div,Real.sqrt_zero] at hh
  have hn : ∀ᶠ n in atTop, 0 ≤ Q n := Eventually.of_forall fun n =>
    avg_nonneg (normSq_nonneg _ _) (ht n)
  have h : IsBoundedUnder (· ≤ ·) atTop Q ∧ IsBoundedUnder (· ≥ ·) atTop Q ∧
      limsup Q atTop ≤ (c.G/2 + c.d*√(c.G*L/c.D))^2 := by
    refine upper ?_ hh hn
    filter_upwards with n
    have hi := (pv_mismatch c u hu (t n) (ht n)).2
    have h0 : 0 ≤ Q n := avg_nonneg (normSq_nonneg _ _) (ht n)
    have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
    exact (Real.sq_sqrt h0).symm.le.trans hle
  have hd := mismatch_nonneg c
  have hg := c.drop_pos
  exact ⟨h.1,nonneg h.1 hn,Real.sqrt_le_iff.mpr ⟨by positivity,h.2.2⟩⟩

lemma w_limit (hu : Solution c u .stressFree) (ha : 0 < c.α) (ht : ∀ n, 0 < t n)
    (hT : Tendsto t atTop atTop) (hq : IsBoundedUnder (· ≤ ·) atTop (Variant.Q c u ∘ t)) :
    let w := W c u ∘ t
    IsBoundedUnder (· ≤ ·) atTop w ∧ 0 ≤ limsup w atTop ∧
    limsup w atTop ≤ factor c * √(limsup (Variant.Q c u ∘ t) atTop) := by
  intro w
  obtain ⟨e,he,hh⟩ := strain_error c u hu ha
  have hc := (((majorant hq).sqrt.const_mul (factor c)).add (he.comp hT))
  rw [add_zero] at hc
  have hn : ∀ᶠ n in atTop, 0 ≤ w n := Eventually.of_forall fun _ => Real.sqrt_nonneg _
  have hle := upper (g := _) (f := w) (Eventually.of_forall fun n =>
    (hh (t n) (ht n)).2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) (factor_nonneg c)) le_rfl))
    hc hn
  exact ⟨hle.1,nonneg hle.1 hn,hle.2.2⟩

lemma common_width (hu : Solution c u .stressFree) (ht : ∀ n, 0 < t n)
    (hT : Tendsto t atTop atTop) (hF : Tendsto (avg (flux c u) ∘ t) atTop (𝓝 L))
    (hw : IsBoundedUnder (· ≤ ·) atTop (W c u ∘ t)) {δ : ℝ} (hδ : layer δ) :
    1+L/(c.D*c.G) ≤ 1/(2*δ) + δ^3*(limsup (W c u ∘ t) atTop / c.D)^2/15 := by
  let b := Lifted.offset c.G (Edge.profile c.G δ)
  let A := c.G^2-Lifted.densityEnd c u b 0
  have hd := c.diff_pos
  have hp := hδ.1
  have h := ((((((majorant hw).div_const c.D).pow 2).const_mul (δ^3)).div_const 15).const_add
    (1/(2*δ)-1)).add (((zero A).comp hT).div_const (c.D*c.G^2))
  rw [zero_div,add_zero] at h
  suffices hh : L/(c.D*c.G) ≤ 1/(2*δ)-1 + δ^3*(limsup (W c u ∘ t) atTop/c.D)^2/15 by
    linarith only [hh]
  apply le_of_tendsto_of_tendsto (hF.div_const _) h
  filter_upwards with n
  have hn : 0 ≤ W c u (t n) := Real.sqrt_nonneg _
  refine (strain_density_window c u hu δ hδ (t n) (ht n)).trans (add_le_add ?_ ?_)
  · simp only [Function.comp_apply]
    gcongr
    exact le_max_left _ _
  · change A/(t n*c.D*c.G^2) ≤ A/t n/(c.D*c.G^2)
    exact le_of_eq (by ring)

end WallLimits

end Transport.Proofs
end
