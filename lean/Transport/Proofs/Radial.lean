/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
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

variable {a b : ℝ} {f g : ℝ → ℝ}

private lemma radial_aux (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hg : ContinuousOn g (Icc a b)) (k : ℝ) (q : ℝ → ℝ)
    (hq : ∀ x ∈ Icc a b, HasDerivAt q (-(k^2)-q x^2) x)
    (ha : q a * (f a)^2 = 0) (hb : q b * (f b)^2 = 0) :
    k^2 * (∫ x in a..b, (f x)^2) ≤ ∫ x in a..b, (g x)^2 := by
  let H := fun x => q x * (f x)^2
  let D := fun x => (-(k^2)-q x^2) * f x^2 + q x * (2*f x*g x)
  have hc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousWithinAt
  have hqc : ContinuousOn q (Icc a b) := fun x hx => (hq x hx).continuousAt.continuousWithinAt
  have hH : ContinuousOn H (Icc a b) := hqc.mul (hc.pow 2)
  have hD : ContinuousOn D (Icc a b) := by unfold D; fun_prop
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt H (D x) x := by
    have h := (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    simpa [H,D] using! (hq x (Ioo_subset_Icc_self hx)).mul (h.pow 2)
  have hi := hD.intervalIntegrable_of_Icc hab.le (μ := volume)
  have h₁ := (hg.pow 2).intervalIntegrable_of_Icc hab.le (μ := volume)
  have h₂ := ((hc.pow 2).const_mul (k^2)).intervalIntegrable_of_Icc hab.le (μ := volume)
  have h := intervalIntegral.integral_mono_on hab.le hi (h₁.sub h₂) (by
    intro x _
    change D x ≤ g x ^ 2 - k ^ 2 * f x ^ 2
    unfold D
    nlinarith only [sq_nonneg (g x-q x*f x)])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hH hd hi,
      intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul] at h
  simpa only [H,ha,hb,sub_zero,sub_nonneg,Pi.pow_apply] using h

private lemma radial_centred (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hg : ContinuousOn g (Icc a b)) (z R : ℝ) (hR : 0 < R)
    (hbound : ∀ x ∈ Icc a b, |x-z| ≤ R) (ha : f a = 0 ∨ a = z) (hb : f b = 0 ∨ b = z) :
    (∫ x in a..b, (f x)^2) ≤ 4*R^2/π^2 * (∫ x in a..b, (g x)^2) := by
  let K := π/(2*R)
  have hK : 0 < K := by unfold K; positivity
  have hfreq (k : ℝ) (hk : 0 < k) (hk' : k < K) :
      k^2 * (∫ x in a..b, (f x)^2) ≤ ∫ x in a..b, (g x)^2 := by
    let q (x : ℝ) := -k * Real.tan (k*(x-z))
    refine radial_aux hab hf hg k q ?_ ?_ ?_
    · intro x hx
      have hw : k*(x-z) ∈ Ioo (-(π/2)) (π/2) := by
        have hl : |k*(x-z)| < π/2 := by
          rw [abs_mul, abs_of_pos hk]
          refine (mul_le_mul_of_nonneg_left (hbound _ hx) hk.le).trans_lt ?_
          unfold K at hk'
          rw [lt_div_iff₀ (by positivity)] at hk'
          linarith
        exact abs_lt.mp hl
      have h := (Real.hasDerivAt_tan_of_mem_Ioo hw).comp x
        (((hasDerivAt_id' x).sub_const z).const_mul k)
      convert! h.const_mul (-k) using 1
      unfold q
      rw [← Real.inv_one_add_tan_sq (Real.cos_pos_of_mem_Ioo hw).ne', one_div, inv_inv]
      ring
    · rcases ha with ha | ha <;> simp [q,ha]
    · rcases hb with hb | hb <;> simp [q,hb]
  have ht : Tendsto (fun k : ℝ => k^2 * (∫ x in a..b, (f x)^2)) (𝓝[<] K)
      (𝓝 (K^2 * (∫ x in a..b, (f x)^2))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul_const _
  have h := le_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hK)]
      with k hk' hk using hfreq k hk hk')
  have hp := Real.pi_pos
  unfold K at h
  field_simp at h ⊢
  linarith

theorem radial_left (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hg : ContinuousOn g (Icc a b)) (ha : f a = 0) :
    (∫ x in a..b, (f x)^2) ≤ 4*(b-a)^2/π^2 * (∫ x in a..b, (g x)^2) :=
  radial_centred hab hf hg b (b-a) (sub_pos.mpr hab)
    (fun _ hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (.inl ha) (.inr rfl)

theorem radial_right (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hg : ContinuousOn g (Icc a b)) (hb : f b = 0) :
    (∫ x in a..b, (f x)^2) ≤ 4*(b-a)^2/π^2 * (∫ x in a..b, (g x)^2) :=
  radial_centred hab hf hg a (b-a) (sub_pos.mpr hab)
    (fun _ hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (.inr rfl) (.inl hb)

theorem radial_both (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hg : ContinuousOn g (Icc a b)) (ha : f a = 0) (hb : f b = 0) :
    (∫ x in a..b, (f x)^2) ≤ (b-a)^2/π^2 * (∫ x in a..b, (g x)^2) := by
  have h := radial_centred hab hf hg ((a+b)/2) ((b-a)/2) (by linarith)
    (fun _ hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (.inl ha) (.inl hb)
  rwa [show 4*((b-a)/2)^2 = (b-a)^2 by ring] at h

end Transport.Proofs
