/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Transport.Proofs.Layers

variable {f g : ℝ → ℝ} {a b δ : ℝ}

theorem left_sub (h : layer δ) : Icc (0:ℝ) δ ⊆ Icc 0 1 :=
  Icc_subset_Icc le_rfl (by linarith [h.2])

theorem right_sub (h : layer δ) : Icc (1-δ) 1 ⊆ Icc 0 1 :=
  Icc_subset_Icc (by linarith [h.2]) le_rfl

theorem band_mono (h : layer δ) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hle : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) :
    band δ f ≤ band δ g := by
  have aux (a b : ℝ) (hab : a ≤ b) (hs : Icc a b ⊆ Icc 0 1) :
      (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
    intervalIntegral.integral_mono_on hab ((hf.mono hs).intervalIntegrable_of_Icc hab)
      ((hg.mono hs).intervalIntegrable_of_Icc hab) (fun x hx => hle x (hs hx))
  exact add_le_add (aux 0 δ h.1.le (left_sub h))
    (aux (1-δ) 1 (by linarith [h.1]) (right_sub h))

theorem band_add (h : layer δ) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    band δ (fun x => f x + g x) = band δ f + band δ g := by
  have hr : 1-δ ≤ 1 := by linarith [h.1]
  rw [band, band, band, intervalIntegral.integral_add
      ((hf.mono (left_sub h)).intervalIntegrable_of_Icc h.1.le)
      ((hg.mono (left_sub h)).intervalIntegrable_of_Icc h.1.le),
    intervalIntegral.integral_add ((hf.mono (right_sub h)).intervalIntegrable_of_Icc hr)
      ((hg.mono (right_sub h)).intervalIntegrable_of_Icc hr)]
  ring

theorem band_mul (δ r : ℝ) (f : ℝ → ℝ) :
    band δ (fun x => r*f x) = r*band δ f := by
  simp only [band, intervalIntegral.integral_const_mul, mul_add]

theorem band_sq_le (h : layer δ) (hf : ContinuousOn f (Icc 0 1)) :
    band δ (fun x => f x^2) ≤ ∫ x in (0:ℝ)..1, f x^2 := by
  rw [split (f := fun x => f x^2) h (hf.pow 2)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall
    (by linarith [h.2]) fun _ => sq_nonneg _)

private lemma shift (s : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, (f x - s)^2) =
      (∫ x in a..b, f x^2) - 2*s*(∫ x in a..b, f x) + (b-a)*s^2 := by
  have hi : IntervalIntegrable (fun x => f x^2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hj := (hf.const_mul (2*s)).intervalIntegrable_of_Icc hab (μ := volume)
  simp_rw [show ∀ x, (f x - s)^2 = f x^2 - 2*s*f x + s^2 by intro; ring]
  rw [intervalIntegral.integral_add (hi.sub hj) intervalIntegrable_const,
    intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]

/-- Retaining the positive central cost first also accounts for the case
where the two layers meet. The full integral of the unshifted derivative vanishes. -/
theorem shifted_cost (G : ℝ) (h : layer δ) (hf : ContinuousOn f (Icc 0 1))
    (hzero : (∫ x in (0:ℝ)..1, f x) = 0) :
    band δ (fun x => (f x - slope G δ)^2) ≤
      (∫ x in (0:ℝ)..1, f x^2) + G^2*(1/(2*δ)-1) + G/δ * band δ f := by
  have hd := h.1
  have hr : 1-δ ≤ 1 := by linarith
  have hm : δ ≤ 1-δ := by linarith [h.2]
  have hc : Icc δ (1-δ) ⊆ Icc 0 1 := Icc_subset_Icc hd.le hr
  have hpos : 0 ≤ ∫ x in δ..1-δ, (f x-G)^2 :=
    intervalIntegral.integral_nonneg_of_forall hm fun _ => sq_nonneg _
  apply le_trans (le_add_of_nonneg_right hpos)
  have hf0 := split h hf
  rw [hzero, band] at hf0
  rw [split (f := fun x => f x^2) h (hf.pow 2), band, band, band, shift _ hd.le (hf.mono (left_sub h)),
    shift _ hr (hf.mono (right_sub h)), shift _ hm (hf.mono hc), slope]
  have he : (∫ x in δ..1-δ, f x) = -((∫ x in (0:ℝ)..δ, f x) + ∫ x in 1-δ..1, f x) :=
    by linarith only [hf0]
  rw [he]
  exact le_of_eq (by field_simp; ring)

theorem layer_norm (G : ℝ) (h : layer δ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ContinuousOn g (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    band δ (fun x => (f x - bias G δ x)^2) ≤ 4*δ^2/π^2 *
      ((∫ x in (0:ℝ)..1, g x^2) + G^2*(1/(2*δ)-1) + G/δ * band δ g) := by
  have hd := h.1
  have ht : (∫ x in (0:ℝ)..1, g x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (show ContinuousOn f (Icc 0 1) from fun x hx => (hf x hx).continuousWithinAt)
      (fun x hx => (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      (hg.intervalIntegrable_of_Icc zero_le_one), hf1,hf0,sub_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_left (shifted_cost G h hg ht) (by positivity))
  have hdl (x : ℝ) (hx : x ∈ Icc 0 δ) :
      HasDerivWithinAt (bias G δ) (slope G δ) (Icc 0 δ) x := by
    have hh : HasDerivAt (fun y => slope G δ * y) (slope G δ) x := by
      simpa using! (hasDerivAt_id' x).const_mul (slope G δ)
    exact hh.hasDerivWithinAt.congr (fun _ hz => bias_left G h hz) (bias_left G h hx)
  have hdr (x : ℝ) (hx : x ∈ Icc (1-δ) 1) :
      HasDerivWithinAt (bias G δ) (slope G δ) (Icc (1-δ) 1) x := by
    have hh : HasDerivAt (fun y => slope G δ * (y-1)) (slope G δ) x := by
      simpa using! ((hasDerivAt_id' x).sub_const 1).const_mul (slope G δ)
    exact hh.hasDerivWithinAt.congr (fun _ hz => bias_right G h hz) (bias_right G h hx)
  have hl := radial_left (f := fun x => f x - bias G δ x) (g := fun x => g x - slope G δ) hd
    (fun x hx => ((hf x (left_sub h hx)).mono (left_sub h)).sub (hdl x hx))
    ((hg.mono (left_sub h)).sub continuousOn_const) (by rw [hf0,bias_left G h ⟨le_rfl,hd.le⟩]; ring)
  have hr := radial_right (f := fun x => f x - bias G δ x) (g := fun x => g x - slope G δ)
    (by linarith : 1-δ < 1)
    (fun x hx => ((hf x (right_sub h hx)).mono (right_sub h)).sub (hdr x hx))
    ((hg.mono (right_sub h)).sub continuousOn_const)
    (by rw [hf1,bias_right G h ⟨by linarith,le_rfl⟩]; ring)
  rw [sub_zero] at hl
  rw [show 1-(1-δ) = δ by ring] at hr
  rw [band, band, mul_add]
  exact add_le_add hl hr

end Transport.Proofs.Layers
end
