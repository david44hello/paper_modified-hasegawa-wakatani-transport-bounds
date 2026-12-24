/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Balances
public import Transport.Proofs.Radial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Transport.Proofs.Layers

/-- The lift minus the conducting profile. -/
def bias (G δ x : ℝ) := G*(x - (min x δ + max 0 (x-(1-δ))) / (2*δ))

def slope (G δ : ℝ) := G - G/(2*δ)

def band (δ : ℝ) (f : ℝ → ℝ) :=
  (∫ x in (0:ℝ)..δ, f x) + (∫ x in (1-δ)..1, f x)

variable {G δ : ℝ} {f g : ℝ → ℝ}

theorem bias_cont (G δ : ℝ) : Continuous (bias G δ) := by unfold bias; fun_prop

theorem bias_bound (hG : 0 < G) (h : layer δ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |bias G δ x| ≤ G := by
  have hd := h.1
  have hs : 0 ≤ min x δ + max 0 (x-(1-δ)) :=
    add_nonneg (le_min hx.1 hd.le) (le_max_left _ _)
  have hb : min x δ + max 0 (x-(1-δ)) ≤ 2*δ :=
    (add_le_add (min_le_right x δ) (max_le hd.le (by linarith [hx.2] : x-(1-δ) ≤ δ))).trans_eq
      (by ring)
  have hpos := div_nonneg hs (by positivity : 0 ≤ 2*δ)
  have h1 := (div_le_one (by positivity : 0 < 2*δ)).mpr hb
  rw [bias, abs_mul, abs_of_pos hG]
  exact mul_le_of_le_one_right hG.le (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

theorem bias_left (G : ℝ) (h : layer δ) {x : ℝ} (hx : x ∈ Icc 0 δ) :
    bias G δ x = slope G δ*x := by
  rw [bias, min_eq_left hx.2, max_eq_left (by linarith [h.2,hx.2] : x-(1-δ) ≤ 0)]
  unfold slope
  ring

theorem bias_middle (G : ℝ) (h : layer δ) {x : ℝ} (hx : x ∈ Icc δ (1-δ)) :
    bias G δ x = G*x-G/2 := by
  have hd := h.1
  rw [bias, min_eq_right hx.1, max_eq_left (sub_nonpos.mpr hx.2), add_zero]
  field_simp

theorem bias_right (G : ℝ) (h : layer δ) {x : ℝ} (hx : x ∈ Icc (1-δ) 1) :
    bias G δ x = slope G δ*(x-1) := by
  have hd := h.1
  rw [bias, min_eq_right (by linarith [hx.1,h.2] : δ ≤ x),
    max_eq_right (sub_nonneg.mpr hx.1)]
  unfold slope
  field_simp
  ring

theorem split (h : layer δ) (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in (0:ℝ)..1, f x) = band δ f + ∫ x in δ..1-δ, f x := by
  have hd := h.1
  have hd' := h.2
  have hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable f volume a b :=
    fun _ _ ha hab hb => (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 δ le_rfl hd.le (by linarith)) (hi δ (1-δ) hd.le (by linarith) (by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1-δ) le_rfl (by linarith) (by linarith))
    (hi (1-δ) 1 (by linarith) (by linarith) le_rfl)
  rw [← h2, ← h1, band]
  ring

private lemma affine {a b m s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ x ∈ Icc a b, bias G δ x = m*x+s)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in a..b, bias G δ x * g x) =
      bias G δ b*f b - bias G δ a*f a - m*(∫ x in a..b, f x) := by
  have hsub := Icc_subset_Icc ha hb
  have hu : ∀ x ∈ uIcc a b, HasDerivWithinAt (bias G δ) m (uIcc a b) x := by
    rw [uIcc_of_le hab]
    intro x hx
    have hp : HasDerivAt (fun z => m*z+s) m x := by
      simpa using! (((hasDerivAt_id' x).const_mul m).add_const s)
    exact hp.hasDerivWithinAt.congr h (h x hx)
  have hv : ∀ x ∈ uIcc a b, HasDerivWithinAt f (g x) (uIcc a b) x := by
    rw [uIcc_of_le hab]
    exact fun x hx => (hf x (hsub hx)).mono hsub
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u' := fun _ => m) hu hv intervalIntegrable_const
    ((hg.mono hsub).intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul]

theorem bias_parts (G : ℝ) (h : layer δ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in (0:ℝ)..1, bias G δ x * g x) =
      G/(2*δ) * band δ f - G * (∫ x in (0:ℝ)..1, f x) := by
  have hd := h.1
  have hd' := h.2
  have hl := affine (G := G) (δ := δ) (m := slope G δ) (s := 0)
    le_rfl hd.le (by linarith) (fun x hx => by simpa using bias_left G h hx) hf hg
  have hm := affine (G := G) (δ := δ) (m := G) (s := -(G/2))
    hd.le (show δ ≤ 1-δ by linarith) (by linarith)
    (fun x hx => by simpa [sub_eq_add_neg] using bias_middle G h hx) hf hg
  have hr := affine (G := G) (δ := δ) (m := slope G δ) (s := -slope G δ)
    (by linarith : 0 ≤ 1-δ) (by linarith) le_rfl
    (fun x hx => by rw [bias_right G h hx]; ring) hf hg
  have hc : ContinuousOn f (Icc 0 1) := fun x hx => (hf x hx).continuousWithinAt
  have hb : ContinuousOn (fun x => bias G δ x * g x) (Icc 0 1) :=
    (bias_cont G δ).continuousOn.mul hg
  rw [split h hb, split h hc, band, band, hl, hr, hm,
    bias_left G h ⟨le_rfl,hd.le⟩, bias_right G h ⟨by linarith,le_rfl⟩, slope]
  ring

end Transport.Proofs.Layers
end
