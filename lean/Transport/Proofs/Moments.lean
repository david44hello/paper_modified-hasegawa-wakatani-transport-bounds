/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Rectangle
public import Transport.Proofs.EnergyBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace Transport.Proofs.Layers

variable {a b t δ : ℝ} {c : Params} {f g : Field}

theorem strip_zonal (c : Params) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (0:ℝ) 1)
    (hf : ContinuousOn (unpack f) slab) (ht : 0 ≤ t) :
    strip c a b f t = ∫ x in a..b, zonal c f t x := by
  have hi := rect_int c hs hf ht
  rw [Measure.volume_eq_prod] at hi
  rw [strip_eq c hab hs hf ht, Measure.volume_eq_prod, rect, setIntegral_prod _ hi]
  unfold zonal
  rw [intervalIntegral.integral_div, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]
  simp_rw [intervalIntegral.integral_of_le c.period_pos.le, integral_Icc_eq_integral_Ioc]
  rfl

theorem strip_zero (c : Params) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (0:ℝ) 1)
    (hf : ContinuousOn (unpack f) slab) (ht : 0 ≤ t)
    (hz : ∀ x ∈ Ioo (0:ℝ) 1, zonal c f t x = 0) : strip c a b f t = 0 := by
  have hx := hs (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  have hy := hs (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  rw [strip_zonal c hab hs hf ht]
  calc
    _ = ∫ _ in a..b, (0:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hab fun x h =>
        hz x ⟨hx.1.trans_lt h.1,h.2.trans_le hy.2⟩
    _ = 0 := by simp

theorem strip_add (c : Params) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (0:ℝ) 1)
    (hf : ContinuousOn (unpack f) slab) (hg : ContinuousOn (unpack g) slab)
    (ht : 0 ≤ t) : strip c a b (f+g) t = strip c a b f t + strip c a b g t := by
  have ha : ContinuousOn (unpack (f+g)) slab := hf.add hg
  rw [strip_eq c hab hs ha ht, strip_eq c hab hs hf ht, strip_eq c hab hs hg ht,
    ← add_div, ← integral_add (rect_int c hs hf ht) (rect_int c hs hg ht)]
  rfl

theorem around_zero (hf : smooth f) (hp : PeriodicY c f) (ht : 0 ≤ t)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : zonal c (dy f) t x = 0 := by
  unfold zonal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf.hasDy ht hx y)
    ((hf.dy.around ht hx).intervalIntegrable _ _)]
  simp [show f t x c.Ly = f t x 0 by simpa using hp t ht x hx 0]

theorem zonal_weight (c : Params) (w : ℝ → ℝ) (f : Field) (t x : ℝ) :
    zonal c (weight w f) t x = w x * zonal c f t x := by
  simp only [zonal, weight, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem band_int (c : Params) (h : layer δ) (hf : ContinuousOn (unpack f) slab) (ht : 0 ≤ t) :
    IntervalIntegrable (fun y => band δ (fun x => f t x y)) volume 0 c.Ly :=
  (radial_int c h.1.le (left_sub h) hf ht).add
    (radial_int c (by linarith [h.1]) (right_sub h) hf ht)

def moment (c : Params) (δ : ℝ) (f : Field) :=
  strip c 0 1 (weight (bias c.G δ) f)

theorem moment_cont (c : Params) (δ : ℝ) (hf : smooth f) :
    ContinuousOn (moment c δ f) (Ici 0) :=
  strip_cont c zero_le_one (Subset.refl _) (weight_cont (bias_cont _ _) hf)

theorem moment_add (c : Params) (δ : ℝ) (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) :
    moment c δ (f+g) t = moment c δ f t + moment c δ g t := by
  have heq : weight (bias c.G δ) (f+g) =
      weight (bias c.G δ) f + weight (bias c.G δ) g := by
    funext r x y
    simp [weight,mul_add]
  rw [moment, heq]
  exact strip_add c zero_le_one (Subset.refl _) (weight_cont (bias_cont _ _) hf)
    (weight_cont (bias_cont _ _) hg) ht

theorem moment_sub (c : Params) (δ : ℝ) (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) :
    moment c δ (f-g) t = moment c δ f t - moment c δ g t := by
  rw [sub_eq_add_neg, moment_add c δ hf hg.neg ht, sub_eq_add_neg]
  simp [moment,strip,weight,intervalIntegral.integral_neg,neg_div]

theorem moment_smul (c : Params) (δ r : ℝ) (f : Field) (t : ℝ) :
    moment c δ (r • f) t = r * moment c δ f t := by
  have heq : weight (bias c.G δ) (r • f) = r • weight (bias c.G δ) f := by
    funext z x y
    simp [weight,mul_left_comm]
  unfold moment
  rw [heq]
  simp only [strip, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
    mul_div_assoc]

theorem moment_dx (c : Params) (h : layer δ) (hf : smooth f) (ht : 0 ≤ t) :
    moment c δ (dx f) t = c.G/(2*δ) * walls c δ f t - c.G * mean c f t := by
  have hi := band_int c h hf.cont ht
  have hj := radial_int c zero_le_one (Subset.refl _) hf.cont ht
  have he (y : ℝ) : (∫ x in (0:ℝ)..1, weight (bias c.G δ) (dx f) t x y) =
      c.G/(2*δ)*band δ (fun x => f t x y) - c.G*(∫ x in (0:ℝ)..1, f t x y) :=
    bias_parts c.G h (fun x hx => hf.hasDx ht hx y) (hf.dx.radial ht y)
  rw [walls_eq c h hf.cont ht, hf.mean_rev c ht, moment, strip]
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end Transport.Proofs.Layers
end
