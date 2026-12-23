/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Endpoints
public import Transport.Proofs.MixedPartial
public import Transport.Proofs.LayerPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.Proofs.Layers
variable {c : Params} {u : Fields} {wall : Wall} {t δ T : ℝ}

def shifted (c : Params) (u : Fields) (δ : ℝ) : Field :=
  fun r x y => dy u.φ r x y * (u.n r x y - bias c.G δ x)

theorem shifted_cont (hu : Solution c u wall) (δ : ℝ) :
    ContinuousOn (unpack (shifted c u δ)) slab :=
  hu.potential_smooth.dy.cont.mul (hu.density_smooth.cont.sub
    (((bias_cont c.G δ).comp (continuous_fst.comp continuous_snd)).continuousOn))

theorem shifted_walls (hu : Solution c u wall) (h : layer δ) (ht : 0 ≤ t) :
    walls c δ (shifted c u δ) t = walls c δ (u.n * dy u.φ) t := by
  have aux (a b : ℝ) (hab : a ≤ b) (hs : Icc a b ⊆ Icc (0:ℝ) 1) :
      strip c a b (shifted c u δ) t = strip c a b (u.n * dy u.φ) t := by
    have hp := hu.potential_smooth
    have he : u.n * dy u.φ = shifted c u δ + weight (bias c.G δ) (dy u.φ) := by
      funext r x y
      simp only [Pi.mul_apply, Pi.add_apply, shifted, weight]
      ring
    have hz : strip c a b (weight (bias c.G δ) (dy u.φ)) t = 0 := by
      apply strip_zero c hab hs (weight_cont (bias_cont _ _) hp.dy) ht
      intro x hx
      rw [zonal_weight, around_zero hp hu.periodicφ ht (Ioo_subset_Icc_self hx), mul_zero]
    rw [he, strip_add c hab hs (shifted_cont hu δ) (weight_cont (bias_cont _ _) hp.dy) ht,
      hz, add_zero]
  rw [walls, walls, aux 0 _ h.1.le (left_sub h), aux _ 1 (by linarith [h.1]) (right_sub h)]

lemma pointwise (hu : Solution c u wall) (h : layer δ) (ht : 0 ≤ t) (k : ℝ) :
    2*k*walls c δ (u.n * dy u.φ) t ≤ 4*δ^2/π^2 *
      (k^2*normSq c (dx (dy u.φ)) t + radialCost c u δ t) := by
  have hn := hu.density_smooth
  have hp := hu.potential_smooth.dy
  let A (y : ℝ) := band δ (fun x => shifted c u δ t x y)
  let B (y : ℝ) := ∫ x in (0:ℝ)..1, dx (dy u.φ) t x y ^ 2
  let N (y : ℝ) := ∫ x in (0:ℝ)..1, dx u.n t x y ^ 2
  let P (y : ℝ) := band δ (fun x => dx u.n t x y)
  let K := c.G^2*(1/(2*δ)-1)
  let C := 4*δ^2/π^2
  have hi : IntervalIntegrable A volume 0 c.Ly := band_int c h (shifted_cont hu δ) ht
  have hb : IntervalIntegrable B volume 0 c.Ly := by
    simp only [B, sq]
    exact radial_int c zero_le_one (Subset.refl _) (hp.dx.mul hp.dx).cont ht
  have hd : IntervalIntegrable N volume 0 c.Ly := by
    simp only [N, sq]
    exact radial_int c zero_le_one (Subset.refl _) (hn.dx.mul hn.dx).cont ht
  have hv : IntervalIntegrable P volume 0 c.Ly := band_int c h hn.dx.cont ht
  have hi' := (((hb.const_mul (k^2)).add hd).add
    (show IntervalIntegrable (fun _ => K) volume 0 c.Ly from intervalIntegrable_const))
  have hbnd : (∫ y in (0:ℝ)..c.Ly, 2*k*A y) ≤
      ∫ y in (0:ℝ)..c.Ly, C * (k^2*B y + N y + K + c.G/δ*P y) := by
    apply intervalIntegral.integral_mono_on c.period_pos.le (hi.const_mul _)
      ((hi'.add (hv.const_mul _)).const_mul _)
    intro y _
    exact radial_pair (n := fun x => u.n t x y) (v := fun x => dy u.φ t x y)
      (g := fun x => dx u.n t x y) (w := fun x => dx (dy u.φ) t x y)
      h (fun x hx => hn.hasDx ht hx y) (hn.dx.radial ht y)
      (hu.zeroN t ht 0 (by simp) y) (hu.zeroN t ht 1 (by simp) y)
      (fun x hx => hp.hasDx ht hx y) (hp.dx.radial ht y)
      (hu.zeroφ.dy t ht 0 (by simp) y) (hu.zeroφ.dy t ht 1 (by simp) y) c.G k
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi' (hv.const_mul _),
      intervalIntegral.integral_add ((hb.const_mul _).add hd) intervalIntegrable_const,
      intervalIntegral.integral_add (hb.const_mul _) hd, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      sub_zero,smul_eq_mul] at hbnd
  have hL := c.period_pos
  rw [← shifted_walls hu h ht, walls_eq c h (shifted_cont hu δ) ht,
    radialCost, normSq, normSq, (hp.dx.mul hp.dx).mean_rev c ht,
    (hn.dx.mul hn.dx).mean_rev c ht, walls_eq c h hn.dx.cont ht]
  simp only [Pi.mul_apply, ← sq]
  change 2*k*((∫ y in (0:ℝ)..c.Ly, A y)/c.Ly) ≤ C *
    (k^2*((∫ y in (0:ℝ)..c.Ly, B y)/c.Ly) + ((∫ y in (0:ℝ)..c.Ly, N y)/c.Ly +
      K + c.G/δ*((∫ y in (0:ℝ)..c.Ly, P y)/c.Ly)))
  field_simp
  simp only [div_eq_mul_inv] at hbnd ⊢
  linarith only [hbnd]

theorem wall_pair (hu : Solution c u wall) (h : layer δ) (ht : 0 ≤ t) (k : ℝ) :
    2*k*wallWork c u δ t ≤ 2*c.G*δ/π^2 *
      (k^2 * normSq c u.ζ t + radialCost c u δ t) := by
  have hd := h.1
  have hg := c.drop_pos
  have hb := pointwise hu h ht (-2*k)
  have hx := mixed_partial hu.potential_smooth hu.periodicφ hu.zeroφ ht
  have hf := mul_le_mul_of_nonneg_left hx (sq_nonneg k)
  have he : 2*k*wallWork c u δ t =
      (c.G/(2*δ))*(2*(-2*k)*walls c δ (u.n*dy u.φ) t) := by
    unfold wallWork
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c.G/(2*δ))).trans
  rw [← mul_assoc, show c.G/(2*δ)*(4*δ^2/π^2) = 2*c.G*δ/π^2 by field_simp; norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Fields.ζ
  linarith only [hf]

end Transport.Proofs.Layers
end
