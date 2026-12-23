/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace Transport.Proofs.Layers

variable {t δ : ℝ} {c : Params} {f g : Field} {u : Fields} {wall : Wall}

theorem moment_dy (δ : ℝ) (hf : smooth f) (hp : PeriodicY c f) (ht : 0 ≤ t) :
    moment c δ (dy f) t = 0 := by
  apply strip_zero c zero_le_one (Subset.refl _) (weight_cont (bias_cont _ _) hf.dy) ht
  intro x hx
  rw [zonal_weight, around_zero hf hp ht (Ioo_subset_Icc_self hx), mul_zero]

theorem moment_force (δ : ℝ) (hu : Solution c u wall) (ht : 0 < t) :
    moment c δ (force c u) t = 0 := by
  apply strip_zero c zero_le_one (Subset.refl _) (weight_cont (bias_cont _ _) (force_smooth hu)) ht.le
  intro x hx
  have hp := (hu.potential_smooth.sub hu.density_smooth).around ht.le (Ioo_subset_Icc_self hx)
  have hL := c.period_pos
  rw [zonal_weight]
  suffices h : zonal c (force c u) t x = 0 by rw [h,mul_zero]
  have hid : force c u t x = fun y => c.α*((u.φ-u.n) t x y - zonal c (u.φ-u.n) t x) :=
    funext (force_eq hu ht hx)
  unfold zonal
  rw [hid, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (hp.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [zonal, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hL.ne', sub_self, mul_zero,zero_div]

theorem moment_congr (c : Params) (δ : ℝ) (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, f t x y = g t x y) :
    moment c δ f t = moment c δ g t := by
  unfold moment
  rw [strip_zonal c zero_le_one (Subset.refl _) (weight_cont (bias_cont _ _) hf) ht,
    strip_zonal c zero_le_one (Subset.refl _) (weight_cont (bias_cont _ _) hg) ht]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  rw [zonal_weight, zonal_weight, zonal, zonal, show f t x = g t x from funext (he x hx)]

/-- Twice the contribution of the advective wall sum on the right side
of the single-lift identity, after moving that term across the equality. -/
def wallWork (c : Params) (u : Fields) (δ t : ℝ) :=
  -(c.G/δ) * walls c δ (u.n * dy u.φ) t

/-- The radial part of the dissipation of density minus the wall lift. -/
def radialCost (c : Params) (u : Fields) (δ t : ℝ) :=
  normSq c (dx u.n) t + c.G^2*(1/(2*δ)-1) + c.G/δ * walls c δ (dx u.n) t

/-- The radial primitive need only be continuous. Integration by parts is
performed on each of the two outer layers and on the central interval. -/
theorem density_moment (h : layer δ) (hu : Solution c u wall) (ht : 0 < t) :
    HasDerivAt (moment c δ u.n)
      (c.G * flux c u t - wallWork c u δ t / 2 +
        c.D * (c.G/(2*δ)) * walls c δ (dx u.n) t) t := by
  have hn := hu.density_smooth
  have hp := hu.potential_smooth
  have hl := hn.mul hp.dy
  have hr := hp.dx.mul hn
  have hm := moment_congr c δ ((hn.dt.sub hl.dx).sub (hn.dx.dx.smul c.D))
    ((((force_smooth hu).sub hr.dy).add (hn.dy.dy.smul c.D)).sub (hp.dy.smul c.G)) ht.le
    (by
      intro x hx y
      have hx' := Ioo_subset_Icc_self hx
      have he := hu.density t ht x hx y
      simp only [jac,lap] at he
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        dx_mul hn hp.dy ht.le hx', dy_mul hp.dx hn ht.le hx', hp.dxdy ht.le hx', force_eq hu ht hx]
      linarith only [he])
  rw [moment_sub c δ (hn.dt.sub hl.dx) (hn.dx.dx.smul c.D) ht.le,
    moment_sub c δ hn.dt hl.dx ht.le, moment_smul,
    moment_sub c δ (((force_smooth hu).sub hr.dy).add (hn.dy.dy.smul c.D)) (hp.dy.smul c.G) ht.le,
    moment_add c δ ((force_smooth hu).sub hr.dy) (hn.dy.dy.smul c.D) ht.le,
    moment_sub c δ (force_smooth hu) hr.dy ht.le,
    moment_smul, moment_smul, moment_force δ hu ht, moment_dy δ hr (hu.periodicφ.dx.mul hu.periodicN) ht.le,
    moment_dy δ hn.dy hu.periodicN.dy ht.le, moment_dy δ hp hu.periodicφ ht.le,
    moment_dx c h hl ht.le, moment_dx c h hn.dx ht.le, mean_dx_zero hn hu.zeroN c ht.le] at hm
  have hd : HasDerivAt (moment c δ u.n) (moment c δ (dt u.n) t) t :=
    bias_deriv c (bias_cont _ _) hn ht
  rw [flux,mean_neg,wallWork]
  rw [show c.G/(2*δ) = c.G/δ/2 by ring] at hm ⊢
  convert! hd using 1
  linarith only [hm]

end Transport.Proofs.Layers
end
