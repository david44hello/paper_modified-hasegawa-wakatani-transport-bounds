/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Storage
public import Transport.Proofs.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace Transport.Proofs.Layers

variable {t T δ : ℝ} {c : Params} {u : Fields} {wall : Wall}

theorem moment_endpoint (hu : Solution c u wall) (h : layer δ) (ht : 0 ≤ t)
    (s : ℝ) (hs : s^2 = 1) :
    2*s*moment c δ u.n t ≤ weighted c u 1 t + 2*c.G^2 := by
  have hn := hu.density_smooth
  let f := weight (bias c.G δ) u.n
  have hc : ContinuousOn (unpack f) slab := weight_cont (bias_cont _ _) hn
  let rhs : Field := fun r x y => 1/2*(u.n r x y*u.n r x y) + 2*c.G^2
  have hr : ContinuousOn (unpack rhs) slab :=
    ((hn.mul hn).cont.const_mul (1/2)).add continuousOn_const
  have hmono : 2*s*strip c 0 1 f t ≤ strip c 0 1 rhs t := by
    rw [strip, strip, ← mul_div_assoc, ← intervalIntegral.integral_const_mul]
    apply div_le_div_of_nonneg_right _ c.period_pos.le
    apply intervalIntegral.integral_mono_on c.period_pos.le
      ((radial_int c zero_le_one (Subset.refl _) hc ht).const_mul _)
      (radial_int c zero_le_one (Subset.refl _) hr ht)
    intro y _
    change 2*s*(∫ x in (0:ℝ)..1, f t x y) ≤ ∫ x in (0:ℝ)..1, rhs t x y
    rw [← intervalIntegral.integral_const_mul]
    have hc' : ContinuousOn (fun x => 2*s*f t x y) (Icc 0 1) :=
      ((bias_cont c.G δ).continuousOn.mul (hn.radial ht y)).const_mul _
    have hr' : ContinuousOn (fun x => rhs t x y) (Icc 0 1) :=
      (((hn.radial ht y).mul (hn.radial ht y)).const_mul _).add continuousOn_const
    apply intervalIntegral.integral_mono_on zero_le_one (hc'.intervalIntegrable_of_Icc zero_le_one)
      (hr'.intervalIntegrable_of_Icc zero_le_one)
    intro x hx
    have hb := pow_le_pow_left₀ (abs_nonneg _) (bias_bound c.drop_pos h hx) 2
    rw [sq_abs] at hb
    have hp := sq_nonneg (u.n t x y - 2*s*bias c.G δ x)
    rw [sub_sq, mul_pow, mul_pow, hs] at hp
    change 2*s*(bias c.G δ x*u.n t x y) ≤ 1/2*(u.n t x y*u.n t x y) + 2*c.G^2
    linarith only [hb,hp]
  have hL := c.period_pos
  have hrhs : strip c 0 1 rhs t = 1/2*normSq c u.n t + 2*c.G^2 := by
    let K : Field := fun _ _ _ => 2*c.G^2
    have hk : ContinuousOn (unpack K) slab := continuousOn_const
    change strip c 0 1 (((1/2:ℝ) • (u.n*u.n)) + K) t = _
    rw [strip_add c zero_le_one (Subset.refl _) ((hn.mul hn).smul _).cont hk ht,
      normSq, (hn.mul hn).mean_rev c ht]
    simp only [strip, K, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, one_mul, Pi.mul_apply]
    field_simp
  rw [hrhs] at hmono
  change 2*s*strip c 0 1 f t ≤ _
  unfold weighted
  linarith only [hmono, gradSq_nonneg c u.φ t]

theorem work_continuous (hu : Solution c u wall) (h : layer δ) :
    ContinuousOn (wallWork c u δ) (Ici 0) :=
  (walls_cont c h (hu.density_smooth.mul hu.potential_smooth.dy)).const_mul _

theorem cost_continuous (hu : Solution c u wall) (h : layer δ) :
    ContinuousOn (radialCost c u δ) (Ici 0) :=
  ((norm_cont hu.density_smooth.dx c).add continuousOn_const).add
    ((walls_cont c h hu.density_smooth.dx).const_mul _)

theorem moment_window (hu : Solution c u wall) (h : layer δ) (hT : 0 < T) :
    (moment c δ u.n T - moment c δ u.n 0)/T =
    c.G * avg (flux c u) T - 1/2 * avg (wallWork c u δ) T +
      (c.D * (c.G/(2*δ))) * avg (walls c δ (dx u.n)) T := by
  have hF := (flux_cont hu).const_mul c.G
  have hJ := (work_continuous hu h).const_mul (1/2)
  have hn := (walls_cont c h hu.density_smooth.dx).const_mul (c.D*(c.G/(2*δ)))
  have hfj : ContinuousOn (fun t => c.G*flux c u t - 1/2*wallWork c u δ t) (Ici 0) :=
    hF.sub hJ
  rw [← avg_mul, ← avg_mul (1/2), ← avg_mul (c.D*(c.G/(2*δ))), ← avg_sub hF hJ hT,
    ← avg_add hfj hn hT, avg]
  congr 1
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    ((moment_cont c δ hu.density_smooth).mono Icc_subset_Ici_self) _
    (time_int (hfj.add hn) hT)
  intro t ht
  simp only [one_div, inv_mul_eq_div]
  exact density_moment h hu ht.1

end Transport.Proofs.Layers
end
