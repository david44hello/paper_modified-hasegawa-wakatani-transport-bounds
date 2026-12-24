/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace Radial
open Master Clip Channel

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma centered_bound (hu : Solution c u .stressFree) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    let v := fluct c (u.ζ-u.n)
    let d := deviation c u
    zonal c (v*v) t x ≤ zonal c (d*d) t x := by
  let v := fluct c (u.ζ-u.n)
  let d := deviation c u
  let z := zonal c (u.pv c) t x + c.G/2
  have heq : v t x = fluct c (u.pv c) t x := by
    funext y
    exact (fluct_sub_eq c hu.potential_smooth.lap.cont hu.density_smooth.cont ht hx y).trans
      (fluctuating_pv hu ht hx y).symm
  have h0 : (∫ y in (0:ℝ)..c.Ly, v t x y) = 0 := by
    rw [heq,fluct_integral c ((pv_smooth hu).around ht hx)]
  have he (y : ℝ) : d t x y = v t x y + z := by
    rw [heq]; simp only [d,deviation,Pi.add_apply,flat,fluct,z]; ring
  have hv : Continuous (v t x) := regular_slice (fluct_regular (smooth_disturbance hu).cont c) ht hx
  have hd : Continuous (d t x) := regular_slice (deviation_regular hu) ht hx
  have h := intervalIntegral.integral_mono_on (μ := volume) c.period_pos.le
    (f := fun y => v t x y*v t x y + 2*z*v t x y) (g := fun y => d t x y*d t x y)
    (((hv.mul hv).add (hv.const_mul (2*z))).intervalIntegrable _ _)
    ((hd.mul hd).intervalIntegrable _ _) (fun y _ => by rw [he]; nlinarith [sq_nonneg z])
  rw [intervalIntegral.integral_add (f := fun y => v t x y*v t x y) ((hv.mul hv).intervalIntegrable _ _)
    ((hv.const_mul (2*z)).intervalIntegrable _ _),intervalIntegral.integral_const_mul,h0,
    mul_zero,add_zero] at h
  exact div_le_div_of_nonneg_right h c.period_pos.le

lemma zonal_remainder {B l ε : ℝ} (hu : Solution c u .stressFree)
    (hp : p x ∈ Icc 0 B) (hl : 0 < l) (hε : 0 < ε)
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    let v := fluct c (u.ζ-u.n)
    let w := Clip.test c u ε
    p x*zonal c (v*v) t x ≤ (1+l)*(c.G/2+ε)^2*p x +
      (1+1/l)*B*zonal c (w*w) t x := by
  let w := Clip.test c u ε
  let d := deviation c u
  let a := (1+l)*(c.G/2+ε)^2
  let b := (1+1/l)*B
  have hd : Continuous (d t x) := regular_slice (deviation_regular hu) ht hx
  have hw : Continuous (w t x) := (test_smooth hu ε).around ht hx
  have h := intervalIntegral.integral_mono_on (μ := volume) c.period_pos.le
    (f := fun y => p x*(d t x y*d t x y)) (g := fun y => a*p x+b*(w t x y*w t x y))
    (((hd.mul hd).const_mul (p x)).intervalIntegrable _ _)
    ((continuous_const.add ((hw.mul hw).const_mul b)).intervalIntegrable _ _) (by
      intro y _
      simpa only [d,deviation,Pi.add_apply,flat,w,Clip.test,applyField,a,b,sq] using!
        weighted_remainder (q := u.pv c t x y) c.drop_pos hε hl hp.1 hp.2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (g := fun y => b*(w t x y*w t x y))
    intervalIntegrable_const (((hw.mul hw).const_mul b).intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul] at h
  refine (mul_le_mul_of_nonneg_left (centered_bound hu ht hx) hp.1).trans ?_
  change p x*((∫ y in (0:ℝ)..c.Ly, d t x y*d t x y)/c.Ly) ≤
    a*p x+b*((∫ y in (0:ℝ)..c.Ly, w t x y*w t x y)/c.Ly)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ c.period_pos,add_mul,
    div_mul_cancel₀ _ c.period_pos.ne']
  linarith only [h]

lemma variance_eps {B l ε : ℝ} (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (hp : Weight.Admissible p) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂interval, p x ∈ Icc 0 B)
    (hl : 0 < l) (hε : 0 < ε) (ht : 0 ≤ t) :
    variance c u p t ≤ (1+l)*(c.G/2+ε)^2 +
      (1+1/l)*B*(2*normSq c (u.pv c) 0*Real.exp (-(damping c)*t) + 4*ε^2) := by
  let a := (1+l)*(c.G/2+ε)^2
  let b := (1+1/l)*B
  let w := Clip.test c u ε
  let v := fluct c (u.ζ-u.n)
  have hv : Regular v := fluct_regular (smooth_disturbance hu).cont c
  have hw : Regular w := (test_smooth hu ε).cont
  have hz := (zonal_radial (hw.prod hw) c ht).integrableOn_Icc (μ := volume)
  have hi := integral_mono_ae (product_int hp (hv.prod hv) c ht)
    ((hp.1.const_mul a).add (hz.const_mul b)) (by
      filter_upwards [hb,ae_restrict_mem measurableSet_Icc] with x hx hx'
      exact zonal_remainder hu hx hl hε ht hx')
  have h1 : (∫ x, p x ∂interval) = 1 := (interval_eq p).symm.trans hp.2.2
  have h2 : (∫ x, zonal c (w*w) t x ∂interval) = normSq c w t :=
    (interval_eq _).symm
  simp only [Pi.add_apply] at hi
  rw [integral_add (hp.1.const_mul a) (hz.const_mul b),integral_const_mul,integral_const_mul,
    h1,mul_one,h2] at hi
  unfold variance
  rw [mean_eq]
  exact hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left (excursion_decay hu he hε ht)
    (by unfold b; positivity)) _)

end Radial
end Transport.Proofs
