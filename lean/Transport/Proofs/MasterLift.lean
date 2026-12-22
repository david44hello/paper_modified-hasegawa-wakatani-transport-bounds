/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ProfileVariance
public import Transport.Proofs.PerturbationPV
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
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
open scoped Topology ContDiff
namespace Transport.Proofs
namespace Master

open Clip
variable {G ε t : ℝ} {c : Params} {u : Fields}

variable {P : Profile}

variable {f : Field} {a : Harmonics}

lemma series_smooth (a : Harmonics) : ContDiff ℝ ∞ (cosSeries a) := by
  induction a with
  | nil =>
    rw [show cosSeries [] = (fun _ => 0) by funext x; simp [cosSeries]]
    exact contDiff_const
  | cons e a ih =>
    rw [funext (series_cons e a)]
    have h : ContDiff ℝ ∞ (tone e.1) := by unfold tone; fun_prop
    exact (contDiff_const.mul h).add ih

def shape (a : Harmonics) : Field := fun _ x _ => cosSeries a x
def liftField (a : Harmonics) : Field := fun _ x _ => primitive (cosSeries a) x

lemma shape_smooth (a : Harmonics) : smooth (shape a) := by
  exact ((series_smooth a).comp (contDiff_fst.comp contDiff_snd)).contDiffOn

lemma lift_smooth (a : Harmonics) : smooth (liftField a) := by
  exact ((primitive_smooth (series_smooth a)).comp (contDiff_fst.comp contDiff_snd)).contDiffOn

lemma lift_dx (a : Harmonics) (t : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dx (liftField a) t x y = shape a t x y :=
  (primitive_deriv (series_cont a) x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)

lemma lift_dy (a : Harmonics) : dy (liftField a) = 0 := by
  funext t x y
  unfold dy liftField
  simp

lemma lift_dt (a : Harmonics) : dt (liftField a) = 0 := by
  funext t x y
  simp [dt,liftField]

lemma lift_zero (h : harmonicsValid a) : WallZero (liftField a) := by
  intro t ht x hx y
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · simp [liftField,primitive]
  · exact series_integral h

lemma lift_periodic (c : Params) (a : Harmonics) : PeriodicY c (liftField a) :=
  fun _ _ _ _ _ => rfl

lemma lift_time (hf : smooth f) (c : Params) (a : Harmonics) (ht : 0 < t) :
    HasDerivAt (mean c (liftField a * f)) (mean c (liftField a * dt f) t) t := by
  have h := ((lift_smooth a).mul hf).mean_deriv c ht
  have he : mean c (dt (liftField a * f)) t = mean c (liftField a * dt f) t := by
    apply mean_congr
    intro x hx y
    rw [dt_mul (lift_smooth a) hf ht.le (Ioo_subset_Icc_self hx),lift_dt]
    simp
  rwa [he] at h

lemma lift_lap (hf : smooth f) (pf : PeriodicY c f) (h : harmonicsValid a) (ht : 0 ≤ t) :
    mean c (liftField a * lap f) t = -mean c (shape a * dx f) t := by
  have hx : mean c (dx (liftField a)*dx f) t = mean c (shape a*dx f) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,lift_dx a t (Ioo_subset_Icc_self hx)]
  rw [green (lift_smooth a) hf (lift_periodic _ _) pf ((lift_zero h).mul _) ht,
    hx,lift_dy,zero_mul]
  simp [mean,zonal]

lemma lift_y (hf : smooth f) (pf : PeriodicY c f) (a : Harmonics) (ht : 0 ≤ t) :
    mean c (liftField a*dy f) t = 0 := by
  have h := parts_y (lift_smooth a) hf (lift_periodic _ _) pf ht
  rw [lift_dy,zero_mul] at h
  simpa [mean,zonal] using h

lemma lift_force (hu : Solution c u .stressFree) (a : Harmonics) (ht : 0 < t) :
    mean c (liftField a * force c u) t = 0 := by
  calc
    _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      change zonal c (liftField a * force c u) t x = 0
      have hz := Channel.force_zonal hu ht x (Ioo_subset_Icc_self hx)
      unfold zonal at hz ⊢
      simp only [Pi.mul_apply,liftField,intervalIntegral.integral_const_mul,
        mul_div_assoc,hz,mul_zero]
    _ = 0 := by simp

lemma lift_jac (hu : Solution c u .stressFree) (hf : smooth f) (pf : PeriodicY c f)
    (a : Harmonics) (ht : 0 ≤ t) :
    mean c (liftField a * jac u.φ f) t = mean c (shape a * f * dy u.φ) t := by
  have hp := hu.potential_smooth
  have hb := lift_smooth a
  have ha := hf.mul hb
  have hx := mean_dx_zero (hp.dy.mul ha) (hu.zeroφ.dy.mul _) c ht
  have hy := mean_dy_zero (hp.dx.mul ha)
    (hu.periodicφ.dx.mul (pf.mul (lift_periodic c a))) ht
  have he : mean c (dx (dy u.φ * (f*liftField a)) - dy (dx u.φ * (f*liftField a))) t =
      mean c (shape a * f * dy u.φ - liftField a * jac u.φ f) t := by
    apply mean_congr
    intro x hx y
    have hh := Ioo_subset_Icc_self hx
    simp only [Pi.sub_apply,Pi.mul_apply,jac]
    rw [dx_mul hp.dy ha ht hh,dy_mul hp.dx ha ht hh,dx_mul hf hb ht hh,
        dy_mul hf hb ht hh,hp.dxdy ht hh,lift_dy,lift_dx a t hh]
    simp only [Pi.mul_apply,Pi.zero_apply]
    ring
  rw [mean_sub (hp.dy.mul ha).dx (hp.dx.mul ha).dy c ht,hx,hy,
    mean_sub (((shape_smooth a).mul hf).mul hp.dy) (hb.mul (hp.jac hf)) c ht] at he
  linarith only [he]

def liftRate (c : Params) (u : Fields) (a : Harmonics) (f : Field) (t : ℝ) :=
  -mean c (shape a * f * dy u.φ) t - c.D*mean c (shape a * dx f) t

private lemma lift_balance {g : Field} (hu : Solution c u .stressFree) (hf : smooth f)
    (pf : PeriodicY c f) (hg : smooth g) (h : harmonicsValid a) (ht : 0 < t)
    (hg0 : mean c (liftField a*g) t = 0)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
      dt f t x y + jac u.φ f t x y = c.D*lap f t x y + g t x y) :
    HasDerivAt (mean c (liftField a*f)) (liftRate c u a f t) t := by
  have hb := lift_smooth a
  have hj := hu.potential_smooth.jac hf
  have hs : mean c (liftField a*dt f + liftField a*jac u.φ f) t =
      mean c (c.D • (liftField a*lap f) + liftField a*g) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    rw [← mul_add,he x hx]
    ring
  rw [mean_add (hb.mul hf.dt) (hb.mul hj) c ht.le,
    mean_add ((hb.mul hf.lap).smul _) (hb.mul hg) c ht.le, hg0, mean_smul,
    lift_lap hf pf h ht.le, lift_jac hu hf pf a ht.le] at hs
  convert! lift_time hf c a ht using 1
  unfold liftRate
  linarith only [hs]

theorem lift_density (hu : Solution c u .stressFree) (h : harmonicsValid a) (ht : 0 < t) :
    HasDerivAt (mean c (liftField a*u.n)) (liftRate c u a u.n t) t := by
  have hp := hu.potential_smooth
  have hb := lift_smooth a
  apply lift_balance hu hu.density_smooth hu.periodicN
    ((force_smooth hu).sub (hp.dy.smul c.G)) h ht
  · rw [mul_sub,mul_smul_comm,mean_sub (hb.mul (force_smooth hu)) ((hb.mul hp.dy).smul _) c ht.le,
      mean_smul,lift_force hu a ht,lift_y hp hu.periodicφ a ht.le,mul_zero,sub_zero]
  · intro x hx y
    rw [hu.density t ht x hx y]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,force_eq hu ht hx]
    ring

theorem lift_pv (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (h : harmonicsValid a) (ht : 0 < t) :
    HasDerivAt (mean c (liftField a*disturbance u)) (liftRate c u a (disturbance u) t) t := by
  have hp := hu.potential_smooth
  apply lift_balance hu (smooth_disturbance hu) (periodic_disturbance hu) (hp.dy.smul c.G) h ht
  · rw [mul_smul_comm,mean_smul,lift_y hp hu.periodicφ a ht.le,mul_zero]
  · exact fun _ hx y => disturbance_eq hu he ht hx y

end Master
end Transport.Proofs
