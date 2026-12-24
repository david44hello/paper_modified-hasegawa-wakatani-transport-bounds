/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterLift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
variable {f g : Field} {a : Harmonics}
variable {G ε t : ℝ} {c : Params} {u : Fields}

variable {P : Profile}

lemma shape_norm (c : Params) (ha : harmonicsValid a) (t : ℝ) :
    normSq c (shape a) t = cosCost a := by
  have hl := c.period_pos
  simp only [normSq,mean,zonal,Pi.mul_apply,shape,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,mul_div_cancel_left₀ _ hl.ne',← sq,series_cost ha]

lemma shift_le (hf : smooth f) (c : Params) (ha : harmonicsValid a) (ht : 0 ≤ t) :
    normSq c (fluct c f) t + 2*mean c (shape a*f) t ≤ normSq c f t + cosCost a := by
  have hs := shape_smooth a
  have he : normSq c (fluct c (f-shape a)) t = normSq c (fluct c f) t := by
    apply mean_congr
    intro x hx y
    have hz : fluct c (shape a) t x y = 0 := by
      simp only [fluct,shape,zonal,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
        mul_div_cancel_left₀ _ c.period_pos.ne',sub_self]
    simp only [Pi.mul_apply,fluct_sub_eq c hf.cont hs.cont ht (Ioo_subset_Icc_self hx),hz,sub_zero]
  have hb := projected_le c (hf.sub hs).cont ht
  rw [he] at hb
  have hr : normSq c (f-shape a) t =
      normSq c f t - 2*mean c (shape a*f) t + normSq c (shape a) t := by
    unfold normSq
    rw [sub_mul,mul_sub,mul_sub,mean_sub ((hf.mul hf).sub (hf.mul hs))
      ((hs.mul hf).sub (hs.mul hs)) c ht,mean_sub (hf.mul hf) (hf.mul hs) c ht,
      mean_sub (hs.mul hf) (hs.mul hs) c ht,mul_comm f (shape a)]
    ring
  rw [hr,shape_norm c ha] at hb
  linarith

lemma grad_shift (hf : smooth f) (c : Params) (ha : harmonicsValid a) (ht : 0 ≤ t) :
    projectedGrad c f t + 2*mean c (shape a * dx f) t ≤ gradSq c f t + cosCost a := by
  rw [projectedGrad,gradSq,Pi.add_apply]
  linarith only [shift_le hf.dx c ha ht,projected_le c hf.dy.cont ht]

lemma grad_project (hf : smooth f) (c : Params) (ht : 0 ≤ t) :
    projectedGrad c f t ≤ gradSq c f t :=
  add_le_add (projected_le c hf.dx.cont ht) (projected_le c hf.dy.cont ht)

lemma proj_dy (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) : fluct c (dy f) t x y = dy f t x y := by
  rw [fluct, Layers.around_zero hf pf ht hx,sub_zero]

lemma projected_lap_identity (hf : smooth f) (hw : WallZero f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    mean c (lap f * fluct c f) t = -projectedGrad c f t := by
  have hx := projected_parts_x c hf.dx hf hw ht
  have hy := projected_parts_y hf.dy hf pf.dy pf ht
  have hv := projected_mean c hf.dx.cont hf.dx.cont ht
  have hwy : normSq c (fluct c (dy f)) t = normSq c (dy f) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,proj_dy hf pf ht (Ioo_subset_Icc_self hx)]
  change mean c ((dx (dx f) + dy (dy f)) * fluct c f) t = _
  rw [add_mul, regular_add (Regular.prod hf.dx.dx.cont (fluct_regular hf.cont c))
    (Regular.prod hf.dy.dy.cont (fluct_regular hf.cont c)) c ht,projectedGrad,hwy]
  unfold normSq
  linarith only [hx,hy,hv]

lemma force_pair (hu : Solution c u .stressFree) (hf : smooth f) (ht : 0 < t) :
    mean c (f*force c u) t =
      c.α * mean c (fluct c f * (fluct c u.φ - fluct c u.n)) t := by
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have hq := hp.sub hn
  have h1 : mean c (f*force c u) t =
      mean c (c.α • (f*fluct c (u.φ-u.n))) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,force_eq hu ht hx]
    ring
  rw [h1,mean_smul,projected_mean c hf.cont hq.cont ht.le]
  congr 1
  apply mean_congr
  intro x hx y
  simp only [Pi.mul_apply,Pi.sub_apply,fluct_sub_eq c hp.cont hn.cont ht.le (Ioo_subset_Icc_self hx)]

lemma force_kinetic (hu : Solution c u .stressFree) (ht : 0 < t) (b : ℝ) :
    mean c (u.n*force c u) t - b*mean c (u.φ*force c u) t =
      -c.α * mean c ((fluct c u.n-b • fluct c u.φ)*(fluct c u.n-fluct c u.φ)) t := by
  have hn := fluct_regular hu.density_smooth.cont c
  have hp := fluct_regular hu.potential_smooth.cont c
  have hw := hn.diff hp
  rw [force_pair hu hu.density_smooth ht,force_pair hu hu.potential_smooth ht,
    show fluct c u.φ - fluct c u.n = -(fluct c u.n - fluct c u.φ) from (neg_sub _ _).symm,
    mul_neg,mul_neg,mean_neg,mean_neg,sub_mul,smul_mul_assoc,
    regular_sub (hn.prod hw) ((hp.prod hw).scale _) c ht.le,mean_smul]
  ring

lemma force_vorticity (hu : Solution c u .stressFree) (ht : 0 < t) :
    mean c (u.ζ * force c u) t = -c.α *
      (projectedGrad c u.φ t + mean c (fluct c u.n*fluct c u.ζ) t) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have hv := fluct_regular hz.cont c
  rw [force_pair hu hz ht,mul_sub,
    regular_sub (hv.prod (fluct_regular hp.cont c)) (hv.prod (fluct_regular hn.cont c)) c ht.le,
    ← projected_mean c hz.cont hp.cont ht.le,mul_comm (fluct c u.ζ) (fluct c u.n)]
  have he : mean c (u.ζ*fluct c u.φ) t = -projectedGrad c u.φ t :=
    projected_lap_identity hp hu.zeroφ hu.periodicφ ht.le
  rw [he]
  ring

lemma radial_pair_project (hu : Solution c u .stressFree) (hf : smooth f)
    {w : ℝ → ℝ} (hw : Continuous w) (ht : 0 ≤ t) :
    mean c (radialWeight w (fluct c f)*dy u.φ) t =
      mean c (radialWeight w f*dy u.φ) t := by
  have h := hu.potential_smooth.dy
  have hz : mean c (radialWeight w (center c f)*dy u.φ) t = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro x hx
        change zonal c _ t x = 0
        have hh := Layers.around_zero hu.potential_smooth hu.periodicφ ht (Ioo_subset_Icc_self hx)
        unfold zonal at hh ⊢
        simp only [Pi.mul_apply,radialWeight,center,intervalIntegral.integral_const_mul,
          mul_div_assoc,hh,mul_zero]
      _ = 0 := by simp
  have he : radialWeight w (fluct c f) = radialWeight w f - radialWeight w (center c f) := by
    funext r x y
    simp only [radialWeight,fluct,Pi.sub_apply,center,mul_sub]
  rw [he,sub_mul, regular_sub ((radial_regular hw hf.cont).prod h.cont)
    ((radial_regular hw (Regular.center hf.cont c)).prod h.cont) c ht,hz,sub_zero]

lemma mixed_split (hu : Solution c u .stressFree) (hf : smooth f)
    (a : Harmonics) (b d : ℝ) (ht : 0 ≤ t) :
    mean c (radialWeight (fun x => b+d*cosSeries a x) (fluct c f)*(-dy u.φ)) t =
      -(b*mean c (f*dy u.φ) t + d*mean c (shape a*f*dy u.φ) t) := by
  have hw : Continuous (fun x => b+d*cosSeries a x) :=
    continuous_const.add (continuous_const.mul (series_cont a))
  have h := hu.potential_smooth.dy
  have he : radialWeight (fun x => b+d*cosSeries a x) f * dy u.φ =
      b • (f*dy u.φ) + d • (shape a*f*dy u.φ) := by
    funext s x y
    simp only [radialWeight,shape,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [mul_neg,mean_neg,radial_pair_project hu hf hw ht,he,
    mean_add ((hf.mul h).smul _) ((((shape_smooth a).mul hf).mul h).smul _) c ht,
    mean_smul,mean_smul]

def mixedForm (P : Profile) (c : Params) (u : Fields) (t : ℝ) :=
  mean c ((radialWeight (fun x => P.aE * P.densitySlope c x + P.lam/2) (fluct c u.n) +
    radialWeight (fun x => P.aQ * P.pvSlope c x) (fluct c (disturbance u))) * (-dy u.φ)) t

theorem mixed_form_identity (hu : Solution c u .stressFree) (P : Profile) (ht : 0 ≤ t) :
    2*mixedForm P c u t = (P.lam-2*(P.aE+P.aQ)*c.G)*flux c u t -
      2*P.aE*mean c (shape P.a*u.n*dy u.φ) t -
      2*P.aQ*mean c (shape P.b*disturbance u*dy u.φ) t := by
  have hn := hu.density_smooth
  have hq := smooth_disturbance hu
  have hv := hu.potential_smooth.dy.neg.cont
  have hU : (fun x => P.aE*P.densitySlope c x + P.lam/2) =
      (fun x => (-P.aE*c.G+P.lam/2)+P.aE*cosSeries P.a x) := by
    funext x; unfold Profile.densitySlope; ring
  have hV : (fun x => P.aQ*P.pvSlope c x) =
      (fun x => P.aQ*c.G+P.aQ*cosSeries P.b x) := by
    funext x; unfold Profile.pvSlope; ring
  have h1 : Continuous (fun x => (-P.aE*c.G+P.lam/2)+P.aE*cosSeries P.a x) :=
    continuous_const.add (continuous_const.mul (series_cont _))
  have h2 : Continuous (fun x => P.aQ*c.G+P.aQ*cosSeries P.b x) :=
    continuous_const.add (continuous_const.mul (series_cont _))
  unfold mixedForm
  rw [hU,hV,add_mul,regular_add
    ((radial_regular h1 (fluct_regular hn.cont c)).prod hv)
    ((radial_regular h2 (fluct_regular hq.cont c)).prod hv) c ht,
    mixed_split hu hn _ _ _ ht,mixed_split hu hq _ _ _ ht,disturbance_flux hu ht,flux,mean_neg]
  ring

end Master
end Transport.Proofs
