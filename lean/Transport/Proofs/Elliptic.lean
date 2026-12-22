/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.FluxPair
public import Transport.Proofs.ProjectedGap
public import Transport.Proofs.ProjectedParts
public import Transport.Proofs.PerturbationPV
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.Proofs.Skew

variable {c : Params} {u : Fields} {t T : ℝ} {f : Field}

def W (c : Params) (u : Fields) := fluct c u.φ - fluct c u.n
def Q (c : Params) (u : Fields) := fluct c u.ζ - fluct c u.n

lemma regW (hu : Solution c u .stressFree) : Regular (W c u) :=
  (fluct_regular hu.potential_smooth.cont c).diff (fluct_regular hu.density_smooth.cont c)

lemma regQ (hu : Solution c u .stressFree) : Regular (Q c u) :=
  (fluct_regular hu.potential_smooth.lap.cont c).diff (fluct_regular hu.density_smooth.cont c)

private lemma energy_gap (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    (1+π^2) * normSq c (fluct c u.φ) t + normSq c (dy u.φ) t ≤
      mean c ((fluct c u.φ - fluct c u.ζ) * fluct c u.φ) t := by
  have hp := hu.potential_smooth
  have hz : smooth u.ζ := hp.lap
  have hP := fluct_regular hp.cont c
  have hZ := fluct_regular hz.cont c
  have hx := projected_parts_x c hp.dx hp hu.zeroφ ht
  have hy := projected_parts_y hp.dy hp hu.periodicφ.dy hu.periodicφ ht
  have hx' := projected_mean c hp.dx.cont hp.dx.cont ht
  have hr := projected_radial_sharp c hp hu.zeroφ ht
  rw [sub_mul, regular_sub (hP.prod hP) (hZ.prod hP) c ht, ← projected_mean c hz.cont hp.cont ht]
  have h : u.ζ * fluct c u.φ = dx (dx u.φ) * fluct c u.φ + dy (dy u.φ) * fluct c u.φ :=
    add_mul _ _ _
  rw [h,regular_add (Regular.prod hp.dx.dx.cont hP) (Regular.prod hp.dy.dy.cont hP) c ht]
  unfold normSq at hr ⊢
  linarith only [hx,hy,hx',hr]

lemma elliptic (hu : Solution c u .stressFree) (ht : 0 < T) :
    rms c (dy u.φ) T ≤ skewConstant * rms c (W c u-Q c u) T := by
  let P := fluct c u.φ
  let U := fluct c u.φ - fluct c u.ζ
  let Y := dy u.φ
  have hp := hu.potential_smooth
  have hP : Regular P := fluct_regular hp.cont c
  have hU : Regular U := hP.diff (fluct_regular hp.lap.cont c)
  have hey : W c u-Q c u = U := by unfold W Q U; abel
  have h1 := (regular_norm_cont hP c).const_mul (1+π^2)
  have h2 := norm_cont hp.dy c
  have h3 := regular_mean_cont (hU.prod hP) c
  have hb := avg_mono (h1.add h2) h3 (fun _ h => energy_gap hu h.le) ht
  change avg (fun t => (1+π^2)*normSq c P t + normSq c Y t) T ≤ corr c U P T at hb
  rw [avg_add h1 h2 ht,avg_mul] at hb
  have he : (1+π^2)*(rms c P T)^2+(rms c Y T)^2 ≤ rms c U T*rms c P T := by
    rw [rms_sq c _ ht,rms_sq c _ ht]
    exact hb.trans (corr_le c hU hP ht)
  rw [hey]
  have hh := rms_nonneg c U T
  have hy := rms_nonneg c Y T
  rcases (rms_nonneg c P T).eq_or_lt with hz|hz
  · rw [← hz] at he
    have h0 : rms c Y T = 0 := by nlinarith
    change rms c Y T ≤ _
    rw [h0, skewConstant]
    positivity
  rw [skewConstant,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hz
  have hsq := sq_nonneg (√(1+π^2)*rms c P T - rms c Y T)
  rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity)] at hsq
  change rms c Y T * (2*√(1+π^2)) * rms c P T ≤ _
  linarith only [he,hsq]

lemma dy_project (hu : Solution c u .stressFree) (hf : smooth f) (ht : 0 ≤ t) :
    mean c (fluct c f * dy u.φ) t = mean c (f * dy u.φ) t := by
  have hp := hu.potential_smooth
  have he (g : Field) : mean c (g * fluct c (dy u.φ)) t = mean c (g * dy u.φ) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,fluct,Layers.around_zero hp hu.periodicφ ht (Ioo_subset_Icc_self hx),sub_zero]
  rw [← he f,projected_mean c hf.cont hp.dy.cont ht,he]

lemma flux_equal (hu : Solution c u .stressFree) (ht : 0 < T) :
    corr c (W c u) (dy u.φ) T = avg (flux c u) T ∧
    corr c (Q c u) (dy u.φ) T = avg (flux c u) T := by
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have h (f : Field) (hf : smooth f) (hz : ∀ t ≥ 0, mean c (f * dy u.φ) t = 0) :
      corr c (fluct c f - fluct c u.n) (dy u.φ) T = avg (flux c u) T := by
    unfold corr avg
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro t hT
    rw [sub_mul, regular_sub ((fluct_regular hf.cont c).prod hp.dy.cont)
      ((fluct_regular hn.cont c).prod hp.dy.cont) c hT.1.le,
      dy_project hu hf hT.1.le,dy_project hu hn hT.1.le,hz t hT.1.le,zero_sub,flux,mean_neg]
  refine ⟨h u.φ hp ?_, h u.ζ hp.lap (fun _ ht' => vorticity_no_flux hu ht')⟩
  intro t hT
  have hy := parts_y hp hp hu.periodicφ hu.periodicφ hT
  rw [mul_comm (dy u.φ)] at hy
  linarith only [hy]

theorem flux_bound (hu : Solution c u .stressFree) (ht : 0 < T) :
    avg (flux c u) T ≤ skewConstant * rms c (W c u) T * rms c (Q c u) T := by
  obtain ⟨hw,hq⟩ := flux_equal hu ht
  rw [← hw]
  exact flux_pair (regW hu) (regQ hu) hu.potential_smooth.dy.cont ht
    (by unfold skewConstant; positivity) (hw.trans hq.symm) (elliptic hu ht)

end Transport.Proofs.Skew
end
