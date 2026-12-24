/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterRate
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

variable {f g : Field} {a : Harmonics}
variable {G ε t : ℝ} {c : Params} {u : Fields}

variable {P : Profile}

lemma projected_cont (hf : smooth f) (c : Params) : ContinuousOn (projectedGrad c f) (Ici 0) :=
  (fluct_norm_cont hf.dx c).add (fluct_norm_cont hf.dy c)

lemma form_cont (hu : Solution c u .stressFree) (P : Profile) :
    ContinuousOn (P.form c u) (Ici 0) := by
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have hz : smooth u.ζ := hp.lap
  have hq := hz.sub hn
  have rn := fluct_regular hn.cont c
  have rp := fluct_regular hp.cont c
  have rz := fluct_regular hz.cont c
  have rq := fluct_regular hq.cont c
  have hu' : Continuous (fun x => P.aE * P.densitySlope c x + P.lam/2) :=
    (continuous_const.mul (continuous_const.add (series_cont P.a))).add continuous_const
  have hv' : Continuous (fun x => P.aQ * P.pvSlope c x) :=
    continuous_const.mul (continuous_const.add (series_cont P.b))
  have hr : Regular (radialWeight (fun x => P.aE * P.densitySlope c x + P.lam/2) (fluct c u.n) +
      radialWeight (fun x => P.aQ * P.pvSlope c x) (fluct c (u.ζ-u.n))) :=
    (radial_regular hu' rn).add (radial_regular hv' rq)
  have hv : Regular (-dy u.φ) := hp.dy.cont.neg
  have hE := ((((projected_cont hn c).const_mul c.D).add
    ((fluct_norm_cont hz c).const_mul (P.cφ*c.D))).add
    ((regular_mean_cont ((rn.diff (rp.scale P.cφ)).prod (rn.diff rp)) c).const_mul c.α)).const_mul P.aE
  have hZ := ((((projected_cont hz c).const_mul c.D).add
    ((projected_cont hp c).const_mul c.α)).add
    ((regular_mean_cont (rn.prod rz) c).const_mul c.α)).const_mul P.cζ
  exact ((((hE.add ((projected_cont hq c).const_mul (P.aQ*c.D))).add hZ).add
    ((variance_cont hu P).const_mul P.γ)).add ((regular_mean_cont (hr.prod hv) c).const_mul 2))

lemma functional_cont (hu : Solution c u .stressFree) (P : Profile) :
    ContinuousOn (functional c P u) (Ici 0) := by
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have hq := smooth_disturbance hu
  have hE := ((((norm_cont hn c).div_const 2).sub
    (((lift_smooth P.a).mul hn).mean_cont c |>.const_mul 2)).add
      ((grad_cont hp c).const_mul (P.cφ/2))).const_mul P.aE
  have hQ := (((norm_cont hq c).div_const 2).sub
    (((lift_smooth P.b).mul hq).mean_cont c |>.const_mul 2)).const_mul P.aQ
  exact (hE.add hQ).add ((norm_cont hp.lap c).const_mul (P.cζ/2))

lemma liftRate_cont (hu : Solution c u .stressFree) (a : Harmonics) (hf : smooth f) :
    ContinuousOn (liftRate c u a f) (Ici 0) :=
  ((((shape_smooth a).mul hf).mul hu.potential_smooth.dy).mean_cont c).neg.sub
    ((((shape_smooth a).mul hf.dx).mean_cont c).const_mul c.D)

lemma rate_cont (hu : Solution c u .stressFree) (P : Profile) :
    ContinuousOn (functionalRate c P u) (Ici 0) := by
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have hz : smooth u.ζ := hp.lap
  have hq := smooth_disturbance hu
  have hE := ((((hn.mul hn.dt).mean_cont c).sub ((liftRate_cont hu P.a hn).const_mul 2)).sub
    (((hp.mul hz.dt).mean_cont c).const_mul P.cφ)).const_mul P.aE
  have hQ := (((hq.mul hq.dt).mean_cont c).sub ((liftRate_cont hu P.b hq).const_mul 2)).const_mul P.aQ
  exact (hE.add hQ).add ((((hz.mul (force_smooth hu)).mean_cont c).sub
    ((grad_cont hz c).const_mul c.μ)).const_mul P.cζ)

lemma integrated_rate (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (h : P.Valid) {T : ℝ} (hT : 0 < T) :
    P.den c * avg (flux c u) T + avg (P.form c u) T +
      (functional c P u T - functional c P u 0)/T ≤
      c.D * P.cost + P.γ * avg (P.variance c u) T := by
  have ha := (flux_cont hu).const_mul (P.den c)
  have hb := form_cont hu P
  have hd := rate_cont hu P
  have hv := (variance_cont hu P).const_mul P.γ
  have hi := avg_mono ((ha.add hb).add hd) (continuousOn_const.add hv)
    (fun t ht => rate_bound hu he h ht) hT
  have hft : avg (functionalRate c P u) T = (functional c P u T - functional c P u 0)/T := by
    rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      ((functional_cont hu P).mono Icc_subset_Ici_self) (fun _ hx => rate_deriv hu he h hx.1)
      (time_int hd hT)]
  change avg (fun t => P.den c * flux c u t + P.form c u t + functionalRate c P u t) T ≤
    avg (fun t => c.D * P.cost + P.γ * P.variance c u t) T at hi
  rwa [avg_add (F := fun t => P.den c * flux c u t + P.form c u t) (ha.add hb) hd hT,
    avg_add ha hb hT,avg_mul,hft,
    avg_add continuousOn_const hv hT,avg_const _ hT,avg_mul] at hi

end Master
open Master

theorem master_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      P.den c * avg (flux c u) T + avg (P.form c u) T ≤
        c.D * P.cost + P.γ*c.G^2/4 + C/T := by
  obtain ⟨K,hK,hv⟩ := profile_variance c u hu he P h
  refine ⟨K + (|functional c P u 0| + |reserve c P|),by positivity,fun T hT => ?_⟩
  have hl := functional_lower hu h hT.le
  have hdiff : functional c P u 0 - functional c P u T ≤ |functional c P u 0| + |reserve c P| := by
    linarith only [hl,le_abs_self (functional c P u 0),le_abs_self (reserve c P)]
  have hdiv := div_le_div_of_nonneg_right hdiff hT.le
  rw [add_div]
  rw [← neg_sub,neg_div] at hdiv
  linarith only [integrated_rate hu he h hT,hdiv,hv T hT]

end Transport.Proofs
