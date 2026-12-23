/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Combination
public import Transport.Proofs.CombinedTraces
public import Transport.Proofs.WeakBalances
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


namespace FullBalance
open Master Combination
variable {c : Params} {u : Fields} {t : ℝ} {f : Field} {P : Profile} {a : Harmonics} {T : ℝ}

lemma gradient_identity (hf : smooth f) (pf : PeriodicY c f) (ha : harmonicsValid a) (ht : 0 ≤ t) :
    projectedGrad c f t + zonalGradient c f a t + 2*mean c (shape a * dx f) t =
      gradSq c f t + cosCost a := by
  have hx := RadialEnergy.split_norm c hf.dx ht (series_cont a).integrableOn_Icc
    ((series_cont a).pow 2).integrableOn_Icc
  have he : normSq c (fluct c (dy f)) t = normSq c (dy f) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,proj_dy hf pf ht (Ioo_subset_Icc_self hx)]
  have hh := WeakLift.shifted_norm c hf.dx (series_cont a).integrableOn_Icc
    ((series_cont a).pow 2).integrableOn_Icc ht
  rw [hx,show Lifted.cost (cosSeries a) = cosCost a from series_cost ha] at hh
  rw [projectedGrad,he,gradSq,Pi.add_apply,zonalGradient]
  change _ + _ + 2*mean c (radialWeight (cosSeries a) (dx f)) t = _
  linarith only [hh]

lemma gradient_plain (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) :
    gradSq c f t = projectedGrad c f t + Lifted.cost (zonal c (dx f) t) := by
  have he : normSq c (fluct c (dy f)) t = normSq c (dy f) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,proj_dy hf pf ht (Ioo_subset_Icc_self hx)]
  rw [projectedGrad,he,gradSq,Pi.add_apply,mass c hf.dx ht]
  ring

lemma full (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (h : P.Valid) (ht : 0 < t) :
    P.den c * flux c u t + Z c u P t + P.form c u t + functionalRate c P u t =
      c.D * P.cost + P.γ * P.variance c u t := by
  obtain ⟨_,_,_,_,_,ha,hb,_,_⟩ := h
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have h1 := congrArg (fun x => P.aE*c.D*x)
    (gradient_identity hu.density_smooth hu.periodicN ha ht.le)
  have h2 := congrArg (fun x => P.aQ*c.D*x)
    (gradient_identity (smooth_disturbance hu) (periodic_disturbance hu) hb ht.le)
  have h3 := congrArg (fun x => P.aE*P.cφ*c.D*x) (mass c hz ht.le)
  have h4 := congrArg (fun x => P.cζ*c.D*x) (gradient_plain hz hu.periodicφ.lap ht.le)
  have h5 := congrArg (fun x => P.aE*x) (force_kinetic hu ht P.cφ)
  have h6 := mixed_form_identity hu P ht.le
  rw [functionalRate,density_balance hu ht,kinetic_balance hu ht,disturbance_balance hu he ht,
    force_vorticity hu ht,he,Profile.den,Profile.cost]
  unfold Profile.form liftRate Z
  unfold mixedForm at h6
  unfold disturbance at h6 h2 ⊢
  linarith only [h1,h2,h3,h4,h5,h6]

lemma endpoint_identity (hu : Solution c u .stressFree) (P : Profile) (ht : 0 ≤ t) :
    B c u P t = -functional c P u t -
      (P.aE*Lifted.cost (offset P.a) + P.aQ*Lifted.cost (offset P.b)) := by
  rw [B,Lifted.densityEnd,WeakLift.endpoint_eq c hu.density_smooth (offset_cont _).continuousOn ht,
    WeakLift.endpoint_eq c (f := u.ζ-u.n) (smooth_disturbance hu) (offset_cont _).continuousOn ht,
    functional,Variant.K]
  have he (a : Harmonics) (v : Field) : radialWeight (offset a) v = liftField a*v := rfl
  rw [he,he]
  unfold disturbance
  ring

end FullBalance
open FullBalance

theorem master_kinetic (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (t : ℝ) (ht : 0 < t) :
    let n := fluct c u.n
    let φ := fluct c u.φ
    let w := Lifted.w c u
    let b := P.aE*(P.cφ-1)
    HasDerivAt (fun s => b*Variant.K c u s)
      (b*(-c.D*normSq c u.ζ t + c.α*mean c (φ*w) t)) t ∧
    P.aE+b = P.aE*P.cφ ∧
    P.aE*c.α*normSq c w t - b*c.α*mean c (φ*w) t =
      P.aE*c.α*mean c ((n-P.cφ • φ)*w) t ∧
    P.aE*c.G + P.aQ*c.G - P.lam = P.den c := by
  intro n φ w b
  have hk := (kinetic_density_tests c u hu t ht).1
  rw [he] at hk
  refine ⟨hk.const_mul b,by unfold b; ring,?_,by unfold Profile.den; ring⟩
  have hn : Regular n := fluct_regular hu.density_smooth.cont c
  have hp : Regular φ := fluct_regular hu.potential_smooth.cont c
  have hw : Regular w := hn.diff hp
  have heq : n-P.cφ • φ = w-(P.cφ-1) • φ := by
    change n-P.cφ • φ = n-φ-(P.cφ-1) • φ
    rw [sub_smul,one_smul]
    abel
  rw [heq,sub_mul,smul_mul_assoc,regular_sub (hw.prod hw) ((hp.prod hw).scale _) c ht.le,mean_smul]
  unfold b normSq
  ring

theorem master_balance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (Combination.B c u P)
      (P.den c * flux c u t + Combination.Z c u P t + P.form c u t -
        (c.D*P.cost + P.γ*P.variance c u t)) t := by
  have hd := ((Master.rate_deriv hu he h ht).neg).sub_const
    (P.aE*Lifted.cost (Combination.offset P.a) + P.aQ*Lifted.cost (Combination.offset P.b))
  rw [show P.den c * flux c u t + Combination.Z c u P t + P.form c u t -
      (c.D*P.cost + P.γ*P.variance c u t) = -Master.functionalRate c P u t by
    linarith only [FullBalance.full hu he h ht]]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using endpoint_identity hu P (le_of_lt hs)

end Transport.Proofs
end
