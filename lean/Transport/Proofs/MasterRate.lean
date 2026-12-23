/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterProjection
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

def functional (c : Params) (P : Profile) (u : Fields) (t : ℝ) :=
  P.aE * (normSq c u.n t / 2 - 2*mean c (liftField P.a*u.n) t + P.cφ/2*gradSq c u.φ t) +
  P.aQ * (normSq c (disturbance u) t/2 - 2*mean c (liftField P.b*disturbance u) t) +
  P.cζ/2 * normSq c u.ζ t

def functionalRate (c : Params) (P : Profile) (u : Fields) (t : ℝ) :=
  P.aE * (mean c (u.n*dt u.n) t - 2*liftRate c u P.a u.n t - P.cφ*mean c (u.φ*dt u.ζ) t) +
  P.aQ * (mean c (disturbance u*dt (disturbance u)) t - 2*liftRate c u P.b (disturbance u) t) +
  P.cζ * (mean c (u.ζ*force c u) t - c.μ*gradSq c u.ζ t)

theorem rate_deriv (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (h : P.Valid) (ht : 0 < t) :
    HasDerivAt (functional c P u) (functionalRate c P u t) t := by
  obtain ⟨_,_,_,_,_,ha,hb,_,_⟩ := h
  have hn := ((norm_deriv hu.density_smooth c ht).div_const 2).sub
    ((lift_density hu ha ht).const_mul 2)
  have hp := (grad_deriv hu.potential_smooth hu.periodicφ hu.zeroφ ht).const_mul (P.cφ/2)
  have hq := ((norm_deriv (smooth_disturbance hu) c ht).div_const 2).sub
    ((lift_pv hu he hb ht).const_mul 2)
  have hz := (enstrophy_rate hu ht).const_mul (P.cζ/2)
  convert! (((hn.add hp).const_mul P.aE).add (hq.const_mul P.aQ)).add hz using 1
  unfold functionalRate Fields.ζ
  ring

theorem rate_bound (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (h : P.Valid) (ht : 0 < t) :
    P.den c * flux c u t + P.form c u t + functionalRate c P u t ≤
      c.D * P.cost + P.γ * P.variance c u t := by
  obtain ⟨hE,hQ,hφ,hζ,_,ha,hb,_,_⟩ := h
  have hd := c.diff_pos
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have h1 := mul_le_mul_of_nonneg_left (grad_shift hu.density_smooth c ha ht.le)
    (mul_nonneg hE hd.le)
  have h2 := mul_le_mul_of_nonneg_left (grad_shift (smooth_disturbance hu) c hb ht.le)
    (mul_nonneg hQ hd.le)
  have h3 := mul_le_mul_of_nonneg_left (projected_le c hz.cont ht.le)
    (mul_nonneg (mul_nonneg hE hφ) hd.le)
  have h4 := mul_le_mul_of_nonneg_left (grad_project hz c ht.le) (mul_nonneg hζ hd.le)
  have h5 := congrArg (fun x => P.aE*x) (force_kinetic hu ht P.cφ)
  have h6 := mixed_form_identity hu P ht.le
  rw [functionalRate,density_balance hu ht,kinetic_balance hu ht,disturbance_balance hu he ht,
    force_vorticity hu ht,he,Profile.den,Profile.cost]
  unfold Profile.form liftRate
  unfold mixedForm at h6
  unfold disturbance at h6 h2 ⊢
  linarith only [h1,h2,h3,h4,h5,h6]

lemma shifted_floor (hf : smooth f) (a : Harmonics) (c : Params) (ht : 0 ≤ t) :
    -2*normSq c (liftField a) t ≤ normSq c f t / 2 - 2*mean c (liftField a*f) t := by
  let b := liftField a
  have hb := lift_smooth a
  have h := normSq_nonneg c (f - (2:ℝ) • b) t
  have hs : smooth ((2:ℝ) • b) := hb.smul _
  rw [normSq,sub_mul,mul_sub,mul_sub,mean_sub ((hf.mul hf).sub (hf.mul hs))
    ((hs.mul hf).sub (hs.mul hs)) c ht,mean_sub (hf.mul hf) (hf.mul hs) c ht,
    mean_sub (hs.mul hf) (hs.mul hs) c ht,mul_comm f ((2:ℝ) • b),
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mean_smul,mean_smul,mean_smul] at h
  unfold b at h
  unfold normSq
  linarith only [h]

def reserve (c : Params) (P : Profile) :=
  2*P.aE*normSq c (liftField P.a) 0 + 2*P.aQ*normSq c (liftField P.b) 0

theorem functional_lower (hu : Solution c u .stressFree) (h : P.Valid) (ht : 0 ≤ t) :
    -reserve c P ≤ functional c P u t := by
  obtain ⟨hE,hQ,hφ,hζ,_,_,_,_,_⟩ := h
  have h1 := mul_le_mul_of_nonneg_left (shifted_floor hu.density_smooth P.a c ht) hE
  have h2 := mul_le_mul_of_nonneg_left (shifted_floor (smooth_disturbance hu) P.b c ht) hQ
  have hb (a : Harmonics) : normSq c (liftField a) t = normSq c (liftField a) 0 := rfl
  rw [hb] at h1 h2
  unfold reserve functional
  linarith only [h1,h2,mul_nonneg (mul_nonneg hE hφ) (gradSq_nonneg c u.φ t),
    mul_nonneg hζ (normSq_nonneg c u.ζ t)]

end Master
end Transport.Proofs
