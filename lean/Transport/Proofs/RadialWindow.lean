/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialPrice
public import Transport.Proofs.RadialVariance
import Transport.Proofs.ChannelLift
import Transport.Proofs.Lift
import Mathlib.Topology.Order.LiminfLimsup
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

variable {A r : ℝ} {D : ℕ → ℕ → ℝ}

lemma rate_continuous (hu : Solution c u .stressFree) (r : ℝ) :
    ContinuousOn (rate c u r) (Ici 0) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  exact ((((flux_cont hu).const_mul (r^2*c.G)).sub
    ((grad_cont hu.density_smooth c).const_mul (c.D*r^2))).sub
    ((norm_cont hz c).const_mul c.μ)).add (work_cont hu r)

lemma window (hu : Solution c u .stressFree) (he : c.μ = c.D) (hb : 0 ≤ β)
    (hp : Weight.Admissible p) (hg : 0 ≤ γ)
    (hd : ∀ l : ℕ, 1 ≤ l → Weight.Dominates p γ (D l)) (hc : ModalBound c u A β r D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0, A*avg (flux c u) T ≤ γ*c.G^2/4 + C/T := by
  obtain ⟨K,hK,hv⟩ := variance_time hu he hp
  have hi := weighted_nonneg c u r 0
  refine ⟨γ*K+β*weighted c u r 0,by positivity,fun T hT => ?_⟩
  have hr := rate_continuous hu r
  have hbnd := avg_mono (((flux_cont hu).const_mul A).add (hr.const_mul β))
    ((continuous_variance hu hp).const_mul γ) (fun _ ht => bill_bound hu ht hb hp hg hd hc) hT
  change avg (fun t => A*flux c u t + β*rate c u r t) T ≤
    avg (fun t => γ*variance c u p t) T at hbnd
  rw [avg_add ((flux_cont hu).const_mul A) (hr.const_mul β) hT,avg_mul,avg_mul,avg_mul] at hbnd
  have heq : avg (rate c u r) T = (weighted c u r T - weighted c u r 0)/T := by
    rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      ((weighted_cont hu r).mono Icc_subset_Ici_self) (fun _ ht => weighted_deriv hu r ht.1)
      (time_int hr hT)]
  rw [heq] at hbnd
  have hresult := hbnd.trans (mul_le_mul_of_nonneg_left (hv T hT) hg)
  have hl := mul_nonneg hb (div_nonneg (weighted_nonneg c u r T) hT.le)
  simp only [div_eq_mul_inv] at hresult hl ⊢
  linarith only [hresult,hl]

theorem limit (hu : Solution c u .stressFree) (he : c.μ = c.D) (hb : 0 ≤ β)
    (hp : Weight.Admissible p) (hg : 0 ≤ γ)
    (hd : ∀ l : ℕ, 1 ≤ l → Weight.Dominates p γ (D l)) (hc : ModalBound c u A β r D) :
    A*limsup (avg (flux c u)) atTop ≤ γ*c.G^2/4 := by
  obtain ⟨C,_,hC⟩ := window hu he hb hp hg hd hc
  obtain ⟨_,hu',hl,_⟩ := from_lift c _ (channel_lift c u _ hu)
  obtain ⟨t,ht,htt⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hu'
  have hz : Tendsto (fun n => C/t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop htt
  have hx := hz.const_add (γ*c.G^2/4)
  rw [add_zero] at hx
  apply le_of_tendsto_of_tendsto (ht.const_mul A) hx
  filter_upwards [htt.eventually (eventually_gt_atTop 0)] with n hn
  exact hC _ hn

end Radial
end Transport.Proofs
