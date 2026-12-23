/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Combination
public import Transport.Proofs.CombinedRate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup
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

lemma radial_cont (hf : smooth f) (pf : PeriodicY c f) (a : Harmonics) :
    ContinuousOn (zonalGradient c f a) (Ici 0) := by
  have hs : smooth (Lifted.shifted f (offset a)) := hf.sub (lift_smooth a)
  refine ((grad_cont hs c).sub (projected_cont hf c)).congr ?_
  intro t ht
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (grad hf pf a ht).symm))

lemma zonal_cont (hu : Solution c u .stressFree) (P : Profile) : ContinuousOn (Z c u P) (Ici 0) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hc : ContinuousOn (fun t => Lifted.cost (zonal c u.ζ t)) (Ici 0) := by
    refine ((norm_cont hz c).sub (fluct_norm_cont hz c)).congr ?_
    intro t ht
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (mass c hz ht).symm)
  have hg : ContinuousOn (fun t => Lifted.cost (zonal c (dx u.ζ) t)) (Ici 0) := by
    refine ((grad_cont hz c).sub (projected_cont hz c)).congr ?_
    intro t ht
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (gradient_plain hz hu.periodicφ.lap ht).symm)
  have hn := radial_cont hu.density_smooth hu.periodicN P.a
  have hq := radial_cont (smooth_disturbance hu) (periodic_disturbance hu) P.b
  exact ((((hn.const_mul P.aE).add (hc.const_mul (P.aE*P.cφ))).add
    (hq.const_mul P.aQ)).add (hg.const_mul P.cζ)).const_mul c.D

lemma zonal_positive (c : Params) (u : Fields) (h : P.Valid) (t : ℝ) :
    0 ≤ Z c u P t := by
  have hc (g : ℝ → ℝ) : 0 ≤ Lifted.cost g :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  obtain ⟨he,hq,hφ,hζ,_⟩ := h
  exact mul_nonneg c.diff_pos.le (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg he (hc _)) (mul_nonneg (mul_nonneg he hφ) (hc _)))
      (mul_nonneg hq (hc _))) (mul_nonneg hζ (hc _)))

lemma edge_cont (hu : Solution c u .stressFree) (P : Profile) : ContinuousOn (B c u P) (Ici 0) :=
  ((functional_cont hu P).neg.sub continuousOn_const).congr fun _ ht => endpoint_identity hu P ht

lemma product_lower {g : Field} (hf : smooth f) (hg : smooth g) (c : Params) (ht : 0 ≤ t) :
    -2*mean c (f*g) t ≤ normSq c f t + normSq c g t := by
  have h := normSq_nonneg c (f+g) t
  rw [normSq,add_mul,mul_add,mul_add,mean_add ((hf.mul hf).add (hf.mul hg))
    ((hg.mul hf).add (hg.mul hg)) c ht,mean_add (hf.mul hf) (hf.mul hg) c ht,
    mean_add (hg.mul hf) (hg.mul hg) c ht,mul_comm g f] at h
  unfold normSq
  linarith only [h]

lemma disturbance_bound (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    normSq c (disturbance u) t ≤ 2*(normSq c u.ζ t+normSq c u.n t) := by
  have hf : smooth u.ζ := hu.potential_smooth.lap
  have hg := hu.density_smooth
  rw [disturbance,normSq,sub_mul,mul_sub,mul_sub,mean_sub ((hf.mul hf).sub (hf.mul hg))
    ((hg.mul hf).sub (hg.mul hg)) c ht,mean_sub (hf.mul hf) (hf.mul hg) c ht,
    mean_sub (hg.mul hf) (hg.mul hg) c ht,mul_comm u.n u.ζ]
  have hh := product_lower hf hg c ht
  unfold normSq at hh ⊢
  linarith only [hh]

end FullBalance

end Transport.Proofs
end
