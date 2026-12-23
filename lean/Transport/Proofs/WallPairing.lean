/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallLimits
public import Transport.Proofs.CoupledLoss
public import Transport.Proofs.MasterProjection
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



namespace WallLimits

lemma pairing {c : Params} {u : Fields} {T : ℝ} (hu : Solution c u .stressFree) (hT : 0 < T) :
    corr c u.ζ (force c u) T = -c.α*avg (mean c (Lifted.w c u * fluct c u.ζ)) T := by
  rw [corr,← avg_mul]
  unfold avg
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  have hz : smooth u.ζ := hu.potential_smooth.lap
  dsimp only
  rw [Master.force_pair hu hz ht.1,
    show fluct c u.φ - fluct c u.n = -Lifted.w c u from (neg_sub _ _).symm,
    mul_neg,mean_neg,mul_comm (fluct c u.ζ)]
  ring

lemma enstrophy_le {c : Params} {u : Fields} {T : ℝ} (hu : Solution c u .stressFree)
    (hT : 0 < T) :
    c.μ*avg (gradSq c u.ζ) T ≤ corr c u.ζ (force c u) T + normSq c u.ζ 0/(2*T) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hw := (hz.mul (force_smooth hu)).mean_cont c
  have hd := (grad_cont hz c).const_mul c.μ
  have he := integrate_rate (norm_cont hz c) ((hw.sub hd).const_mul 2)
    (fun _ ht => enstrophy_rate hu ht) hT
  change avg (fun t => 2*(mean c (u.ζ*force c u) t-c.μ*gradSq c u.ζ t)) T =
    (normSq c u.ζ T - normSq c u.ζ 0)/T at he
  rw [avg_mul,avg_sub hw hd hT,avg_mul,sub_div] at he
  rw [corr,show normSq c u.ζ 0/(2*T) = normSq c u.ζ 0/T/2 by ring]
  linarith only [he,div_nonneg (normSq_nonneg c u.ζ T) hT.le]

end WallLimits

theorem strain_coupled_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (T : ℝ) (hT : 0 < T) :
    let Z := avg (normSq c (fluct c u.ζ)) T
    let P := avg (gradSq c u.ζ) T
    let E := c.G*avg (flux c u) T + energy c u 0/T
    let B := -c.α*avg (mean c (Lifted.w c u * fluct c u.ζ)) T
    c.α*avg (normSq c (Lifted.w c u)) T ≤ E ∧
    c.D*P ≤ B + normSq c u.ζ 0/(2*T) ∧ B ≤ √c.α*√E*√Z := by
  intro Z P E B
  have hw := (perturbative_joint c u hu ha T hT).1
  have hn := avg_nonneg (normSq_nonneg c (Lifted.w c u)) hT
  rw [Real.sq_sqrt hn] at hw
  have hq := WallLimits.enstrophy_le hu hT
  rw [he,WallLimits.pairing hu hT] at hq
  refine ⟨(le_add_of_nonneg_right (mul_nonneg c.diff_pos.le (sq_nonneg _))).trans hw,hq,?_⟩
  unfold B
  rw [← WallLimits.pairing hu hT]
  have h := Coupled.force_bound hu hT
  rw [Skew.initial_eq,Real.sqrt_mul ha.le] at h
  exact (Coupled.corr_force hu hT).trans (mul_le_mul_of_nonneg_right h (rms_nonneg _ _ _))

end Transport.Proofs
end
