/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Combination
public import Transport.Proofs.CombinedZonal
public import Transport.Proofs.UniformBounds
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

lemma functional_bound (hu : Solution c u .stressFree) (h : P.Valid) :
    ∃ U : ℝ, ∀ t ≥ 0, functional c P u t ≤ U := by
  obtain ⟨M,hm⟩ := uniform_bounds c u hu
  obtain ⟨he,hq,hφ,hζ,_⟩ := h
  refine ⟨P.aE*(3*M+normSq c (liftField P.a) 0 + P.cφ*M) +
    P.aQ*(9*M+normSq c (liftField P.b) 0) + P.cζ/2*M,?_⟩
  intro t ht
  obtain ⟨hE,hZ⟩ := hm t ht
  unfold energy at hE
  have hn : normSq c u.n t ≤ 2*M := by linarith only [hE, gradSq_nonneg c u.φ t]
  have hp : gradSq c u.φ t ≤ 2*M := by linarith only [hE, normSq_nonneg c u.n t]
  have hb (a : Harmonics) : normSq c (liftField a) t = normSq c (liftField a) 0 := rfl
  unfold functional
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ he) (mul_le_mul_of_nonneg_left ?_ hq))
    (mul_le_mul_of_nonneg_left hZ (by positivity))
  · linarith only [hn,hb P.a,product_lower (lift_smooth P.a) hu.density_smooth c ht,
      mul_le_mul_of_nonneg_left hp hφ]
  · linarith only [hZ,hn,hb P.b,disturbance_bound hu ht,
      product_lower (lift_smooth P.b) (smooth_disturbance hu) c ht]

end FullBalance
open FullBalance

theorem master_endpoint (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (P : Profile) (h : P.Valid) :
    ContinuousOn (Combination.Z c u P) (Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ Combination.Z c u P t) ∧
    ContinuousOn (Combination.B c u P) (Ici 0) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ≥ 0, |Combination.B c u P t| ≤ M) ∧
      ∀ T > 0, |(Combination.B c u P T - Combination.B c u P 0)/T| ≤ 2*M/T := by
  refine ⟨FullBalance.zonal_cont hu P,fun t _ => zonal_positive c u h t,edge_cont hu P,?_⟩
  obtain ⟨U,hU⟩ := functional_bound hu h
  let b := P.aE*Lifted.cost (Combination.offset P.a) + P.aQ*Lifted.cost (Combination.offset P.b)
  let M := |U| + |Master.reserve c P| + |b|
  have hb (t) (ht : 0 ≤ t) : |Combination.B c u P t| ≤ M := by
    rw [endpoint_identity hu P ht]
    change |-Master.functional c P u t - b| ≤ _
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_neg]
    apply abs_le.mpr
    constructor
    · linarith only [Master.functional_lower hu h ht,le_abs_self (Master.reserve c P),abs_nonneg U]
    · linarith only [hU t ht,le_abs_self U,abs_nonneg (Master.reserve c P)]
  refine ⟨M,by unfold M; positivity,hb,fun T hT => ?_⟩
  rw [abs_div,abs_of_pos hT,two_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb T hT.le) (hb 0 le_rfl))) hT.le

end Transport.Proofs
end
