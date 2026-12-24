/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionWindow
public import Transport.Proofs.ExcursionProjection
public import Transport.Defs.Variant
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


namespace Truncation
variable {c : Params} {u : Fields} {t : ℝ} {f g : Field} {F G : ℕ → Field}

open Excursions
variable {T : ℝ}

lemma variance (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    normSq c (fluct c (clipped c u)) t ≤ c.G^2/4 := by
  have hc := (regular hu).project c
  have hi := zonal_radial (hc.prod hc) c ht
  have hp : Weight.Admissible (fun _ => 1) := by
    refine ⟨continuousOn_const.integrableOn_Icc,
      ⟨1,Eventually.of_forall fun _ => ⟨zero_lt_one,le_rfl⟩⟩,?_⟩
    simp
  have h := (clipped_variance c u hu _ hp t ht).1
  have he := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hi.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const h
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using! he

lemma minkowski (hu : Solution c u .stressFree) (hT : 0 < T) :
    √(Variant.Q c u T) ≤ c.G/2 + rms c (fluct c (residual c u)) T := by
  let v := fluct c (u.pv c)
  let w := fluct c (residual c u)
  have hq : Regular (u.pv c) := (pv_smooth hu).cont
  have hw := residual_reg hu
  have h := rms_triangle c (hq.project c) (hw.project c) hT
  apply h.trans
  refine add_le_add ?_ le_rfl
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg c.drop_pos.le (by norm_num),?_⟩
  have he : u.pv c-residual c u = clipped c u := by
    funext s x y
    exact sub_eq_of_eq_add (Truncation.split _ (u.pv c s x y) c.drop_pos).2
  have h1 : ∀ t > 0, normSq c (v-w) t ≤ c.G^2/4 := by
    intro t ht
    refine le_trans (le_of_eq ?_) (variance hu ht.le)
    rw [← he]
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,Pi.sub_apply,v,w,fluct_sub_eq c hq hw ht.le (Ioo_subset_Icc_self hx)]
  have hh := (avg_mono (regular_norm_cont ((hq.project c).diff (hw.project c)) c)
    (continuousOn_const (c := c.G^2/4)) h1 hT).trans_eq (avg_const _ hT)
  change avg (normSq c (v-w)) T ≤ _
  exact hh.trans_eq (by ring)

lemma residual_rms (hu : Solution c u .stressFree) (hT : 0 < T) :
    rms c (fluct c (residual c u)) T ≤ √(avg (loss c u residualPart) T)/c.κ := by
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  have h := avg_mono ((regular_norm_cont ((residual_reg hu).project c) c).const_mul (c.κ^2))
    (loss_cont hu) (fun t ht => (excursion_projection c u hu t ht.le).1.trans
      (excursion_projection c u hu t ht.le).2) hT
  rw [avg_mul] at h
  rw [le_div_iff₀' hk]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,rms_sq c _ hT]
  exact h

end Truncation

open Truncation

theorem excursion_ceiling (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let R := √(avg (normSq c (fluct c (Excursions.residual c u))) T)
    let C := Excursions.stored c u 0
    let B := c.d*√((c.G*avg (flux c u) T + energy c u 0/T)/c.D) + √(C/(c.μ*T))/c.κ
    R ≤ B ∧ √(Variant.Q c u T) ≤ c.G/2 + R ∧ √(Variant.Q c u T) ≤ c.G/2 + B := by
  intro R C B
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  have hd : 0 ≤ c.d := by have := c.visc_pos; unfold Params.d; positivity
  have hy : √(avg (gradSq c u.n) T) ≤ √((c.G*avg (flux c u) T + energy c u 0/T)/c.D) :=
    Real.sqrt_le_sqrt ((le_div_iff₀' c.diff_pos).mpr (perturbation_window c u hu T hT).2)
  have hr : R ≤ B := by
    refine (residual_rms hu hT).trans ?_
    refine (div_le_div_of_nonneg_right (excursion_window c u hu T hT).2.2.2.2 hk.le).trans ?_
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left hy hd) le_rfl)
    unfold Params.d C
    ring
  have hm := Truncation.minkowski hu hT
  exact ⟨hr,hm,hm.trans (add_le_add le_rfl hr)⟩

end Transport.Proofs
end
