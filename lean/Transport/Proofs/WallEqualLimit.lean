/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallAbsorption
public import Transport.Proofs.WallPairing
public import Transport.Proofs.Coefficients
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
open WallStrain
variable {c : Params} {u : Fields} {δ : ℝ}

lemma equal_strain_bound (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (ha : 0 < c.α) :
    let Z := limsup (avg (normSq c (fluct c u.ζ))) atTop
    let P := limsup (avg (gradSq c u.ζ)) atTop
    0 ≤ Z ∧ 0 ≤ P ∧ Upper (W c u) (√(2/(3*π))*(Z*P)^((1:ℝ)/4)) := by
  intro Z P
  obtain ⟨hz,hp⟩ := strain_equal_moments c u hu he ha
  have hZ : 0 ≤ Z := nonneg hz.1 (positive_mean (normSq_nonneg _ _))
  have hP : 0 ≤ P := nonneg hp.1 (positive_mean (gradSq_nonneg _ _))
  have hw := ((((majorant hz.1).mul (majorant hp.1)).sqrt).const_mul (2/(3*π))).sqrt
  have heq : √(2/(3*π)*√(Z*P)) = √(2/(3*π))*(Z*P)^((1:ℝ)/4) := by
    rw [Real.sqrt_mul (by positivity),← StrainWidth.quarter_sq (mul_nonneg hZ hP),
      Real.sqrt_sq (by positivity)]
  refine ⟨hZ,hP,?_⟩
  rw [← heq]
  refine WallLimits.upper ?_ hw (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  obtain ⟨_,_,hx,hy⟩ := wall_strain_time c u hu T hT
  apply Real.le_sqrt_of_sq_le
  refine (hx.trans hy).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (avg_nonneg (gradSq_nonneg _ _) hT)
    (le_trans (avg_nonneg (normSq_nonneg _ _) hT) (le_max_left _ _))

lemma cap_limit {f : ℝ → ℝ} {a : ℝ} (h : Upper f a) :
    Tendsto (fun t => max (f t) a) atTop (𝓝 a) := by
  have he := (majorant h.1).max (tendsto_const_nhds (x := a))
  simpa only [max_assoc,max_eq_right h.2.2] using he

lemma width_limit {w : ℝ} (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (hw : Upper (W c u) w) (hδ : layer δ) :
    Upper (c.nu (avg (flux c u))) (1/(2*δ)+δ^3*(w/c.D)^2/15) := by
  let q := u.ζ-u.n
  let b := Lifted.offset (-c.G) (Edge.profile (-c.G) δ)
  let A := Lifted.cost b-Lifted.endpoint c q b 0
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hp := hδ.1
  obtain ⟨⟨hb,hl,_⟩,_⟩ := from_lift c _ (channel_lift c u _ hu)
  have h1 := (((((cap_limit hw).div_const c.D).pow 2).const_mul (δ^3)).div_const 15).const_add
    (1/(2*δ))
  have h2 := h1.add ((zero A).div_const (c.D*c.G^2))
  simp only [zero_div,add_zero] at h2
  refine ⟨hb,hl,(limsup_le_limsup ?_ hl.isCoboundedUnder_le h2.isBoundedUnder_le).trans_eq
    h2.limsup_eq⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hend : Lifted.endpoint c q b T ≤ Lifted.cost b :=
    (pv_lift c u hu he _ _ (Edges.trace (-c.G) hδ) T hT).2 T
  have hn : 0 ≤ W c u T := Real.sqrt_nonneg _
  refine (strain_pv_window c u hu he δ hδ T hT).trans (add_le_add ?_ ?_)
  · gcongr
    exact le_max_left _ _
  · change (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/(T*c.D*c.G^2) ≤ A/T/(c.D*c.G^2)
    rw [show A/T/(c.D*c.G^2) = A/(T*c.D*c.G^2) by ring]
    exact div_le_div_of_nonneg_right (sub_le_sub hend le_rfl) (by positivity)

end WallLimits
open WallLimits

theorem strain_equal_limit (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    let Z := limsup (avg (normSq c (fluct c u.ζ))) atTop
    let P := limsup (avg (gradSq c u.ζ)) atTop
    let W := √(2/(3*π))*(Z*P)^((1:ℝ)/4)
    Upper (WallStrain.W c u) W ∧
    W/c.D ≤ √(1/(3*π))/2*(c.G/c.D)*c.R^((1:ℝ)/4) ∧
    ∀ δ, layer δ → Upper (c.nu (avg (flux c u))) (1/(2*δ)+δ^3*(W/c.D)^2/15) := by
  intro Z P W
  obtain ⟨hz,hp,hw⟩ := equal_strain_bound hu he ha
  obtain ⟨hZ,hP⟩ := strain_equal_moments c u hu he ha
  have hP' : c.D*P ≤ c.α*c.G^2/16 := by
    rw [← le_div_iff₀' c.diff_pos]
    exact hP.2.2.trans_eq (by ring)
  refine ⟨hw,?_,fun _ hδ => width_limit hu he hw hδ⟩
  unfold W
  rw [show 2/(3*π) = 2*(1/(3*π)) by ring]
  exact (strain_substitution c he ha Z P ⟨hz,hZ.2.2⟩ hp hP').1

end Transport.Proofs
end
