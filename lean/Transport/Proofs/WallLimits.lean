/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExactVorticity
public import Transport.Proofs.StrainSubstitution
public import Transport.Proofs.SharedEndpoint
public import Transport.Proofs.WallProjected
public import Transport.Proofs.PerturbSteps
public import Transport.Proofs.Lift
public import Transport.Proofs.EdgeGeometry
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

variable {ι : Type} {l : Filter ι} {f g : ι → ℝ} {a : ℝ}

/-- The maximum with the limiting upper value is a convergent
pointwise majorant. Different factors can have different maximizing windows. -/
lemma majorant (hb : IsBoundedUnder (· ≤ ·) l f) :
    Tendsto (fun i => max (f i) (limsup f l)) l (𝓝 (limsup f l)) := by
  apply tendsto_order.mpr
  constructor
  · intro b h
    exact Eventually.of_forall fun _ => h.trans_le (le_max_right _ _)
  · intro b h
    exact (eventually_lt_of_limsup_lt h hb).mono fun _ hi => max_lt hi h

lemma majorizes (f : ι → ℝ) (l : Filter ι) (i : ι) :
    f i ≤ max (f i) (limsup f l) := le_max_left _ _

variable [NeBot l]

lemma upper (h : ∀ᶠ i in l, f i ≤ g i) (hg : Tendsto g l (𝓝 a))
    (hn : ∀ᶠ i in l, 0 ≤ f i) :
    IsBoundedUnder (· ≤ ·) l f ∧ IsBoundedUnder (· ≥ ·) l f ∧ limsup f l ≤ a := by
  have hl : IsBoundedUnder (· ≥ ·) l f := ⟨0,hn⟩
  have hu := hg.isBoundedUnder_le
  obtain ⟨b,hb⟩ := hu
  have hh : ∀ᶠ i in l, f i ≤ b :=
    (h.and (show ∀ᶠ i in l, g i ≤ b from hb)).mono fun _ hi => hi.1.trans hi.2
  exact ⟨⟨b,hh⟩,hl,
    (limsup_le_limsup h hl.isCoboundedUnder_le hg.isBoundedUnder_le).trans_eq hg.limsup_eq⟩

lemma nonneg (hb : IsBoundedUnder (· ≤ ·) l f) (hn : ∀ᶠ i in l, 0 ≤ f i) :
    0 ≤ limsup f l := by
  apply le_limsup_of_le hb
  intro b h
  obtain ⟨_,hi,hb'⟩ := (hn.and h).exists
  exact hi.trans hb'

lemma zero (a : ℝ) : Tendsto (fun T : ℝ => a/T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

lemma positive_mean {F : ℝ → ℝ} (h : ∀ t, 0 ≤ F t) :
    ∀ᶠ T in atTop, 0 ≤ avg F T := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT using avg_nonneg h hT

end WallLimits
open WallLimits

theorem strain_equal_moments (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    Upper (avg (normSq c (fluct c u.ζ))) (c.G^2/4) ∧
    Upper (avg (gradSq c u.ζ)) (c.α*c.G^2/(16*c.D)) := by
  obtain ⟨C,_,hc⟩ := pv_equal c u hu he
  have hd := c.diff_pos
  have hz := ((zero C).const_add (c.G^2/4)).add ((zero (normSq c u.ζ 0)).div_const c.α)
  have hp := ((((zero C).const_add (c.G^2/4)).const_mul (c.α/4)).add
    ((zero (normSq c u.ζ 0)).div_const 2)).div_const c.D
  simp only [zero_div,add_zero] at hz hp
  rw [show c.α/4*(c.G^2/4)/c.D = c.α*c.G^2/(16*c.D) by ring] at hp
  constructor
  · refine WallLimits.upper ?_ hz (positive_mean (normSq_nonneg _ _))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    refine (vorticity_bounds c u hu ha T hT).1.trans (add_le_add (hc T hT) ?_)
    exact le_of_eq (by ring)
  · refine WallLimits.upper ?_ hp (positive_mean (gradSq_nonneg _ _))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [le_div_iff₀' hd,← he]
    refine (vorticity_bounds c u hu ha T hT).2.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (hc T hT) (by positivity)) (le_of_eq (by ring))

end Transport.Proofs
end
