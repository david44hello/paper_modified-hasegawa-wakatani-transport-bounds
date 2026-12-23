/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionCeiling
public import Transport.Proofs.OvershootRate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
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

lemma Graph.gap {X Y : Field} (h : Graph c t F f X Y) :
    π^2*normSq c f t ≤ normSq c X t + normSq c Y t := by
  exact le_of_tendsto_of_tendsto (h.value.squares.const_mul _)
    (h.radial.squares.add h.circle.squares)
    (Eventually.of_forall fun n => poincare (h.tests n).1 (h.tests n).2.2 c h.value.time)

lemma exp_square (a t : ℝ) : Real.exp (-a*t)^2 = Real.exp (-(2*a)*t) := by
  rw [sq,← Real.exp_add]
  congr 1
  ring

lemma exp_integral {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0:ℝ), Real.exp (-a*t)) = 1/a := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha),mul_zero,Real.exp_zero,neg_div_neg_eq]

end Truncation
open Truncation

theorem excursion_poincare (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    π^2 * normSq c (Lifted.above c u) t ≤ Excursions.loss c u Excursions.upperPart t ∧
    π^2 * normSq c (Lifted.below c u) t ≤ Excursions.loss c u Excursions.lowerPart t ∧
    normSq c (Excursions.residual c u) t = 2*Excursions.stored c u t := by
  refine ⟨(upper hu ht).gap,(lower hu ht).gap,?_⟩
  let f := Lifted.above c u
  let g := Lifted.below c u
  have hf : Regular f := above_reg hu
  have hg : Regular g := below_reg hu
  have he : (f-g)*(f-g) = f*f+g*g := by
    funext s x y
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,f,g,Lifted.above,Lifted.below]
    rcases le_total (u.pv c s x y) 0 with h|h
    · rw [max_eq_right h]; ring
    · rw [max_eq_right (show -c.G-u.pv c s x y ≤ 0 by linarith [c.drop_pos])]; ring
  change mean c ((f-g)*(f-g)) t = 2*((mean c (f*f) t+mean c (g*g) t)/2)
  rw [he,regular_add (hf.prod hf) (hg.prod hg) c ht]
  ring

theorem excursion_integrals (c : Params) :
    let a := c.D*π^2
    let e := fun t => Real.exp (-a*t)
    MemLp e 1 (volume.restrict (Ioi 0)) ∧ MemLp e 2 (volume.restrict (Ioi 0)) ∧
    (∫ t in Ioi (0:ℝ), e t) = 1/a ∧ (∫ t in Ioi (0:ℝ), e t^2) = 1/(2*a) := by
  intro a e
  have ha : 0 < a := mul_pos c.diff_pos (sq_pos_of_pos Real.pi_pos)
  have hb := mul_pos (by norm_num : (0:ℝ) < 2) ha
  have hi : Integrable e (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) _
  have h2 : (fun t => e t ^ 2) = (fun t => Real.exp (-(2*a)*t)) := funext (exp_square a)
  refine ⟨memLp_one_iff_integrable.mpr hi,
    (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr ?_,exp_integral ha,?_⟩
  · rw [h2]
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) _
  · rw [h2]
    exact exp_integral hb

theorem initial_pv_monotone (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D)
    (hi : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, |dx (u.ζ-u.n) 0 x y| < c.G) :
    (∀ y, StrictMonoOn (fun x => u.pv c 0 x y) (Icc (0:ℝ) 1)) ∧
    ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c t x y ∈ Icc (-c.G) 0 := by
  have hq := pv_smooth hu
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hm (y : ℝ) : StrictMonoOn (fun x => u.pv c 0 x y) (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hq.radial le_rfl y)
    rw [interior_Icc]
    intro x hx
    have hc := Ioo_subset_Icc_self hx
    rw [((hq.hasDx le_rfl hc y).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
    have he : u.pv c = (u.ζ-u.n)-base c := by
      change u.ζ - (base c + u.n) = _
      rw [add_comm,← sub_sub]
    rw [he,dx_sub (hz.sub hu.density_smooth) (base_smooth c) le_rfl hc,base_dx c 0 hc]
    exact sub_pos.mpr (abs_lt.mp (hi x hx y)).1
  refine ⟨hm,pv_invariant c u hu he ?_⟩
  intro x hx y
  exact ⟨(pv_wall hu 0 le_rfl 0 (by simp) y).1.trans
    ((hm y).monotoneOn ⟨le_rfl,zero_le_one⟩ hx hx.1),
    ((hm y).monotoneOn hx ⟨zero_le_one,le_rfl⟩ hx.2).trans
      (pv_wall hu 0 le_rfl 1 (by simp) y).2⟩

end Transport.Proofs
end
