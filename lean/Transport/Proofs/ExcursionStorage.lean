/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionTests
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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

open Overshoot Clip

lemma primitive_pos (x : ℝ) : primitive (fun y => max y 0) x = (max x 0)^2/2 := by
  unfold primitive
  rcases le_total 0 x with hx|hx
  · have h : (∫ y in (0:ℝ)..x, max y 0) = ∫ y in (0:ℝ)..x, y :=
      intervalIntegral.integral_congr_Ioo_of_le hx fun _ hy => max_eq_left hy.1.le
    simp [h,integral_id,max_eq_left hx]
  · rw [intervalIntegral.integral_symm]
    have h : (∫ y in x..0, max y 0) = ∫ _ in x..0, (0:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hx fun _ hy => max_eq_right hy.2.le
    simp [h,max_eq_right hx]

lemma pos_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2/2) (max x 0) x := by
  have h := primitive_deriv (continuous_id.sup (continuous_const (y := (0:ℝ)))) x
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (primitive_pos y).symm)

/-- Differentiation through the physical integral requires a continuous
time derivative. Spatial differentiability of the positive part is unnecessary. -/
lemma time_deriv (hf : Regular f) (hg : Regular g) (c : Params) (ht : 0 < t)
    (hd : ∀ z > 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, HasDerivAt (fun s => f s x y) (g z x y) z) :
    HasDerivAt (mean c f) (mean c g t) t := by
  have hs : Icc 0 (t+1) ×ˢ cell c ⊆ slab := fun _ h => ⟨h.1.1,h.2.1,mem_univ _⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (cell_compact c)).exists_bound_of_continuousOn (hg.mono hs)
  have hi : IntegrableOn (fun _ : ℝ × ℝ => B) (cell c) :=
    continuousOn_const.integrableOn_compact (cell_compact c)
  have hv : Ioo 0 (t+1) ∈ 𝓝 t := Ioo_mem_nhds ht (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := sectionAt f)
    (F' := sectionAt g) (μ := volume.restrict (cell c)) (bound := fun _ => B) hv
    (by filter_upwards [hv] with z hz using
      (Layers.rect_int c (Subset.refl _) hf hz.1.le).aestronglyMeasurable)
    (Layers.rect_int c (Subset.refl _) hf ht.le)
    (Layers.rect_int c (Subset.refl _) hg ht.le).aestronglyMeasurable
    ((ae_restrict_mem (cell_compact c).measurableSet).mono
      fun p hp z hz => hB (z,p) ⟨Ioo_subset_Icc_self hz,hp⟩) hi
    ((ae_restrict_mem (cell_compact c).measurableSet).mono fun p hp z hz =>
      hd z hz.1 _ hp.1 p.2)
  rw [regular_mean_eq hg c ht.le]
  exact (h.2.div_const c.Ly).congr_of_eventuallyEq (by
    filter_upwards [hv] with z hz using regular_mean_eq hf c hz.1.le)

lemma rate_pos (hf : smooth f) (c : Params) (ht : 0 < t) :
    HasDerivAt (fun s => normSq c (pos f) s/2) (mean c (pos f * dt f) t) t := by
  have hp := pos_regular hf
  have h := time_deriv ((hp.prod hp).scale (1/2)) (hp.prod hf.dt.cont) c ht
    (fun z hz x hx y => by
      have he := (pos_derivative (f z x y)).comp z
        ((hf.hasDt hz.le hx y).hasDerivAt (Ici_mem_nhds hz))
      refine he.congr_of_eventuallyEq (Eventually.of_forall ?_)
      intro s
      simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,pos,Function.comp_apply]
      ring)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp only [normSq,mean_smul]; ring)

end Truncation

end Transport.Proofs
end
