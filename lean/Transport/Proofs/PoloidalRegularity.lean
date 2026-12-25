/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Poloidal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport.Proofs.Channel

variable {c : Params} {f : Field} {x t : ℝ} {m : ℤ}

private def integrand (c : Params) (f : Field) (t : ℝ) (m : ℤ) (x y : ℝ) :=
  fourier (-m) (y : AddCircle c.Ly) * (f t x y : ℂ)

private theorem coef_int (c : Params) (f : Field) (t : ℝ) (m : ℤ) (x : ℝ) :
    yCoef c f t m x =
      ((1 / c.Ly : ℝ) : ℂ) * ∫ y in Icc (0:ℝ) c.Ly, integrand c f t m x y := by
  rw [yCoef, fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le c.period_pos.le]
  rfl

private theorem integrable_y (hf : smooth f) (c : Params) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (m : ℤ) :
    IntegrableOn (integrand c f t m x) (Icc 0 c.Ly) := by
  exact (((map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' c.Ly)).mul
    (Complex.continuous_ofReal.comp (hf.around ht hx))).integrableOn_Icc

private theorem uniform_y (hf : smooth f) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    ∃ B : ℝ, ∀ y ∈ Icc 0 c.Ly, ∀ x ∈ Icc (0:ℝ) 1, ‖integrand c f t m x y‖ ≤ B := by
  obtain ⟨B,h⟩ := (cell_compact c).exists_bound_of_continuousOn (hf.slice c ht)
  refine ⟨B,fun y hy x hx => ?_⟩
  rw [integrand,norm_mul,fourier_apply,Circle.norm_coe,one_mul,Complex.norm_real]
  exact h (x,y) ⟨hx,hy⟩

theorem y_cont (hf : smooth f) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    ContinuousOn (yCoef c f t m) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := uniform_y hf c ht m
  intro x hx
  rw [ContinuousWithinAt, show yCoef c f t m = _ from funext (coef_int c f t m)]
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (continuousOn_const.integrableOn_Icc) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz using
      (integrable_y hf c ht hz m).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ae_restrict_mem measurableSet_Icc).mono (fun y hy => hB y hy z hz)
  · apply Eventually.of_forall
    intro y
    exact (Complex.continuous_ofReal.comp_continuousOn (hf.radial ht y)).const_mul
      (fourier (-m) (y : AddCircle c.Ly)) x hx

theorem y_dx (hf : smooth f) (c : Params) (ht : 0 ≤ t) (m : ℤ)
    (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (yCoef c f t m) (yCoef c (dx f) t m x) x := by
  obtain ⟨B,hB⟩ := uniform_y hf.dx c ht m
  have hv : Ioo (0:ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hi : IntegrableOn (fun _ : ℝ => B) (Icc 0 c.Ly) := continuousOn_const.integrableOn_Icc
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := integrand c f t m)
    (F' := integrand c (dx f) t m) (μ := volume.restrict (Icc 0 c.Ly)) (bound := fun _ => B)
    hv (by filter_upwards [hv] with z hz using
      (integrable_y hf c ht (Ioo_subset_Icc_self hz) m).aestronglyMeasurable)
    (integrable_y hf c ht (Ioo_subset_Icc_self hx) m)
    (integrable_y hf.dx c ht (Ioo_subset_Icc_self hx) m).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy z hz => hB y hy z (Ioo_subset_Icc_self hz))
    hi (Eventually.of_forall fun y z hz =>
      ((hf.hasDx ht (Ioo_subset_Icc_self hz) y).hasDerivAt (Icc_mem_nhds hz.1 hz.2)).ofReal_comp.const_mul
        (fourier (-m) (y : AddCircle c.Ly)))
  rw [show yCoef c f t m = _ from funext (coef_int c f t m),coef_int]
  exact h.2.const_mul _

end Transport.Proofs.Channel
