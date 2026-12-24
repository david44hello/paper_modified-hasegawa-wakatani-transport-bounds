/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionInitial
import Mathlib.Algebra.QuadraticDiscriminant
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
variable {p : ℝ → ℝ} {M : ℝ}

lemma weighted_add (hp : Weight.Admissible p) (hf : Regular f) (hg : Regular g)
    (c : Params) (ht : 0 ≤ t) :
    mean c (radialWeight p (f+g)) t =
      mean c (radialWeight p f) t + mean c (radialWeight p g) t := by
  rw [Radial.mean_eq,Radial.mean_eq,Radial.mean_eq,
    ← integral_add (Radial.product_int hp hf c ht) (Radial.product_int hp hg c ht)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp only [zonal,Pi.add_apply,intervalIntegral.integral_add
    ((regular_slice hf ht hx).intervalIntegrable _ _) ((regular_slice hg ht hx).intervalIntegrable _ _),
    add_div,mul_add]

lemma weighted_scale (c : Params) (p : ℝ → ℝ) (f : Field) (t a : ℝ) :
    mean c (radialWeight p (a • f)) t = a * mean c (radialWeight p f) t := by
  rw [← mean_smul]
  apply mean_congr
  intro x _ y
  simp only [Pi.smul_apply,smul_eq_mul,radialWeight]
  ring

lemma weighted_norm (hp : Weight.Admissible p) (f : Field) (c : Params) (t : ℝ) :
    0 ≤ mean c (radialWeight p (f*f)) t := by
  rw [Radial.mean_eq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Radial.positive_ae hp] with x hx
  exact mul_nonneg hx (WallEstimate.zonal_sq c f t x)

lemma weighted_bound (hp : Weight.Admissible p) (hM : ∀ᵐ x ∂Radial.interval, p x ∈ Icc 0 M)
    (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    mean c (radialWeight p (f*f)) t ≤ M*normSq c f t := by
  rw [Radial.mean_eq,normSq,mean,Radial.interval_eq,← integral_const_mul]
  apply integral_mono_ae (Radial.product_int hp (hf.prod hf) c ht)
    ((zonal_radial (hf.prod hf) c ht).integrableOn_Icc.const_mul M)
  filter_upwards [hM] with x hx
  exact mul_le_mul_of_nonneg_right hx.2 (WallEstimate.zonal_sq c f t x)

lemma quadratic (hp : Weight.Admissible p) (hf : Regular f) (hg : Regular g)
    (c : Params) (ht : 0 ≤ t) (a : ℝ) :
    mean c (radialWeight p ((a • f+g)*(a • f+g))) t =
      (a*a)*mean c (radialWeight p (f*f)) t +
      (2*a)*mean c (radialWeight p (f*g)) t + mean c (radialWeight p (g*g)) t := by
  have he : (a • f+g)*(a • f+g) = (a*a) • (f*f)+(2*a) • (f*g)+g*g := by
    funext s x y
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
    ring
  have ha := (hf.prod hf).scale (a*a)
  have hb := (hf.prod hg).scale (2*a)
  have hi : Regular ((a*a) • (f*f)+(2*a) • (f*g)) := ha.add hb
  rw [he,weighted_add hp hi (hg.prod hg) c ht,weighted_add hp ha hb c ht,
    weighted_scale,weighted_scale]

lemma weighted_cauchy (hp : Weight.Admissible p) (hf : Regular f) (hg : Regular g)
    (c : Params) (ht : 0 ≤ t) :
    mean c (radialWeight p (f*g)) t ^ 2 ≤
      mean c (radialWeight p (f*f)) t * mean c (radialWeight p (g*g)) t := by
  have h (a : ℝ) : 0 ≤ mean c (radialWeight p (f*f)) t * (a*a) +
      (2*mean c (radialWeight p (f*g)) t)*a + mean c (radialWeight p (g*g)) t := by
    have hh := weighted_norm hp (a • f+g) c t
    rw [quadratic hp hf hg c ht a] at hh
    linarith only [hh]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

end Truncation

end Transport.Proofs
end
