/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeakRadial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs

namespace WeakLift
open Lifted
variable {A t T : ℝ} {c : Params} {u : Fields} {τ d p b : ℝ → ℝ} {f : Field}

lemma shifted_norm (c : Params) (hf : smooth f) (hp : IntegrableOn p (Icc 0 1))
    (hs : IntegrableOn (fun x => p x^2) (Icc 0 1)) (ht : 0 ≤ t) :
    normSq c (f-radial p) t =
      normSq c f t - 2 * mean c (radialWeight p f) t + cost p := by
  have hc := c.period_pos
  have h1 := (zonal_radial (hf.mul hf).cont c ht).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h2 := (product_int hp (zonal_radial hf.cont c ht)).const_mul 2
  have h3 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hs
  rw [weight_eq,normSq,normSq,cost,mean,mean,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub h1 h2,← intervalIntegral.integral_add (h1.sub h2) h3]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  have hy := hf.around ht (Ioo_subset_Icc_self hx)
  have ha : IntervalIntegrable (fun y => f t x y * f t x y) volume 0 c.Ly :=
    (hy.mul hy).intervalIntegrable _ _
  have hb := (hy.const_mul (2*p x)).intervalIntegrable (μ := volume) 0 c.Ly
  have he : ((f - radial p) * (f - radial p)) t x =
      (fun y => f t x y*f t x y - 2*p x*f t x y + p x^2) := by
    funext y
    simp only [Pi.mul_apply,Pi.sub_apply,radial]
    ring
  unfold zonal
  rw [he]
  simp only [Pi.mul_apply]
  rw [intervalIntegral.integral_add (ha.sub hb) intervalIntegrable_const,
    intervalIntegral.integral_sub ha hb,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

lemma gradient_eq (c : Params) (hf : smooth f) (h : Trace A τ d) (ht : 0 ≤ t) :
    gradient c f (Lifted.slope A d) t = gradSq c f t -
      2 * mean c (radialWeight (Lifted.slope A d) (dx f)) t + (cost d - A^2) := by
  rw [gradient,shifted_norm c hf.dx (int_slope h) (slope_square h).1 ht,(slope_square h).2,
    gradSq,Pi.add_apply]
  ring

lemma endpoint_eq (c : Params) (hf : smooth f) (hb : ContinuousOn b (Icc 0 1)) (ht : 0 ≤ t) :
    endpoint c f b t =
      2*mean c (radialWeight b f) t - normSq c f t/2 - cost b := by
  let a (x : ℝ) := 2*b x
  have ha : ContinuousOn a (Icc 0 1) := hb.const_mul 2
  have hc : cost a = 4*cost b := by
    unfold cost
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    unfold a
    ring
  have he : shifted f b - radial b = f - radial a := by
    funext s x y
    simp only [shifted,Pi.sub_apply,a,radial]
    ring
  have hm : radialWeight a f = (2:ℝ) • radialWeight b f := by
    funext s x y
    simp only [Pi.smul_apply,smul_eq_mul,radialWeight,a,mul_assoc]
  rw [endpoint,he,shifted_norm c hf ha.integrableOn_Icc (ha.pow 2).integrableOn_Icc ht,hc,hm,
    mean_smul]
  ring

lemma shifted_eq (c : Params) (hf : smooth f) (hb : ContinuousOn b (Icc 0 1)) (ht : 0 ≤ t) :
    normSq c (shifted f b) t =
      normSq c f t - 2*mean c (radialWeight b f) t + cost b :=
  shifted_norm c hf hb.integrableOn_Icc (hb.pow 2).integrableOn_Icc ht

end WeakLift

theorem density_endpoint (c : Params) (u : Fields) (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d)
    (t : ℝ) :
    let b := Lifted.offset c.G τ
    Lifted.densityEnd c u b t ≤ Lifted.cost b ∧
    ((∀ x ∈ Icc (0:ℝ) 1, τ x ∈ Icc 0 c.G) → Lifted.cost b ≤ c.G^2) ∧
    Lifted.densityEnd c ⟨0,0⟩ b t = Lifted.densityEnd c ⟨0,0⟩ b 0 := by
  intro b
  have hb : ContinuousOn b (Icc 0 1) := WeakLift.offset_cont h
  refine ⟨?_,?_,?_⟩
  · unfold Lifted.densityEnd Lifted.endpoint
    exact (sub_le_self _ (div_nonneg (gradSq_nonneg _ _ _) (by norm_num))).trans
      (sub_le_self _ (div_nonneg (normSq_nonneg _ _ _) (by norm_num)))
  · intro hr
    have hcmp : (∫ x in (0:ℝ)..1, b x^2) ≤ ∫ _ in (0:ℝ)..1, c.G^2 := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((hb.pow 2).intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const
      intro x hx
      apply sq_le_sq.mpr
      rw [abs_of_pos c.drop_pos]
      apply abs_le.mpr
      have hh := hr x hx
      unfold b Lifted.offset
      constructor <;> linarith only [hh.1,hh.2,mul_nonneg c.drop_pos.le hx.1,
        mul_nonneg c.drop_pos.le (sub_nonneg.mpr hx.2)]
    simpa only [Lifted.cost,intervalIntegral.integral_const,sub_zero,one_smul] using hcmp
  · have hx : dx 0 = 0 := by funext s x y; simp [dx]
    have hy : dy 0 = 0 := by funext s x y; simp [dy]
    simp only [Lifted.densityEnd,gradSq,Pi.add_apply,hx,hy]
    rfl

end Transport.Proofs
end
