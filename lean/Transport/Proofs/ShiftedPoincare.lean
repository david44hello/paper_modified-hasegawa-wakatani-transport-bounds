/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeakPoincare
public import Transport.Proofs.WallNorm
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



namespace RadialEnergy
open WeakLift Lifted
variable {p b : ℝ → ℝ} {c : Params} {t A : ℝ} {τ d : ℝ → ℝ} {f : Field}

lemma sub_cost (hp : ContinuousOn p (Icc 0 1))
    (hb : IntegrableOn b (Icc 0 1)) (hs : IntegrableOn (fun x => b x^2) (Icc 0 1)) :
    IntegrableOn (fun x => (p x-b x)^2) (Icc 0 1) ∧
    cost (p-b) = cost p - 2*(∫ x in (0:ℝ)..1, b x*p x) + cost b := by
  have h1 : IntervalIntegrable (fun x => p x^2) volume 0 1 :=
    (hp.pow 2).intervalIntegrable_of_Icc zero_le_one
  have h2 := (product_int hb hp).const_mul 2
  have h3 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hs
  unfold cost
  simp only [Pi.sub_apply,show ∀ x, (p x-b x)^2 = p x^2 - 2*(b x*p x) + b x^2 by intro; ring]
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp ((h1.sub h2).add h3)
  · rw [intervalIntegral.integral_add (h1.sub h2) h3,intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul]

lemma split_norm (c : Params) (hf : smooth f) (ht : 0 ≤ t)
    (hb : IntegrableOn b (Icc 0 1)) (hs : IntegrableOn (fun x => b x^2) (Icc 0 1)) :
    normSq c (f-radial b) t = normSq c (fluct c f) t + cost (zonal c f t-b) := by
  let p := zonal c f t
  have hp : ContinuousOn p (Icc 0 1) := zonal_radial hf.cont c ht
  have he : normSq c (fluct c f) t = normSq c (f-radial p) t := rfl
  have hm : mean c (radialWeight p f) t = cost p := by simp only [weight_eq,p,cost,sq]
  rw [he,shifted_norm c hf hb hs ht,shifted_norm c hf hp.integrableOn_Icc
    (hp.pow 2).integrableOn_Icc ht,hm,weight_eq,(sub_cost hp hb hs).2]
  unfold p
  ring

lemma zonal_parts (c : Params) (hf : smooth f) (ht : 0 ≤ t) (hw : WallZero f)
    (ψ ψ' : ℝ → ℝ) (hc : ContinuousOn ψ (Icc 0 1)) (hd : ContinuousOn ψ' (Icc 0 1))
    (hh : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt ψ (ψ' x) x) :
    (∫ x in (0:ℝ)..1, zonal c f t x * ψ' x) = -∫ x in (0:ℝ)..1, zonal c (dx f) t x * ψ x := by
  have hp := zonal_radial hf.cont c ht
  have h1 := product_int (zonal_radial hf.dx.cont c ht).integrableOn_Icc hc
  have h2 := product_int hp.integrableOn_Icc hd
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hp.mul hc) (fun x hx => ((zonal_dx hf c ht (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).mul (hh x hx)) (h1.add h2)
  have hz (r) (hr : r ∈ ({0,1} : Set ℝ)) : zonal c f t r = 0 := by
    simp [zonal,hw t ht r hr]
  simp only [Pi.mul_apply,intervalIntegral.integral_add h1 h2,
    hz 1 (by simp),hz 0 (by simp),zero_mul,sub_zero] at he
  linarith only [he]

lemma zonal_shift (c : Params) (hf : smooth f) (ht : 0 ≤ t) (hw : WallZero f)
    (h : Trace A τ d) :
    Trace 0 (zonal c f t - offset A τ) (zonal c (dx f) t - Lifted.slope A d) := by
  have hp := zonal_radial hf.cont c ht
  have hg := zonal_radial hf.dx.cont c ht
  have hz (r) (hr : r ∈ ({0,1} : Set ℝ)) : zonal c f t r = 0 := by
    simp [zonal,hw t ht r hr]
  refine ⟨by simp [hz 0 (by simp),offset,h.left],by simp [hz 1 (by simp),offset,h.right],
    hp.sub (offset_cont h),hg.integrableOn_Icc.sub (int_slope h),
    (sub_cost hg (int_slope h) (slope_square h).1).1,?_⟩
  intro ψ ψ' hc hd hh
  have h0 : offset A τ 0 = 0 := by simp [offset,h.left]
  have h1 : offset A τ 1 = 0 := by simp [offset,h.right]
  simp only [Pi.sub_apply,hz 1 (by simp),hz 0 (by simp),h0,h1,sub_mul]
  rw [intervalIntegral.integral_sub (product_int hp.integrableOn_Icc hd)
       (product_int (offset_cont h).integrableOn_Icc hd),
    intervalIntegral.integral_sub (product_int hg.integrableOn_Icc hc)
       (product_int (int_slope h) hc),zonal_parts c hf ht hw ψ ψ' hc hd hh,
    offset_parts h hc hd hh]
  ring

lemma half (r : ℝ → ℝ) (hr : ContinuousOn r (Icc 0 1)) :
    Edge.band (1/2) r = ∫ x in (0:ℝ)..1, r x := by
  have hv := Layers.split (show layer (1/2) from ⟨by norm_num,le_rfl⟩) hr
  rw [show (1:ℝ)-1/2=1/2 by norm_num,intervalIntegral.integral_same,add_zero] at hv
  exact hv.symm

lemma fluct_bound (c : Params) (hf : smooth f) (ht : 0 ≤ t) (hw : WallZero f) :
    π^2*normSq c (fluct c f) t ≤ normSq c (fluct c (dx f)) t := by
  have hn := fluct_regular hf.cont c
  have hd := fluct_regular hf.dx.cont c
  have h := Edges.band_l2 c (show layer (1/2) from ⟨by norm_num,le_rfl⟩) hn hd
    (fluct_wall c hw) ht (fun _ hx y => fluct_dx hf c ht hx y)
  rw [half _ (zonal_radial (hn.prod hn) c ht),half _ (zonal_radial (hd.prod hd) c ht),
    show (4:ℝ)*(1/2)^2 = 1 by norm_num,one_div,inv_mul_eq_div,le_div_iff₀' (by positivity)] at h
  exact h

end RadialEnergy

theorem shifted_poincare (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d) (t : ℝ) (ht : 0 ≤ t) :
    let b := Lifted.offset A τ
    let g := Lifted.slope A d
    π^2 * normSq c (Lifted.shifted f b) t ≤ normSq c (dx f - Lifted.radial g) t ∧
    normSq c (dx f - Lifted.radial g) t ≤ Lifted.gradient c f g t := by
  intro b g
  have hb := WeakLift.offset_cont h
  have hg := WeakLift.int_slope h
  refine ⟨?_,le_add_of_nonneg_right (normSq_nonneg _ _ _)⟩
  unfold Lifted.shifted
  rw [RadialEnergy.split_norm c hf ht hb.integrableOn_Icc (hb.pow 2).integrableOn_Icc,
    RadialEnergy.split_norm c hf.dx ht hg (WeakLift.slope_square h).1,mul_add]
  exact add_le_add (RadialEnergy.fluct_bound c hf ht hw)
    (weak_poincare _ _ (RadialEnergy.zonal_shift c hf ht hw h))

end Transport.Proofs
end
