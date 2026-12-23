/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Combination
public import Transport.Proofs.ShiftedPoincare
public import Transport.Proofs.MasterWindow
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

lemma offset_deriv (a : Harmonics) (x : ℝ) : HasDerivAt (offset a) (cosSeries a x) x :=
  Clip.primitive_deriv (series_cont a) x

lemma offset_cont (a : Harmonics) : Continuous (offset a) :=
  continuous_iff_continuousAt.mpr fun x => (offset_deriv a x).continuousAt

lemma trace (A : ℝ) (ha : harmonicsValid a) :
    Lifted.Trace A (profile A a) (fun x => -A+cosSeries a x) := by
  let d := fun x => -A+cosSeries a x
  have hd : Continuous d := continuous_const.add (series_cont _)
  have h (x) : HasDerivAt (profile A a) (d x) x := by
    convert! (((hasDerivAt_id' x).const_sub 1).const_mul A).add (offset_deriv a x) using 1
    unfold d
    ring
  have hc : Continuous (profile A a) := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  refine ⟨by simp [profile,offset],by simp [profile,offset,series_integral ha],
    hc.continuousOn,hd.integrableOn_Icc,(hd.pow 2).integrableOn_Icc,?_⟩
  intro ψ ψ' hψ hψ' he
  have h1 := (hd.continuousOn.mul hψ).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h2 := (hc.continuousOn.mul hψ').intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hc.continuousOn.mul hψ) (fun x hx => (h x).mul (he x hx)) (h1.add h2)
  rw [intervalIntegral.integral_add (f := fun x => d x * ψ x)
    (g := fun x => profile A a x * ψ' x) h1 h2] at hi
  simp only [Pi.mul_apply,d] at hi
  linarith only [hi]

lemma mass (c : Params) (hf : smooth f) (ht : 0 ≤ t) :
    normSq c f t = normSq c (fluct c f) t + Lifted.cost (zonal c f t) := by
  have he : Lifted.radial 0 = 0 := rfl
  have hh := RadialEnergy.split_norm c hf ht (b := 0)
    continuousOn_const.integrableOn_Icc (by simp)
  rwa [he,sub_zero,sub_zero] at hh

lemma grad (hf : smooth f) (pf : PeriodicY c f) (a : Harmonics) (ht : 0 ≤ t) :
    gradSq c (Lifted.shifted f (offset a)) t = projectedGrad c f t + zonalGradient c f a t := by
  have hx : normSq c (dx (f-liftField a)) t = normSq c (dx f-shape a) t := by
    apply mean_congr
    intro x hx y
    have hh := Ioo_subset_Icc_self hx
    simp only [Pi.mul_apply,Pi.sub_apply,dx_sub hf (lift_smooth a) ht hh,lift_dx a t hh]
  have hy : normSq c (dy (f-liftField a)) t = normSq c (fluct c (dy f)) t := by
    apply mean_congr
    intro x hx y
    have hh := Ioo_subset_Icc_self hx
    simp only [Pi.mul_apply,dy_sub hf (lift_smooth a) ht hh,lift_dy,Pi.zero_apply,sub_zero,
      proj_dy hf pf ht hh]
  have hs : normSq c (dx f-shape a) t =
      normSq c (fluct c (dx f)) t + zonalGradient c f a t :=
    RadialEnergy.split_norm c hf.dx ht (series_cont a).integrableOn_Icc
      ((series_cont a).pow 2).integrableOn_Icc
  change gradSq c (f-liftField a) t = _
  rw [gradSq,Pi.add_apply,hx,hy,hs,projectedGrad]
  ring

end FullBalance
open FullBalance

theorem master_traces (c : Params) (P : Profile) (h : P.Valid) :
    Lifted.Trace c.G (Combination.profile c.G P.a) (P.densitySlope c) ∧
    Lifted.Trace (-c.G) (Combination.profile (-c.G) P.b) (P.pvSlope c) ∧
    Lifted.offset c.G (Combination.profile c.G P.a) = Combination.offset P.a ∧
    Lifted.offset (-c.G) (Combination.profile (-c.G) P.b) = Combination.offset P.b := by
  obtain ⟨_,_,_,_,_,ha,hb,_,_⟩ := h
  refine ⟨FullBalance.trace c.G ha,?_,?_,?_⟩
  · simpa only [neg_neg,Profile.pvSlope] using! FullBalance.trace (-c.G) hb
  · funext x
    simp [Lifted.offset,Combination.profile]
  · funext x
    simp [Lifted.offset,Combination.profile]

theorem master_zonal (c : Params) (f : Field) (hf : smooth f)
    (pf : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (f t x) c.Ly)
    (a : Harmonics) (t : ℝ) (ht : 0 ≤ t) :
    let v := Lifted.shifted f (Combination.offset a)
    (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt (zonal c v t)
      (zonal c (dx f) t x - cosSeries a x) (Icc 0 1) x) ∧
    normSq c f t = normSq c (fluct c f) t + Lifted.cost (zonal c f t) ∧
    gradSq c v t = projectedGrad c f t + Combination.zonalGradient c f a t := by
  intro v
  refine ⟨?_,FullBalance.mass c hf ht,FullBalance.grad hf pf a ht⟩
  intro x hx
  have hv : smooth v := hf.sub (Master.lift_smooth a)
  have he : zonal c (dx v) t x = zonal c (dx f) t x - cosSeries a x := by
    change zonal c (dx (f-Master.liftField a)) t x = _
    have hi := (hf.dx.around ht hx).intervalIntegrable (μ := volume) 0 c.Ly
    simp only [zonal,dx_sub hf (Master.lift_smooth a) ht hx,Master.lift_dx a t hx,
      Master.shape,intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ c.period_pos.ne']
  rw [← he]
  exact zonal_dx hv c ht hx

end Transport.Proofs
end
