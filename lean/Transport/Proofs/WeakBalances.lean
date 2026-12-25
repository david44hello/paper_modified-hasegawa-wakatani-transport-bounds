/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WeakWindow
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

lemma density_sign (c : Params) (u : Fields) (t : ℝ) :
    c.G * mean c (u.n * dy u.φ) t = -c.G * flux c u t := by
  rw [flux,mean_neg]
  ring

lemma pv_base (hu : Solution c u .stressFree) (he : c.μ = c.D) (hT : 0 < T) :
    c.D*avg (gradSq c (disturbance u)) T = c.G*avg (flux c u) T +
      (normSq c (disturbance u) 0/2 - normSq c (disturbance u) T/2)/T := by
  have hq := smooth_disturbance hu
  have hf := (flux_cont hu).const_mul c.G
  have hd := (grad_cont hq c).const_mul c.D
  have hi := integrate_rate ((norm_cont hq c).div_const 2) (hf.sub hd)
    (fun t ht => by
      convert! (norm_deriv hq c ht).div_const 2 using 1
      rw [Pi.sub_apply,disturbance_balance hu he ht]
      ring) hT
  rw [avg_sub_fn hf hd hT,avg_mul,avg_mul,sub_div] at hi
  rw [sub_div]
  linarith only [hi]

lemma density_end_eq {wall : Wall} (hu : Solution c u wall) (hb : ContinuousOn b (Icc 0 1))
    (ht : 0 ≤ t) :
    densityEnd c u b t = 2*mean c (radialWeight b u.n) t - energy c u t - cost b := by
  rw [densityEnd,endpoint_eq c hu.density_smooth hb ht,energy]
  ring

lemma shifted_rate (hu : Solution c u .stressFree) (h : Trace c.G τ d) (ht : 0 < t) :
    HasDerivAt (fun s => (normSq c (shifted u.n (offset c.G τ)) s + gradSq c u.φ s)/2)
      (c.G*flux c u t - c.D*gradSq c u.n t - c.μ*normSq c u.ζ t -
        c.α*normSq c (w c u) t - momentRate c u u.n (Lifted.slope c.G d) t) t := by
  have hd := ((perturbation_rate c u hu t ht).sub (density_test hu h ht)).add_const
    (cost (offset c.G τ)/2)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  simp only [Pi.sub_apply,shifted_eq c hu.density_smooth (offset_cont h) (le_of_lt hs),energy]
  ring

end WeakLift

open WeakLift

theorem density_single_lift (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (t : ℝ) (ht : 0 < t) :
    let b := Lifted.offset c.G τ
    let g := Lifted.slope c.G d
    HasDerivAt (fun s => (normSq c (Lifted.shifted u.n b) s + gradSq c u.φ s)/2)
      (-c.D*Lifted.gradient c u.n g t - c.μ*normSq c u.ζ t - c.α*normSq c (Lifted.w c u) t -
        Lifted.drift c u u.n d b t - c.D*Lifted.cross c u.n d g t) t := by
  dsimp only
  convert! shifted_rate hu h ht using 1
  rw [gradient_eq c hu.density_smooth h ht.le,drift_eq hu h hu.density_smooth ht.le,
    cross_eq c h hu.density_smooth hu.zeroN ht.le,density_sign]
  unfold momentRate
  ring

theorem density_lift (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (T : ℝ) (hT : 0 < T) :
    let b := Lifted.offset c.G τ
    let g := Lifted.slope c.G d
    c.D*avg (Lifted.gradient c u.n g) T + c.μ*avg (normSq c u.ζ) T +
      c.α*avg (normSq c (Lifted.w c u)) T + 2*avg (Lifted.drift c u u.n d b) T =
      c.D*Lifted.cost d - c.D*c.G^2 - c.G*avg (flux c u) T +
        (Lifted.densityEnd c u b T-Lifted.densityEnd c u b 0)/T := by
  have hw := window hu h hu.density_smooth (fun t _ => density_sign c u t)
    (fun _ ht => density_test hu h ht) hT
  have he := (perturbation_window c u hu T hT).1
  dsimp only at hw ⊢
  rw [density_end_eq hu (offset_cont h) hT.le,density_end_eq hu (offset_cont h) le_rfl]
  simp only [sub_div,mul_div_assoc] at hw he ⊢
  linarith only [hw,he]

theorem pv_lift (c : Params) (u : Fields) (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (σ d : ℝ → ℝ) (h : Lifted.Trace (-c.G) σ d) (T : ℝ) (hT : 0 < T) :
    let b := Lifted.offset (-c.G) σ
    let g := Lifted.slope (-c.G) d
    let q := u.ζ-u.n
    c.D*avg (Lifted.gradient c q g) T + 2*avg (Lifted.drift c u q d b) T =
      c.D*Lifted.cost d - c.D*c.G^2 - c.G*avg (flux c u) T +
        (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/T ∧
    ∀ t : ℝ, Lifted.endpoint c q b t ≤ Lifted.cost b := by
  have hs (t : ℝ) (ht : 0 ≤ t) :
      -c.G*mean c (disturbance u * dy u.φ) t = -c.G*flux c u t := by
    rw [disturbance_flux hu ht]
  have hq := smooth_disturbance hu
  have hw := window hu h hq hs (fun _ ht => pv_test hu he h ht) hT
  have hv := pv_base hu he hT
  intro b g q
  refine ⟨?_,fun t => sub_le_self _ (div_nonneg (normSq_nonneg _ _ _) (by norm_num))⟩
  have hq' : q = disturbance u := rfl
  rw [hq',endpoint_eq c hq (offset_cont h) hT.le,endpoint_eq c hq (offset_cont h) le_rfl]
  unfold b g
  dsimp only at hw
  simp only [sub_div,mul_div_assoc,neg_sq] at hw hv ⊢
  linarith only [hw,hv]

end Transport.Proofs
end
