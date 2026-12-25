/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.WeakBalances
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

open WeakLift

namespace Walls
variable {c : Params} {u : Fields} {wall : Wall} {t T : ℝ}

/-- Projection alone rewrites the resistive work. The vorticity trace
is irrelevant to this part of the energy identity. -/
lemma force_term (hu : Solution c u wall) {f : Field} (hf : smooth f) (ht : 0 < t) :
    mean c (f*force c u) t = -c.α*mean c (fluct c f*Lifted.w c u) t := by
  have hn := hu.density_smooth
  have hp := hu.potential_smooth
  have he : mean c (f*force c u) t = mean c ((-c.α) • (f*fluct c (u.n-u.φ))) t := by
    apply mean_congr
    intro x hx y
    have hh := Ioo_subset_Icc_self hx
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,force_eq hu ht hx,
      fluct_sub_eq c hp.cont hn.cont ht.le hh,fluct_sub_eq c hn.cont hp.cont ht.le hh]
    ring
  rw [he,mean_smul,projected_mean c hf.cont (hn.sub hp).cont ht.le]
  congr 1
  apply mean_congr
  intro x hx y
  simp only [Pi.mul_apply,Lifted.w,Pi.sub_apply,
    fluct_sub_eq c hn.cont hp.cont ht.le (Ioo_subset_Icc_self hx)]

lemma work_one (hu : Solution c u wall) (ht : 0 < t) :
    work c u 1 t = -c.α*normSq c (Lifted.w c u) t := by
  have hn := fluct_regular hu.density_smooth.cont c
  have hp := fluct_regular hu.potential_smooth.cont c
  have hw : Regular (Lifted.w c u) := hn.diff hp
  rw [work,one_pow,one_mul,force_term hu hu.density_smooth ht,
    force_term hu hu.potential_smooth ht,← mul_sub,
    ← regular_sub (hn.prod hw) (hp.prod hw) c ht.le,← sub_mul]
  rfl

lemma energy_any (hu : Solution c u wall) (ht : 0 < t) :
    HasDerivAt (energy c u)
      (c.G*flux c u t - c.D*gradSq c u.n t - c.μ*normSq c u.ζ t -
        c.α*normSq c (Lifted.w c u) t) t := by
  have hi := weighted_deriv hu 1 ht
  rw [show weighted c u 1 = energy c u by funext s; simp [weighted,energy],
    rate,work_one hu ht,one_pow,one_mul,mul_one,neg_mul,← sub_eq_add_neg] at hi
  exact hi

lemma averaged (hu : Solution c u wall) (hT : 0 < T) :
    c.D*avg (gradSq c u.n) T + c.μ*avg (normSq c u.ζ) T +
      c.α*avg (normSq c (Lifted.w c u)) T =
      c.G*avg (flux c u) T + (energy c u 0-energy c u T)/T := by
  have he : avg (work c u 1) T = -c.α*avg (normSq c (Lifted.w c u)) T := by
    rw [← avg_mul,avg,avg]
    congr 1
    exact intervalIntegral.integral_congr_Ioo_of_le hT.le (fun _ h => work_one hu h.1)
  have h := averaged_balance hu 1 hT
  rw [he,show weighted c u 1 = energy c u by funext s; simp [weighted,energy]] at h
  simp only [one_pow,one_mul,mul_one,sub_div] at h ⊢
  linarith only [h]

end Walls

theorem noslip_tests (c : Params) (u : Fields) (hu : Solution c u .noSlip)
    (t : ℝ) (ht : 0 < t) :
    (∀ x ∈ ({0,1} : Set ℝ), ∀ y,
      u.ζ t x y * dx u.φ t x y - u.φ t x y * dx u.ζ t x y = 0) ∧
    mean c ((-u.φ)*lap u.ζ) t = -normSq c u.ζ t ∧
    mean c (u.φ*jac u.φ u.ζ) t = 0 ∧
    HasDerivAt (fun s => gradSq c u.φ s / 2)
      (-c.μ*normSq c u.ζ t + c.α*mean c (fluct c u.φ * Lifted.w c u) t) t := by
  have hp := hu.potential_smooth
  have hz : smooth u.ζ := hp.lap
  have pp := hu.periodicφ
  have pz : PeriodicY c u.ζ := pp.lap
  have hw : WallZero (u.ζ*dx u.φ) := fun s hs x hx y =>
    mul_eq_zero.mpr (Or.inr (hu.boundary s hs x hx y).2.2)
  refine ⟨?_,?_,mean_jac_zero hp hz pp pz hu.zeroφ ht.le,?_⟩
  · intro x hx y
    have hx0 : dx u.φ t x y = 0 := (hu.boundary t ht.le x hx y).2.2
    rw [hx0,hu.zeroφ t ht.le x hx y,mul_zero,zero_mul,sub_zero]
  · rw [neg_mul,mean_neg]
    congr 1
    change _ = mean c (u.ζ*lap u.φ) t
    rw [green hp hz pp pz (hu.zeroφ.mul _) ht.le,green hz hp pz pp hw ht.le,
      mul_comm (dx u.φ),mul_comm (dy u.φ)]
  · convert! (grad_deriv hp pp hu.zeroφ ht).div_const 2 using 1
    change _ = -(2*mean c (u.φ*dt u.ζ) t)/2
    rw [kinetic_balance hu ht,Walls.force_term hu hp ht]
    ring

theorem noslip_lift (c : Params) (u : Fields) (hu : Solution c u .noSlip)
    (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (T : ℝ) (hT : 0 < T) :
    let b := Lifted.offset c.G τ
    let g := Lifted.slope c.G d
    c.D*avg (Lifted.gradient c u.n g) T + c.μ*avg (normSq c u.ζ) T +
      c.α*avg (normSq c (Lifted.w c u)) T + 2*avg (Lifted.drift c u u.n d b) T =
      c.D*Lifted.cost d - c.D*c.G^2 - c.G*avg (flux c u) T +
        (Lifted.densityEnd c u b T-Lifted.densityEnd c u b 0)/T := by
  have hw := window hu h hu.density_smooth (fun t _ => density_sign c u t)
    (fun _ ht => density_test hu h ht) hT
  have he := Walls.averaged hu hT
  dsimp only at hw ⊢
  rw [density_end_eq hu (offset_cont h) hT.le,density_end_eq hu (offset_cont h) le_rfl]
  simp only [sub_div,mul_div_assoc] at hw he ⊢
  linarith only [hw,he]

theorem density_instant (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (t : ℝ) (ht : 0 < t) :
    let b := Lifted.offset c.G τ
    let g := Lifted.slope c.G d
    HasDerivAt (Lifted.densityEnd c u b)
      (c.D*Lifted.gradient c u.n g t + c.μ*normSq c u.ζ t +
        c.α*normSq c (Lifted.w c u) t + 2*Lifted.drift c u u.n d b t -
        c.D*Lifted.cost d + c.D*c.G^2 + c.G*flux c u t) t := by
  have hd := (((density_test hu h ht).const_mul 2).sub (Walls.energy_any hu ht)).sub_const
    (Lifted.cost (Lifted.offset c.G τ))
  dsimp only
  have he : Lifted.densityEnd c u (Lifted.offset c.G τ) =ᶠ[𝓝 t]
      (fun s => 2*mean c (radialWeight (Lifted.offset c.G τ) u.n) s - energy c u s -
        Lifted.cost (Lifted.offset c.G τ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using density_end_eq hu (offset_cont h) (le_of_lt hs)
  convert! hd.congr_of_eventuallyEq he using 1
  rw [gradient_eq c hu.density_smooth h ht.le,drift_eq hu h hu.density_smooth ht.le,density_sign]
  unfold momentRate
  ring

end Transport.Proofs
end
