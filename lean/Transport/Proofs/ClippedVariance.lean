/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Excursions
public import Transport.Proofs.RadialExcursion
import Mathlib.Tactic.FunProp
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



namespace Truncation
open Excursions
variable {c : Params} {u : Fields} {t : ℝ}

lemma separate (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    Disjoint (supportCell (Lifted.above c u) t) (supportCell (Lifted.below c u) t) := by
  let Q := fun z : ℝ × ℝ => u.pv c t (max 0 (min z.1 1)) z.2
  have hc : Continuous Q := by
    have he : Continuous (fun z : ℝ × ℝ => (t,max 0 (min z.1 1),z.2)) := by fun_prop
    refine (pv_smooth hu).cont.comp_continuous he ?_
    exact fun z => ⟨ht,⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩,mem_univ _⟩
  have ha : supportCell (Lifted.above c u) t ⊆ {z | 0 ≤ Q z} := by
    apply closure_minimal _ (isClosed_le continuous_const hc)
    rintro z ⟨hx,hn⟩
    change 0 ≤ Q z
    unfold Q
    rw [min_eq_left hx.2,max_eq_right hx.1]
    by_contra! h
    exact hn (max_eq_right h.le)
  have hb : supportCell (Lifted.below c u) t ⊆ {z | Q z ≤ -c.G} := by
    apply closure_minimal _ (isClosed_le hc continuous_const)
    rintro z ⟨hx,hn⟩
    change Q z ≤ -c.G
    unfold Q
    rw [min_eq_left hx.2,max_eq_right hx.1]
    by_contra! h
    exact hn (max_eq_right (sub_nonpos.mpr h.le))
  apply Set.disjoint_left.mpr
  intro z hz hy
  have hh : 0 ≤ Q z := ha hz
  have hi : Q z ≤ -c.G := hb hy
  linarith only [hh,hi,c.drop_pos]

lemma regular (hu : Solution c u .stressFree) : Regular (clipped c u) :=
  (continuousOn_const (c := -c.G)).sup ((pv_smooth hu).cont.inf (continuousOn_const (c := 0)))

lemma split (G x : ℝ) (hG : 0 < G) :
    max (-G) (min x 0) ∈ Icc (-G) 0 ∧
    x = max (-G) (min x 0) + (max x 0 - max (-G-x) 0) := by
  refine ⟨⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩,?_⟩
  rcases le_total x (-G) with h|h
  · rw [max_eq_left ((min_le_left _ _).trans h),max_eq_right (show x ≤ 0 by linarith),
      max_eq_left (sub_nonneg.mpr h)]
    ring
  rcases le_total x 0 with hx|hx
  · rw [min_eq_left hx,max_eq_right h,max_eq_right hx,max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right hx,max_eq_right (neg_nonpos.mpr hG.le),max_eq_left hx,
    max_eq_right (sub_nonpos.mpr h)]
  ring

end Truncation

theorem clipped_decomposition (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    let a := Lifted.above c u
    let b := Lifted.below c u
    let q := Excursions.clipped c u
    (∀ x ∈ Icc (0:ℝ) 1, ∀ y, q t x y ∈ Icc (-c.G) 0 ∧
      u.pv c t x y = q t x y + (a t x y - b t x y)) ∧
    (∀ x ∈ ({0,1} : Set ℝ), ∀ y, a t x y = 0 ∧ b t x y = 0) ∧
    Disjoint (Excursions.supportCell a t) (Excursions.supportCell b t) := by
  refine ⟨fun x _ y => Truncation.split _ _ c.drop_pos,?_,Truncation.separate hu ht⟩
  intro x hx y
  have hh := pv_wall hu t ht x hx y
  exact ⟨max_eq_right hh.2,max_eq_right (sub_nonpos.mpr hh.1)⟩

theorem clipped_variance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (p : ℝ → ℝ) (hp : Weight.Admissible p) (t : ℝ) (ht : 0 ≤ t) :
    let v := fluct c (Excursions.clipped c u)
    (∀ x ∈ Icc (0:ℝ) 1, zonal c (v*v) t x ≤ c.G^2/4) ∧
    IntegrableOn (fun x => p x*zonal c (v*v) t x) (Icc (0:ℝ) 1) ∧
    mean c (radialWeight p (v*v)) t ≤ c.G^2/4 := by
  intro v
  have hr := Truncation.regular hu
  have hv : Regular v := fluct_regular hr c
  have hs (x) (hx : x ∈ Icc (0:ℝ) 1) : zonal c (v*v) t x ≤ c.G^2/4 := by
    let a := zonal c (Excursions.clipped c u) t x + c.G/2
    have h0 : (∫ y in (0:ℝ)..c.Ly, v t x y) = 0 :=
      fluct_integral c (regular_slice hr ht hx)
    have hc := regular_slice hv ht hx
    have h := intervalIntegral.integral_mono_on (μ := volume) c.period_pos.le
      (f := fun y => v t x y*v t x y + 2*a*v t x y) (g := fun _ => c.G^2/4)
      (((hc.mul hc).add (hc.const_mul (2*a))).intervalIntegrable _ _) intervalIntegrable_const
      (fun y _ => by
        have hq : Excursions.clipped c u t x y ∈ Icc (-c.G) 0 :=
          ((clipped_decomposition c u hu t ht).1 x hx y).1
        have he : v t x y + a = Excursions.clipped c u t x y + c.G/2 := by
          unfold v a fluct
          ring
        have hb := congrArg (fun r : ℝ => r^2) he
        linarith only [hb,sq_nonneg a,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq.1) hq.2])
    rw [intervalIntegral.integral_add (f := fun y => v t x y*v t x y)
      ((hc.mul hc).intervalIntegrable _ _) ((hc.const_mul (2*a)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,h0,mul_zero,add_zero,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
    exact (div_le_iff₀' c.period_pos).mpr h
  have hi := hp.1.mul_continuousOn (zonal_radial (hv.prod hv) c ht) isCompact_Icc
  refine ⟨hs,hi,?_⟩
  rw [Radial.mean_eq]
  have hn : (∫ x, p x ∂Radial.interval) = 1 := (Radial.interval_eq _).symm.trans hp.2.2
  calc
    _ ≤ ∫ x, p x * (c.G^2/4) ∂Radial.interval := by
      apply integral_mono_ae hi (hp.1.mul_const _)
      filter_upwards [Radial.positive_ae hp,ae_restrict_mem measurableSet_Icc] with x h hx
      exact mul_le_mul_of_nonneg_left (hs x hx) h
    _ = _ := by rw [integral_mul_const,hn,one_mul]

end Transport.Proofs
end
