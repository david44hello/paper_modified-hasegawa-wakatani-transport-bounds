/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionMean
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


namespace Truncation
variable {c : Params} {u : Fields} {t : ℝ} {f g : Field} {F G : ℕ → Field}

open Clip Overshoot
variable {X Y V W : Field}

/-- The same smooth tests approximate all three components. -/
structure Graph (c : Params) (t : ℝ) (F : ℕ → Field) (f X Y : Field) : Prop where
  tests : ∀ n, Dirichlet.SmoothZero c (F n)
  value : Approx c t F f
  radial : Approx c t (fun n => dx (F n)) X
  circle : Approx c t (fun n => dy (F n)) Y

lemma Graph.trace (h : Graph c t F f X Y) : Excursions.ZeroTrace c t f X Y :=
  ⟨F,h.tests,h.value.physical,h.radial.physical,h.circle.physical⟩

lemma Graph.sub (h : Graph c t F f X Y) (k : Graph c t G g V W) :
    Graph c t (fun n => F n-G n) (f-g) (X-V) (Y-W) := by
  have hs (n) : smooth (F n-G n) := (h.tests n).1.sub (k.tests n).1
  refine ⟨?_,h.value.sub k.value,
    (h.radial.sub k.radial).replace (fun n => (hs n).dx.cont) ?_,
    (h.circle.sub k.circle).replace (fun n => (hs n).dy.cont) ?_⟩
  · intro n
    have hp : PeriodicY c (F n) := (h.tests n).2.1
    refine ⟨hs n,hp.sub (k.tests n).2.1,?_⟩
    intro s hs x hx y
    simp only [Pi.sub_apply,(h.tests n).2.2 s hs x hx y,(k.tests n).2.2 s hs x hx y,sub_zero]
  · exact fun n z hz => dx_sub (h.tests n).1 (k.tests n).1 h.value.time hz.1 z.2
  · exact fun n z hz => dy_sub (h.tests n).1 (k.tests n).1 h.value.time hz.1 z.2

def radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def cut (f : Field) (n : ℕ) := smoothPos (radius n) f

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
lemma radius_limit : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma approx_value (hf : smooth f) (c : Params) (ht : 0 ≤ t) :
    Approx c t (cut f) (pos f) := by
  obtain ⟨B,hB⟩ := (constant c ht (pos_regular hf)).bound
  refine ⟨ht,fun n => (smooth_comp (smooth_excess (radius n)) hf).cont,⟨B,?_⟩,?_⟩
  · intro n z hz
    refine le_trans ?_ (hB n z hz)
    change ‖excess (radius n) (sectionAt f t z)‖ ≤ ‖max (sectionAt f t z) 0‖
    rcases le_total (sectionAt f t z) 0 with h|h
    · rw [excess_zero (radius_pos n) h,max_eq_right h]
    have he := excess_bounds (radius_pos n) h
    rw [max_eq_left h,Real.norm_of_nonneg he.1,Real.norm_of_nonneg h]
    exact he.2.1
  · intro z _
    let x := sectionAt f t z
    change Tendsto (fun n => excess (radius n) x) atTop (𝓝 (max x 0))
    rcases le_total x 0 with h|h
    · simp only [max_eq_right h,excess_zero (radius_pos _) h]
      exact tendsto_const_nhds
    rw [max_eq_left h]
    have hl : Tendsto (fun n => x-radius n) atTop (𝓝 x) := by
      simpa using radius_limit.const_sub x
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (excess_bounds (radius_pos n) h).2.2)
      (fun n => (excess_bounds (radius_pos n) h).2.1)

lemma approx_derivative (f : Field) (hg : smooth g) (ht : 0 ≤ t)
    (hF : ∀ n, smooth (F n))
    (hs : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, F n t x y = ramp (radius n) (f t x y) * g t x y)
    (he : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, X t x y = if 0 < f t x y then g t x y else 0) :
    Approx c t F X := by
  obtain ⟨B,hB⟩ := (cell_compact c).exists_bound_of_continuousOn (hg.slice c ht)
  refine ⟨ht,fun n => (hF n).cont,⟨B,?_⟩,?_⟩
  · intro n z hz
    refine le_trans ?_ (hB z hz)
    unfold sectionAt
    rw [hs n _ hz.1,norm_mul,Real.norm_of_nonneg (show 0 ≤ ramp _ _ from
      Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · intro z hz
    apply tendsto_const_nhds.congr'
    unfold sectionAt
    rw [he _ hz.1]
    split_ifs with h
    · filter_upwards [radius_limit.eventually (gt_mem_nhds h)] with n hn
      rw [hs n _ hz.1,show ramp (radius n) (f t z.1 z.2) = 1 from
        Real.smoothTransition.one_of_one_le ((one_le_div (radius_pos n)).mpr hn.le),one_mul]
    · filter_upwards with n
      rw [hs n _ hz.1,ramp_zero (radius_pos n) (le_of_not_gt h),zero_mul]

lemma graph_of_pos (hf : smooth f) (pf : PeriodicY c f) (hb : Boundary f) (ht : 0 ≤ t)
    (hx : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, X t x y = if 0 < f t x y then dx f t x y else 0)
    (hy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, Y t x y = if 0 < f t x y then dy f t x y else 0) :
    Graph c t (cut f) (pos f) X Y := by
  have hs (n) : smooth (cut f n) := smooth_comp (smooth_excess _) hf
  have hd (n) : ∀ x, HasDerivAt (excess (radius n)) (ramp (radius n) x) x :=
    primitive_deriv (ramp_smooth _).continuous
  exact ⟨fun n => ⟨hs n,periodic_comp _ pf,pos_wall hb (radius_pos n)⟩,approx_value hf c ht,
    approx_derivative f hf.dx ht (fun n => (hs n).dx)
      (fun n _ h y => chain_x (hd n) hf ht h y) hx,
    approx_derivative f hf.dy ht (fun n => (hs n).dy)
      (fun n _ h y => chain_y (hd n) hf ht h y) hy⟩

end Truncation

end Transport.Proofs
end
