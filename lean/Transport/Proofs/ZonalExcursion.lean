/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ZonalHeat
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


namespace ZonalExample

lemma fluct_zero (c : Params) (a t x y : ℝ) :
    fluct c ((pair c a).φ - (pair c a).n) t x y = 0 := by
  have hl := c.period_pos
  simp [fluct,zonal,pair,heat]
  field_simp
  ring

lemma solution (c : Params) (a : ℝ) : Solution c (pair c a) .stressFree := by
  have hφ : dy (pair c a).φ = 0 := heat_y _ _
  have hn : dy (pair c a).n = 0 := heat_y _ _
  constructor
  · exact heat_smooth _ _
  · exact heat_smooth _ _
  · exact fun t _ x _ => ⟨fun y => rfl, fun y => rfl⟩
  · intro t _ x hx y
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · rw [vorticity c a t (by norm_num : (0:ℝ) ∈ Icc 0 1)]
      simp [pair,heat]
    · rw [vorticity c a t (by norm_num : (1:ℝ) ∈ Icc 0 1)]
      simp [pair,heat]
  · intro t ht x hx y
    have hx' := Ioo_subset_Icc_self hx
    have hζ : dy (pair c a).ζ t x y = 0 := by
      rw [dy,vorticity c a t hx']
      exact congrFun (congrFun (congrFun (heat_y c.μ a) t) x) y
    have hdt : dt (pair c a).ζ t x y = dt (heat c.μ a) t x y :=
      derivWithin_congr (fun r _ => congrFun (vorticity c a r hx') y)
        (congrFun (vorticity c a t hx') y)
    have hl : lap (pair c a).ζ t x y = lap (heat c.μ a) t x y :=
      lap_congr hx' (fun _ hr => vorticity c a t hr) y
    rw [jac,hζ,hφ,hdt,hl,heat_eq _ _ ht.le hx',fluct_zero]
    simp
  · intro t ht x hx y
    rw [jac,hn,hφ,fluct_zero]
    simp only [Pi.zero_apply,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
    exact heat_eq _ _ ht.le (Ioo_subset_Icc_self hx) _

lemma pv (c : Params) (a t : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    (pair c a).pv c t x y =
      a*(Real.exp (-c.μ*π^2*t) - Real.exp (-c.D*π^2*t))*Real.sin (π*x) - c.G*(1-x) := by
  rw [Fields.pv,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,vorticity c a t hx]
  simp only [Fields.totalDensity,pair,heat]
  ring

end ZonalExample
open ZonalExample

/-- For any unequal diffusivities and prescribed positive time there are
smooth global stress-free solutions whose PV starts between its wall
values and takes an arbitrary prescribed value at the midpoint. -/
theorem unequal_pv_example (c : Params) (hne : c.μ ≠ c.D) (T r : ℝ) (hT : 0 < T) :
    ∃ u : Fields, Solution c u .stressFree ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c 0 x y = -c.G*(1-x) ∧ u.pv c 0 x y ∈ Icc (-c.G) 0) ∧
      ∀ y, u.pv c T (1/2) y = r := by
  let d := Real.exp (-c.μ*π^2*T) - Real.exp (-c.D*π^2*T)
  have hd : d ≠ 0 := by
    intro hh
    have he := Real.exp_injective (sub_eq_zero.mp hh)
    exact hne (neg_injective (mul_right_cancel₀ (by positivity : π^2 ≠ 0)
      (mul_right_cancel₀ hT.ne' he)))
  let a := (r+c.G/2)/d
  refine ⟨pair c a,solution c a,?_,?_⟩
  · intro x hx y
    rw [pv c a 0 hx]
    have h : -c.G*(1-x) ∈ Icc (-c.G) 0 := by
      have hG := c.drop_pos
      constructor <;> nlinarith [hx.1,hx.2]
    rw [mul_zero,mul_zero,sub_self,mul_zero,zero_mul,zero_sub,← neg_mul]
    exact ⟨rfl,h⟩
  · intro y
    rw [pv c a T (by norm_num : (1/2:ℝ) ∈ Icc 0 1),
      show π*(1/2) = π/2 by ring,Real.sin_pi_div_two]
    change (r+c.G/2)/d*d*1 - c.G*(1-1/2) = r
    rw [div_mul_cancel₀ _ hd]
    ring

/-- The upper and lower wall values can each be crossed. -/
theorem unequal_pv_escape (c : Params) (hne : c.μ ≠ c.D) (T : ℝ) (hT : 0 < T) :
    let ok := fun u : Fields => Solution c u .stressFree ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c 0 x y ∈ Icc (-c.G) 0
    (∃ u : Fields, ok u ∧ 0 < u.pv c T (1/2) 0) ∧
    (∃ v : Fields, ok v ∧ v.pv c T (1/2) 0 < -c.G) := by
  intro ok
  obtain ⟨u,hu,hi,ht⟩ := unequal_pv_example c hne T 1 hT
  obtain ⟨v,hv,hj,hs⟩ := unequal_pv_example c hne T (-c.G-1) hT
  exact ⟨⟨u,⟨hu,fun x hx y => (hi x hx y).2⟩,by rw [ht]; norm_num⟩,
    ⟨v,⟨hv,fun x hx y => (hj x hx y).2⟩,by rw [hs]; linarith⟩⟩

end Transport.Proofs
end
