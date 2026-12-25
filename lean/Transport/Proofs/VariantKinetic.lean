/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.VariantSchur
public import Transport.Proofs.Lift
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
open Weight Variant

open Kinetic
theorem variant_maximum (c : Params) :
    let F := Weight.factor (Variant.viscous c)
    0 ≤ Variant.best c ∧ IsGreatest (F '' Ici 0) (F (Weight.maximumAt (Variant.viscous c))) := by
  let v := Variant.viscous c
  let a := maximumAt v
  have ha : 0 < a := at_pos v
  have hp := objective_pos v ha.le
  have hn : 0 ≤ best c := mul_nonneg (div_nonneg c.coupling_nonneg (by norm_num))
    (div_nonneg (Real.sqrt_nonneg _) hp.le)
  refine ⟨hn,⟨a,ha.le,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have ht' : 0 ≤ t := ht
  have hs : 2*√a*√t ≤ t+a := by
    linarith only [sq_nonneg (√a-√t),Real.sq_sqrt ha.le,Real.sq_sqrt ht']
  have hb : M v (π^2+a)*(t+a) ≤ 2*a*M v (π^2+t) := by
    rw [show 2*a*M v (π^2+t) = _ from tangent v t]
    exact le_add_of_nonneg_right (by have := v.diff_pos; positivity)
  change √t / M v (π^2+t) ≤ √a / M v (π^2+a)
  rw [div_le_div_iff₀ (objective_pos v ht') hp]
  apply le_of_mul_le_mul_left _ (show 0 < 2*√a by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs hp.le,hb,
    congrArg (fun z => z * M v (π^2+t)) (Real.sq_sqrt ha.le)]

theorem variant_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (T : ℝ) (hT : 0 < T) :
    |avg (flux c u) T| ≤ Variant.best c * Variant.Q c u T +
      (√(Weight.maximumAt (Variant.viscous c))/c.α)*Variant.K c u 0/T := by
  let v := Variant.viscous c
  let β := √(maximumAt v)/c.α
  have hβ : 0 < β := div_pos (Real.sqrt_pos.mpr (at_pos v)) ha
  have hd (m : ℕ) (_hm : 1 ≤ m) : Dominates (fun _ => 1) (best c) (price v β (wave c m)) :=
    constant_test (price_optimal v ha _)
  have hs := kinetic_schur_window c u hu _ plain β (best c) hβ (variant_maximum c).1 hd T hT
  have he : avg (mean c (radialWeight (fun _ => 1) (fluct c (u.ζ-u.n)*fluct c (u.ζ-u.n)))) T =
      Variant.Q c u T := by
    have hz : smooth u.ζ := hu.potential_smooth.lap
    apply WeakLift.avg_eq_on hT
    intro t ht
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,radialWeight,one_mul,fluctuating_pv hu ht (Ioo_subset_Icc_self hx),
      fluct_sub_eq c hz.cont hu.density_smooth.cont ht (Ioo_subset_Icc_self hx)]
  dsimp only at hs
  rw [he] at hs
  exact hs

namespace ViscousTest

lemma zero_mean_zeta {c : Params} {u : Fields} (hu : Solution c u .stressFree)
    (ha : c.α = 0) {T : ℝ} (hT : 0 < T) :
    avg (normSq c u.ζ) T ≤ Variant.K c u 0/T/c.μ := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hh := (norm_cont hz c).const_mul (-c.μ)
  have hc : ContinuousOn (Variant.K c u) (Ici 0) := (grad_cont hu.potential_smooth c).div_const 2
  have hi := integrate_rate hc hh (fun t ht => by
    simpa only [ha,zero_mul,add_zero] using! (kinetic_density_tests c u hu t ht).1) hT
  rw [avg_mul,sub_div] at hi
  rw [le_div_iff₀' c.visc_pos]
  have hn : 0 ≤ Variant.K c u T := div_nonneg (gradSq_nonneg _ _ _) (by norm_num)
  linarith only [hi,div_nonneg hn hT.le]

end ViscousTest

theorem uncoupled_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : c.α = 0) :
    Tendsto (avg (flux c u)) atTop (𝓝 0) ∧ Tendsto (c.nu (avg (flux c u))) atTop (𝓝 1) := by
  obtain ⟨_,⟨B,hB⟩,_,_⟩ := from_lift c _ (channel_lift c u _ hu)
  let C := (c.G*B + energy c u 0)/c.D
  have hf : ∀ᶠ T in atTop, |avg (flux c u) T| ≤
      2/(5*π^2)*√C * √(Variant.K c u 0/T/c.μ) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      show ∀ᶠ T in atTop, avg (flux c u) T ≤ B from hB] with T ht hb
    have hT := zero_lt_one.trans_le ht
    have hv : avg (gradSq c u.n) T ≤ C := by
      unfold C
      rw [le_div_iff₀' c.diff_pos]
      exact (perturbation_window c u hu T hT).2.trans (add_le_add
        (mul_le_mul_of_nonneg_left hb c.drop_pos.le) (div_le_self (energy_nonneg _ _ _) ht))
    apply (avg_flux_bound hu hT).trans
    have hz := ViscousTest.zero_mean_zeta hu ha hT
    gcongr
  have h : Tendsto (avg (flux c u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht : Tendsto (fun T : ℝ => Variant.K c u 0/T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hh := (ht.div_const c.μ).sqrt.const_mul (2/(5*π^2)*√C)
    rw [zero_div,Real.sqrt_zero,mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => abs_nonneg _) hf
  exact ⟨h,by simpa only [zero_div,add_zero] using! (h.div_const (c.D*c.G)).const_add 1⟩

end Transport.Proofs
end
