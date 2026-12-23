/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallLimits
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



namespace WallLimits

def factor (c : Params) := 1/√(3*π)*c.R^((1:ℝ)/4)

lemma factor_nonneg (c : Params) : 0 ≤ factor c := by
  have hr : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  unfold factor
  positivity

lemma factor_sq (c : Params) : factor c ^ 2 = √c.R/(3*π) := by
  have hr : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  rw [factor,mul_pow,div_pow,StrainWidth.quarter_sq hr,Real.sq_sqrt (by positivity)]
  ring

lemma scale_bound {c : Params} {Z P U W : ℝ} (hz : 0 ≤ Z) (hp : 0 ≤ P)
    (hw : W^2 ≤ 2/(3*π)*√(Z*P)) (h1 : Z ≤ U) (h2 : P ≤ c.R/4*U) :
    W ≤ factor c*√U := by
  have hU := hz.trans h1
  have hr : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  have hx : √(U*(c.R/4*U)) = √c.R*U/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),div_pow,mul_pow,Real.sq_sqrt hr]
    ring
  have := factor_nonneg c
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,factor_sq,Real.sq_sqrt hU]
  refine hw.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul h1 h2 hp hU)) (by positivity : 0 ≤ 2/(3*π))).trans_eq ?_)
  rw [hx]
  ring

lemma strain_variance {c : Params} {u : Fields} {T : ℝ}
    (hu : Solution c u .stressFree) (ha : 0 < c.α) (ht : 0 < T) :
    WallStrain.W c u T ≤ factor c*√(Variant.Q c u T + (2*normSq c u.ζ 0/c.α)/T) := by
  obtain ⟨_,_,hw,hp⟩ := wall_strain_time c u hu T ht
  obtain ⟨hz,hd⟩ := vorticity_bounds c u hu ha T ht
  have hm := c.visc_pos
  have hn := normSq_nonneg c u.ζ 0
  refine scale_bound (avg_nonneg (normSq_nonneg _ _) ht) (avg_nonneg (gradSq_nonneg _ _) ht)
    (hw.trans hp) ?_ ?_
  · refine hz.trans (add_le_add le_rfl ?_)
    field_simp
    linarith
  · rw [Params.R]
    apply (le_div_iff₀' hm).mpr hd |>.trans_eq
    unfold Variant.Q
    field_simp
    ring

end WallLimits

theorem strain_error (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ T > 0, 0 ≤ e T ∧
      WallStrain.W c u T ≤ 1/√(3*π)*c.R^((1:ℝ)/4)*√(Variant.Q c u T) + e T := by
  let a := 2*normSq c u.ζ 0/c.α
  have ha' : 0 ≤ a := div_nonneg (by have := normSq_nonneg c u.ζ 0; positivity) ha.le
  have ht := ((WallLimits.zero a).sqrt.const_mul (WallLimits.factor c))
  rw [Real.sqrt_zero,mul_zero] at ht
  have hn := WallLimits.factor_nonneg c
  refine ⟨fun T => WallLimits.factor c * √(a/T),ht,fun T hT => ⟨by positivity,?_⟩⟩
  have hq : 0 ≤ Variant.Q c u T := avg_nonneg (normSq_nonneg _ _) hT
  refine (WallLimits.strain_variance hu ha hT).trans ?_
  change WallLimits.factor c * √(Variant.Q c u T + a/T) ≤ WallLimits.factor c * √(Variant.Q c u T) + _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Shared.sqrt_split _ _ hq (div_nonneg ha' hT.le)) hn

end Transport.Proofs
end
