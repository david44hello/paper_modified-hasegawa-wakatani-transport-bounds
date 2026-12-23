/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GrowthBranches
public import Transport.Defs.Growth
public import Transport.Defs.Neutral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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

open Numerical Growth


namespace WallGrowth

lemma viscosity_wall (c : Params) :
    Tendsto (fun v => wall (atViscosity c v)) (𝓝 c.D) (𝓝 (wall (atViscosity c c.D))) := by
  have hd := c.diff_pos
  have hR : Tendsto (fun v => c.α/v) (𝓝 c.D) (𝓝 (c.α/c.D)) :=
    tendsto_const_nhds.div tendsto_id hd.ne'
  have he := ((hR.rpow_const (p := (1:ℝ)/8) (Or.inr (by norm_num))).const_mul wallConstant).mul_const
    (√(c.G/c.D))
  simp only [wall,Params.R,atViscosity,ite_eq_left hd]
  apply he.congr'
  filter_upwards [lt_mem_nhds hd] with v hv
  simp [show 0 < v from hv]

lemma viscosity_d (c : Params) :
    Tendsto (fun v => (atViscosity c v).d) (𝓝 c.D) (𝓝 0) := by
  have hd := c.diff_pos
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  have he : Tendsto (fun v => |v-c.D| / (c.κ*v)) (𝓝 c.D)
      (𝓝 (|c.D-c.D| / (c.κ*c.D))) :=
    (tendsto_id.sub_const c.D).abs.div (tendsto_id.const_mul c.κ) (by positivity)
  rw [sub_self,abs_zero,zero_div] at he
  apply he.congr'
  filter_upwards [lt_mem_nhds hd] with v hv
  simp only [Params.d,atViscosity,ite_eq_left (show 0 < v from hv)]
  rfl

lemma near_equal {c : Params} (ha : 0 < c.α) :
    ∀ᶠ v in 𝓝 c.D, correction (atViscosity c v) =
      wall (atViscosity c v)*√(wall (atViscosity c v))*(atViscosity c v).d := by
  have h := (viscosity_wall c).sqrt.mul (viscosity_d c)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 4))] with v hv
  exact (correction_branches (atViscosity c v) ha).1 (le_of_lt hv)

end WallGrowth
open WallGrowth

theorem small_mismatch (c : Params) (ha : 0 < c.α) :
    let U := Growth.wall (Growth.atViscosity c c.D)
    0 < U ∧ 0 < U*√U/(c.κ*c.D) ∧
    Tendsto (fun v => Growth.wall (Growth.atViscosity c v)) (𝓝 c.D) (𝓝 U) ∧
    Tendsto (fun v => Growth.correction (Growth.atViscosity c v) / |v-c.D|)
      (𝓝[≠] c.D) (𝓝 (U*√U/(c.κ*c.D))) ∧
    Tendsto (fun v => (Growth.atViscosity c v).generalBound) (𝓝 c.D) (𝓝 (1+U)) := by
  intro U
  have hd := c.diff_pos
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  have hp : 0 < U := wall_positive (c := atViscosity c c.D) ha
  have hw := viscosity_wall c
  have hz := (hw.mul hw.sqrt).mul (viscosity_d c)
  rw [mul_zero] at hz
  have he : Tendsto (fun v => correction (atViscosity c v)) (𝓝 c.D) (𝓝 0) :=
    hz.congr' ((near_equal ha).mono fun _ h => h.symm)
  refine ⟨hp,by positivity,hw,?_,?_⟩
  · have hl := (hw.mul hw.sqrt).div (tendsto_id.const_mul c.κ) (mul_pos hk hd).ne'
    apply (hl.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(near_equal ha).filter_mono nhdsWithin_le_nhds,
      (lt_mem_nhds hd : ∀ᶠ v in 𝓝 c.D, 0 < v).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hv hvp hne
    have hn : v ≠ c.D := hne
    have hn' := abs_ne_zero.mpr (sub_ne_zero.mpr hn)
    have hδ : (atViscosity c v).d = |v-c.D|/(c.κ*v) := by
      simp only [Params.d,atViscosity,ite_eq_left hvp]
      rfl
    rw [Pi.div_apply,id_eq,hv,hδ]
    field_simp
  · have hl := (hw.const_add 1).add he
    rw [add_zero] at hl
    apply hl.congr'
    filter_upwards with v
    unfold correction
    ring

end Transport.Proofs
end
