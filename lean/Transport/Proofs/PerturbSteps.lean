/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Perturbative
public import Transport.Proofs.SkewWindow
public import Transport.Proofs.Lift
public import Transport.Proofs.Coefficients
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



namespace Skew

lemma initial_eq (c : Params) (u : Fields) : weighted c u 1 0 = energy c u 0 := by
  simp [weighted,energy]

lemma small_error {c : Params} {u : Fields} (hu : Solution c u .stressFree) (ha : 0 < c.α) :
    Tendsto (fun T => skewConstant*√((c.G*avg (flux c u) T + energy c u 0/T)/c.α)*
      (√(normSq c (u.pv c) 0/T/c.μ)/c.κ)) atTop (𝓝 0) := by
  obtain ⟨_,⟨b,hb⟩,_⟩ := from_lift c _ (channel_lift c u _ hu)
  let A := skewConstant * √((c.G*b + energy c u 0)/c.α)
  have hm : Tendsto (fun T : ℝ => normSq c (u.pv c) 0/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := (((hm.div_const c.μ).sqrt.div_const c.κ).const_mul A)
  simp only [zero_div,Real.sqrt_zero,mul_zero] at ht
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  have hK : 0 < skewConstant := by unfold skewConstant; positivity
  have hg := c.drop_pos
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    show ∀ᶠ T in atTop, avg (flux c u) T ≤ b from hb] with T hT hF
  have he := div_le_self (energy_nonneg c u 0) hT
  unfold A
  gcongr

end Skew

theorem perturbative_joint (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (T : ℝ) (hT : 0 < T) :
    let w := √(avg (normSq c (Lifted.w c u)) T)
    let v := √(avg (gradSq c u.n) T)
    let E := c.α*w^2 + c.D*v^2
    E ≤ c.G*avg (flux c u) T + energy c u 0/T ∧
    w*v ≤ E/(2*√(c.α*c.D)) ∧
    √(avg (normSq c (fluct c (u.pv c))) T) ≤
      c.G/2 + c.d*v + √(normSq c (u.pv c) 0/T/c.μ)/c.κ := by
  intro w v E
  have hj := Skew.joint_cost hu hT
  rw [SpectralFlux.rms_w,Skew.initial_eq] at hj
  have hq := Skew.q_ceiling hu hT
  rw [Skew.q_norm hu hT] at hq
  exact ⟨hj,Skew.product_cost ha c.diff_pos (le_refl E),hq⟩

theorem perturbative_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) :
    let F := avg (flux c u)
    let E := fun T => c.G*F T + energy c u 0/T
    let e := fun T => skewConstant*√(E T/c.α)*(√(normSq c (u.pv c) 0/T/c.μ)/c.κ)
    Tendsto e atTop (𝓝 0) ∧ ∀ T > 0,
      F T ≤ skewConstant*c.G/(2*√c.α)*√(E T) +
        c.η*(F T + energy c u 0/(c.G*T)) + e T := by
  intro F E e
  refine ⟨Skew.small_error hu ha,fun T hT => ?_⟩
  have hw := Skew.finite_window hu ha hT
  rw [Skew.initial_eq] at hw
  have he : 0 ≤ c.G*avg (flux c u) T + energy c u 0/T := by
    have hn := mul_nonneg c.coupling_nonneg
      (sq_nonneg (√(avg (normSq c (Lifted.w c u)) T)))
    have hv := mul_nonneg c.diff_pos.le (sq_nonneg (√(avg (gradSq c u.n) T)))
    exact (add_nonneg hn hv).trans (perturbative_joint c u hu ha T hT).1
  refine hw.trans_eq ?_
  unfold e E F Params.η
  have hg := c.drop_pos
  have hd := c.diff_pos
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  rw [Real.sqrt_div he]
  field_simp
  ring

theorem perturbative_limit (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) :
    let L := limsup (avg (flux c u)) atTop
    0 ≤ L ∧ (1-c.η)*L ≤ skewConstant*c.G^((3:ℝ)/2)/(2*√c.α)*√L ∧
    (c.η < 1 → L ≤ skewConstant^2*c.G^3/(4*c.α*(1-c.η)^2)) := by
  obtain ⟨_,hb,hl,hn⟩ := from_lift c _ (channel_lift c u _ hu)
  intro L
  have hg := c.drop_pos
  have hp : c.G^((3:ℝ)/2) = c.G*√c.G := by
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hg,Real.rpow_one,Real.sqrt_eq_rpow]
  have hx : (1-c.η)*L ≤ skewConstant*c.G^((3:ℝ)/2)/(2*√c.α)*√L := by
    refine (Skew.limit_bound hu ha hb hl).trans_eq ?_
    rw [Real.sqrt_div (mul_nonneg hg.le hn),Real.sqrt_mul hg.le,hp]
    unfold L
    ring
  refine ⟨hn,hx,fun he => ?_⟩
  have hs := sub_pos.mpr he
  have hn' : 0 ≤ L := hn
  rcases hn'.eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  have hv := pow_le_pow_left₀ (mul_pos hs hz).le hx 2
  rw [hp,mul_pow,mul_pow,Real.sq_sqrt hz.le,div_pow,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt hg.le,Real.sq_sqrt ha.le] at hv
  field_simp at hv ⊢
  linarith only [hv]

end Transport.Proofs
end
