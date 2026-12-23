/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Initial
public import Transport.Proofs.ExcursionInitial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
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


namespace StartField
open Initial
variable {c : Params} {u : Fields} {x : ℝ} {f g : Field}

def waveField (a : ℝ) (j k : ℕ) (θ : ℝ) : Field := a • mode j k θ

lemma wave_smooth (a : ℝ) (j k : ℕ) (θ : ℝ) : smooth (waveField a j k θ) := by
  apply smooth.smul
  unfold smooth mode
  fun_prop

lemma wave_dx (a : ℝ) (j k : ℕ) (θ : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dx (waveField a j k θ) 0 x y =
      a * (Real.cos (j*π*x)*(j*π)*Real.cos (k*y+θ)) := by
  exact (((((hasDerivAt_id' x).const_mul ((j:ℝ)*π)).sin.mul_const
    (Real.cos (k*y+θ))).const_mul a).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one x hx)) |>.trans (by ring)

lemma wave_dy (a : ℝ) (j k : ℕ) (θ x y : ℝ) :
    dy (waveField a j k θ) 0 x y =
      a * (Real.sin (j*π*x)*(-Real.sin (k*y+θ)*k)) := by
  exact ((((((hasDerivAt_id' y).const_mul (k:ℝ)).add_const θ).cos.const_mul
    (Real.sin (j*π*x))).const_mul a).deriv).trans (by ring)

lemma wave_lap (a : ℝ) (j k : ℕ) (θ : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    lap (waveField a j k θ) 0 x y = -spectrum j k * waveField a j k θ 0 x y := by
  have h1 := (((((hasDerivAt_id' x).const_mul ((j:ℝ)*π)).cos.mul_const ((j:ℝ)*π)).mul_const
    (Real.cos (k*y+θ))).const_mul a).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  have h2 := (((((((hasDerivAt_id' y).const_mul (k:ℝ)).add_const θ).sin.neg.mul_const
    (k:ℝ)).const_mul (Real.sin (j*π*x))).const_mul a).deriv)
  have ex := derivWithin_congr (s := Icc (0:ℝ) 1) (x := x)
    (f₁ := fun r => dx (waveField a j k θ) 0 r y)
    (f := fun r => a*(Real.cos (j*π*r)*(j*π)*Real.cos (k*y+θ)))
    (fun _ hr => wave_dx a j k θ hr y) (wave_dx a j k θ hx y)
  have ey := congrArg (fun h => deriv h y) (funext (wave_dy a j k θ x))
  rw [lap,show dx (dx (waveField a j k θ)) 0 x y = _ from ex.trans h1,show dy (dy (waveField a j k θ)) 0 x y = _ from ey.trans h2]
  simp only [spectrum,waveField,mode,Pi.smul_apply,smul_eq_mul]
  ring

lemma wave_bound (a : ℝ) (ha : 0 ≤ a) (j k : ℕ) (θ : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) : |dx (waveField a j k θ) 0 x y| ≤ a*(j*π) := by
  rw [wave_dx _ _ _ _ hx,abs_mul,abs_of_nonneg ha,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ j*π)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity)
    (Real.abs_cos_le_one _)).trans (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _))) ha

end StartField
open StartField

theorem initial_mode (j k : ℕ) (θ ψ : ℝ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    let φ := (1/100000:ℝ) • Initial.mode j k θ
    let n := (1/10000:ℝ) • Initial.mode j k ψ
    lap φ 0 x y = -spectrum j k * φ 0 x y ∧
    |dx (lap φ-n) 0 x y| ≤ j*π*(spectrum j k+10)/100000 := by
  intro φ n
  refine ⟨wave_lap _ _ _ _ hx y,?_⟩
  have hd : dx (lap φ-n) 0 x y = -spectrum j k * dx φ 0 x y - dx n 0 x y := by
    have hp : smooth φ := wave_smooth _ _ _ _
    have hn : smooth n := wave_smooth _ _ _ _
    exact (((hp.hasDx le_rfl hx y).const_mul (-spectrum j k)).sub (hn.hasDx le_rfl hx y) |>.congr
      (fun _ hr => congrArg (· - _) (wave_lap _ _ _ _ hr y))
      (congrArg (· - _) (wave_lap _ _ _ _ hx y))).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  rw [hd]
  apply (abs_sub _ _).trans
  have hs : 0 ≤ spectrum j k := by unfold spectrum; positivity
  rw [abs_mul,abs_neg,abs_of_nonneg hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (wave_bound (1/100000) (by norm_num) j k θ hx y) hs)
    (wave_bound (1/10000) (by norm_num) j k ψ hx y)).trans_eq ?_
  ring

end Transport.Proofs
end
