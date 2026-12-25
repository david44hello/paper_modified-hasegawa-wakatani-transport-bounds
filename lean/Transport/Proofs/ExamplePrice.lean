/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Examples
public import Transport.Proofs.WeightCertificates
public import Transport.Proofs.RadialBounds
public import Transport.Proofs.CosineWeights
public import Transport.Proofs.ChannelWall
public import Transport.Proofs.Lift
public import Transport.Proofs.Coefficients
public import Transport.Proofs.Reductions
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

namespace Numerical
open Weight

def lo : ℝ := 9869604401/1000000000
def hi : ℝ := 9869604402/1000000000

lemma pi_bounds : lo ≤ π^2 ∧ π^2 ≤ hi := by
  unfold lo hi
  constructor
  · nlinarith only [Real.pi_gt_d20]
  · nlinarith only [Real.pi_lt_d20,Real.pi_pos]

def entry (a x k : ℝ) :=
  let s := x + k^2
  k^2 / ((1+s)^2 * (a + 1/1000*s^2/(1+s)))

def largest (a x : ℝ) :=
  max (max (entry a x 1) (entry a x 2)) (max (entry a x 3) (entry a x 4))

def value (a g x : ℝ) := 1 + 8283/10000*g*largest a x/(4*(1/1000))

lemma entry_anti {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ y) (k : ℝ) :
    entry a y k ≤ entry a x k := by
  have hs : x+k^2 ≤ y+k^2 := by linarith
  have hy := hx.trans h
  have hr : 1/1000*(x+k^2)^2/(1+(x+k^2)) ≤ 1/1000*(y+k^2)^2/(1+(y+k^2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ (y+k^2)+(x+k^2)+(x+k^2)*(y+k^2) by positivity)]
  unfold entry
  dsimp only
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  exact mul_le_mul (by gcongr) (add_le_add le_rfl hr) (by positivity) (by positivity)

lemma largest_anti {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ y) :
    largest a y ≤ largest a x :=
  max_le_max (max_le_max (entry_anti ha hx h 1) (entry_anti ha hx h 2))
    (max_le_max (entry_anti ha hx h 3) (entry_anti ha hx h 4))

lemma value_anti {a g x y : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hx : 0 ≤ x) (h : x ≤ y) :
    value a g y ≤ value a g x := by
  unfold value
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (largest_anti ha hx h) (by positivity)) (by norm_num))

lemma first_eq {c : Params} (hd : c.D = 1/1000) (k : ℝ) :
    Weight.d c 1 k = entry c.α (π^2) k := by
  simp only [Weight.d,spectrum,Nat.cast_one,one_mul,H,hd,entry]

lemma B_eq {c : Params} (hd : c.D = 1/1000) :
    Weight.B c = largest c.α (π^2) := by
  simp only [B,largest,first_eq hd]

lemma above {c : Params} {a g b : ℝ} (hd : c.D = 1/1000) (ha : c.α = a)
    (hg : c.G^2 = g) (hp : 0 < a)
    (hl : b-1/1000000 < value a g hi) (hu : value a g lo ≤ b) :
    Example.upward (Example.weighted c) b := by
  have hg' : 0 ≤ g := hg ▸ sq_nonneg c.G
  rw [Example.weighted,B_eq hd,hg,ha,hd]
  exact ⟨hl.trans_le (value_anti hp hg' (sq_nonneg π) pi_bounds.2),
    (value_anti hp hg' (by norm_num [lo]) pi_bounds.1).trans hu⟩

lemma physical {c : Params} {b : ℝ} (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 2*π) (h : Example.upward (Example.weighted c) b) (u : Fields)
    (hu : Solution c u .stressFree) : Upper (c.nu (avg (flux c u))) b := by
  have hw := (weighted_pv c u hu he ha hL _ (weight_minima 8).1 (8283/10000)
    (by constructor <;> norm_num) weight_eight).1
  apply upper_nu c _ hw.1 hw.2.1
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right hw.2.2
    (mul_pos c.diff_pos c.drop_pos).le)).trans (le_trans (le_of_eq ?_) h.2)
  have hg := c.drop_pos
  have hd := c.diff_pos
  unfold Example.weighted
  field_simp

end Numerical

end Transport.Proofs
end
