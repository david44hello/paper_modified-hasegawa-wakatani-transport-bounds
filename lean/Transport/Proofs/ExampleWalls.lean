/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExamplePrice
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

open Numerical


namespace Numerical

def scale8 (a g x : ℝ) := 8^2/(1215^2*x)*(a/(1/1000))*(g/(1/1000)^2)^2

lemma scale_power (c : Params) (hd : c.D = 1/1000) (he : c.μ = c.D) :
    scale c ^ 8 = scale8 c.α (c.G^2) (π^2) := by
  have hr : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
  rw [show (8:ℕ) = 4*2 by rfl,pow_mul,scale_four,mul_pow,mul_pow,Real.sq_sqrt hr,
    div_pow,div_pow,mul_pow,Params.R,he,hd,scale8]

lemma closed {n : ℕ} {u b : ℝ} (hn : n ≠ 0) (h : 0 ≤ u) (hb : 1 ≤ b)
    (hl : (b-1/1000000)^n < u^n) (hu : u^n ≤ b^n) :
    Example.upward (max 1 u) b := by
  have h1 : 0 ≤ b-1/1000000 := by linarith
  exact ⟨((pow_lt_pow_iff_left₀ h1 h hn).mp hl).trans_le (le_max_right _ _),
    max_le hb ((pow_le_pow_iff_left₀ h (zero_le_one.trans hb) hn).mp hu)⟩

lemma wall_point (c : Params) (hd : c.D = 1/1000) (he : c.μ = c.D)
    {a g b : ℝ} (ha : c.α = a) (hg : c.G^2 = g) (hb : 1 ≤ b)
    (hl : (b-1/1000000)^8 < scale8 a g hi)
    (hu : scale8 a g lo ≤ b^8) :
    Example.upward c.equalBound b := by
  have hn : 0 ≤ scale c := by
    unfold scale
    have hR : 0 ≤ c.R := div_nonneg c.coupling_nonneg c.visc_pos.le
    have := wall_pos
    positivity
  have ha' : 0 ≤ a := ha ▸ c.coupling_nonneg
  have hlow : 0 < lo := by norm_num [lo]
  apply closed (by decide : (8:ℕ) ≠ 0) hn hb
  · rw [scale_power c hd he,ha,hg]
    apply hl.trans_le
    unfold scale8
    have := pi_bounds.2
    gcongr
  · rw [scale_power c hd he,ha,hg]
    apply le_trans _ hu
    unfold scale8
    have := pi_bounds.1
    gcongr

def wirtinger3 (x : ℝ) := 3^3/(4^3*x^2)*(2000:ℝ)^2

lemma lower_wall (c : Params) (hd : c.D = 1/1000) (hg : c.G = 2) :
    Example.upward c.wirtingerBound (25875064/1000000) := by
  let v := 3 / (4 * π ^ ((4:ℝ)/3)) * (c.G/c.D) ^ ((2:ℝ)/3)
  have ht := div_pos c.drop_pos c.diff_pos
  have hp : 0 ≤ v := by unfold v; positivity
  have h3 : v^3 = wirtinger3 (π^2) := by
    unfold v wirtinger3
    rw [mul_pow,div_pow,mul_pow,← Real.rpow_mul_natCast pi_pos.le,
      ← Real.rpow_mul_natCast ht.le,hg,hd]
    norm_num
    ring
  have hl : 0 < lo := by norm_num [lo]
  apply closed (by decide : (3:ℕ) ≠ 0) hp (by norm_num)
  · rw [h3]
    refine lt_of_lt_of_le (b := wirtinger3 hi) (by norm_num [wirtinger3,hi]) ?_
    have := pi_bounds.2
    unfold wirtinger3
    gcongr
  · rw [h3]
    refine le_trans (b := wirtinger3 lo) ?_ (by norm_num [wirtinger3,lo])
    have := pi_bounds.1
    unfold wirtinger3
    gcongr

end Numerical

theorem analytical_walls (c : Params) (he : c.μ = c.D)
    (hd : c.D = 1/1000) (ha : c.α = 1/10) (hg : c.G = 2) :
    Example.upward c.wirtingerBound (25875064/1000000) ∧
    Example.upward c.equalBound (17015941/1000000) := by
  refine ⟨lower_wall c hd hg,?_⟩
  apply wall_point c hd he ha (show c.G^2 = 4 by rw [hg]; norm_num)
  all_goals norm_num [scale8,lo,hi]

theorem analytical_5 (c : Params) (hc : B5.At c 2) :
    Example.upward (c.equalBound) (17015941/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (17015941/1000000)) := by
  obtain ⟨hm,hd,ha,_,hg⟩ := hc
  have he := hm.trans hd.symm
  norm_num [B5] at hd ha
  have h := (analytical_walls c he hd ha hg).2
  refine ⟨h,fun u hu => ?_⟩
  obtain ⟨hb,hl,hc⟩ := equal_transport c u hu he (by rw [ha]; norm_num)
  exact ⟨hb,hl,hc.trans h.2⟩

theorem analytical_ray_walls (c : Params) (he : c.μ = c.D) (hd : c.D = 1/1000) :
    (c.α = 1/10 → c.G = 1 → Example.upward c.equalBound (12032087/1000000)) ∧
    (c.α = 1 → c.G = √10 → Example.upward c.equalBound (28532575/1000000)) := by
  constructor
  · intro ha hg
    apply wall_point c hd he ha (show c.G^2 = 1 by rw [hg]; norm_num)
    all_goals norm_num [scale8,lo,hi]
  · intro ha hg
    apply wall_point c hd he ha (show c.G^2 = 10 by rw [hg,Real.sq_sqrt (by norm_num)])
    all_goals norm_num [scale8,lo,hi]

end Transport.Proofs
end
