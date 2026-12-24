/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExampleWalls
public import Transport.Proofs.CoupledFlux
public import Transport.Proofs.UniformWall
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

def pLo : ℝ := 3141592653589/1000000000000
def pHi : ℝ := 3141592653590/1000000000000

lemma pi_bracket : pLo ≤ π ∧ π ≤ pHi := by
  unfold pLo pHi
  constructor
  · linarith only [Real.pi_gt_d20]
  · linarith only [Real.pi_lt_d20]

lemma enclose {n m : ℕ} {x a l u : ℝ} (hn : n ≠ 0) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (he : x^n = a/π^m) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h1 : l^n < a/pHi^m) (h2 : a/pLo^m < u^n) : x ∈ Ioo l u := by
  have hlo : 0 < pLo := by norm_num [pLo]
  obtain ⟨hp,hq⟩ := pi_bracket
  constructor
  · apply (pow_lt_pow_iff_left₀ hl hx hn).mp
    rw [he]
    exact h1.trans_le (by gcongr)
  · apply (pow_lt_pow_iff_left₀ hx hu hn).mp
    rw [he]
    exact lt_of_le_of_lt (by gcongr) h2

lemma wall_pow : wallConstant^4 = 8/(1215*π) := by
  unfold wallConstant
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num [Real.rpow_neg_one]
  ring

lemma coupled_relation :
    coupledConstant = ((2:ℝ)^((3:ℝ)/8)*wallConstant)^((16:ℝ)/15) := by
  have hc : 0 < coupledConstant := by unfold coupledConstant; positivity
  have := wall_pos
  apply (pow_left_inj₀ hc.le (by positivity) (by decide : (15:ℕ) ≠ 0)).mp
  rw [Coupled.factor,← Real.rpow_mul_natCast (by positivity)]
  norm_num only [Nat.cast_ofNat,show (16:ℝ)/15*15=16 by norm_num,Real.rpow_ofNat]
  rw [mul_pow _ wallConstant,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show wallConstant^16 = (wallConstant^4)^4 by rw [← pow_mul],wall_pow]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)/8*16=6 by norm_num,Real.rpow_ofNat]
  ring

end Numerical

theorem wirtinger_decimal :
    3/(4*π^((4:ℝ)/3)) ∈ Ioo (1630025/10000000:ℝ) (1630035/10000000) := by
  apply enclose (m := 4) (a := 27/64) (by decide : (3:ℕ) ≠ 0)
    (by positivity) (by norm_num)
  · rw [div_pow,mul_pow,← Real.rpow_mul_natCast pi_pos.le]
    norm_num
    ring
  all_goals norm_num [pLo,pHi]

theorem wall_decimal :
    wallConstant ∈ Ioo (2139635/10000000:ℝ) (2139645/10000000) ∧
    wallConstant < 214/1000 := by
  suffices h : wallConstant ∈ Ioo (2139635/10000000:ℝ) (2139645/10000000) from
    ⟨h,h.2.trans (by norm_num)⟩
  apply enclose (m := 1) (a := 8/1215) (by decide : (4:ℕ) ≠ 0) wall_pos.le (by norm_num)
  · rw [wall_pow]
    ring
  all_goals norm_num [pLo,pHi]

theorem coupled_decimal :
    coupledConstant ∈ Ioo (2547465/10000000:ℝ) (2547475/10000000) ∧
    coupledConstant < 25475/100000 ∧
    coupledConstant = ((2:ℝ)^((3:ℝ)/8)*wallConstant)^((16:ℝ)/15) := by
  have hc : 0 < coupledConstant := by unfold coupledConstant; positivity
  suffices h : coupledConstant ∈ Ioo (2547465/10000000:ℝ) (2547475/10000000) from
    ⟨h,h.2.trans (by norm_num),coupled_relation⟩
  apply enclose (m := 4) (a := (2/3:ℝ)^16 * 4 / 15^4)
    (by decide : (15:ℕ) ≠ 0) hc.le (by norm_num)
  · rw [Coupled.factor]
    ring
  all_goals norm_num [pLo,pHi]

theorem mismatch_decimal :
    mismatchConstant ∈ Ioo (2031455/10000000:ℝ) (2031465/10000000) ∧
    mismatchConstant < 20315/100000 := by
  suffices h : mismatchConstant ∈ Ioo (2031455/10000000:ℝ) (2031465/10000000) from
    ⟨h,h.2.trans (by norm_num)⟩
  unfold mismatchConstant
  apply enclose (m := 1) (a := 32/1215) (by decide : (3:ℕ) ≠ 0)
    (by positivity) (by norm_num)
  · rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    ring
  all_goals norm_num [pLo,pHi]

theorem wirtinger_example (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hd : c.D = 1/1000) (hg : c.G = 2) (ha : 0 < c.α) :
    Upper (c.nu (avg (flux c u))) (25875064/1000000) := by
  obtain ⟨hb,hl,hw⟩ := wirtinger c u hu he ha
  exact ⟨hb,hl,hw.trans (lower_wall c hd hg).2⟩

end Transport.Proofs
end
