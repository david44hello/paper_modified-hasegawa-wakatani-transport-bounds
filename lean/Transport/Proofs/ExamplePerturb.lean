/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExampleConstants
public import Transport.Proofs.Perturbative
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

lemma d_example {c : Params} (hm : c.μ = 1/1000) (hd : c.D = 11/10000)
    (hy : c.Ly = 2*π) : c.d^2 = 1/(100*(1+π^2)) := by
  rw [Params.d,Params.κ,hy,div_self (by positivity),hm,hd,div_pow,mul_pow,
    Real.sq_sqrt (by positivity),sq_abs]
  field_simp
  ring

lemma skew_sq : skewConstant^2 = 1/(4*(1+π^2)) := by
  rw [skewConstant,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

def etaSquare (x : ℝ) := (16/5:ℝ)^2/(1600*(1+x)^2*(11/1000))
def etaLo : ℝ := 70174593/1000000000
def etaHi : ℝ := 70174594/1000000000

lemma eta_range {c : Params} (hm : c.μ = 1/1000) (hd : c.D = 11/10000)
    (ha : c.α = 10) (hg : c.G = 16/5) (hy : c.Ly = 2*π) :
    c.η ∈ Icc etaLo etaHi := by
  have he : 0 ≤ c.η := by
    have := mismatch_nonneg c
    unfold Params.η skewConstant
    rw [hg,ha,hd]
    positivity
  have heq : c.η^2 = etaSquare (π^2) := by
    rw [Params.η,div_pow,mul_pow,mul_pow,mul_pow,skew_sq,d_example hm hd hy,hg,ha,hd,
      Real.sq_sqrt (by positivity),etaSquare]
    field_simp
    norm_num
  have hl : 0 < lo := by norm_num [lo]
  obtain ⟨hp,hq⟩ := pi_bounds
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num [etaLo]) he (by decide : (2:ℕ) ≠ 0)).mp
    rw [heq]
    refine le_trans (b := etaSquare hi) (by norm_num [etaSquare,etaLo,hi]) ?_
    unfold etaSquare
    gcongr
  · apply (pow_le_pow_iff_left₀ he (by norm_num [etaHi]) (by decide : (2:ℕ) ≠ 0)).mp
    rw [heq]
    refine le_trans (b := etaSquare lo) ?_ (by norm_num [etaSquare,etaHi,lo])
    unfold etaSquare
    gcongr

def perturb (x e : ℝ) := 1 + (16/5:ℝ)^2/(16*(1+x)*(11/1000)*(1-e)^2)

lemma perturb_range {c : Params} (hd : c.D = 11/10000) (ha : c.α = 10)
    (hg : c.G = 16/5) (he : c.η ∈ Icc etaLo etaHi) :
    Example.upward c.perturbBound (7191142/1000000) := by
  have hl : 0 < lo := by norm_num [lo]
  have hh : 0 < hi := by norm_num [hi]
  have ht : 0 < 1-etaHi := by norm_num [etaHi]
  have he' : 0 < 1-c.η := lt_of_lt_of_le ht (sub_le_sub_left he.2 _)
  have heq : c.perturbBound = perturb (π^2) c.η := by
    rw [Params.perturbBound,skew_sq,hg,ha,hd,perturb]
    field_simp
    ring
  obtain ⟨hp,hq⟩ := pi_bounds
  obtain ⟨he1,he2⟩ := he
  rw [heq]
  constructor
  · refine lt_of_lt_of_le (b := perturb hi etaLo) (by norm_num [perturb,hi,etaLo]) ?_
    unfold perturb
    gcongr
  · refine le_trans (b := perturb lo etaHi) ?_ (by norm_num [perturb,lo,etaHi])
    unfold perturb
    gcongr

end Numerical

theorem perturbative_example (c : Params) (hm : c.μ = 1/1000) (hd : c.D = 11/10000)
    (ha : c.α = 10) (hg : c.G = 16/5) (hy : c.Ly = 2*π) :
    c.η ∈ Ioo (7017455/100000000:ℝ) (7017465/100000000) ∧ c.η < 1 ∧
    Example.upward c.perturbBound (7191142/1000000) ∧
    ∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (7191142/1000000) := by
  have he := eta_range hm hd ha hg hy
  have hη : c.η < 1 := he.2.trans_lt (by norm_num [etaHi])
  have h := perturb_range hd ha hg he
  refine ⟨⟨lt_of_lt_of_le (by norm_num [etaLo]) he.1,
    he.2.trans_lt (by norm_num [etaHi])⟩,hη,h,fun u hu => ?_⟩
  obtain ⟨hu1,hu2,hu3⟩ := perturbative c u hu (by rw [ha]; norm_num) hη
  exact ⟨hu1,hu2,hu3.trans h.2⟩

end Transport.Proofs
end
