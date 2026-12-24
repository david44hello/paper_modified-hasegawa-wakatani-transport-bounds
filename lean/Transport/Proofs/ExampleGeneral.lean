/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExamplePerturb
public import Transport.Proofs.Conversion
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

def powerTerm (c : Params) := c.b ^ ((4:ℝ)/3) / (c.D*c.G)
def linearTerm (c : Params) := c.b^2 / (2*√c.a) / (c.D*c.G)

lemma general_split (c : Params) (ha : 0 < c.α) :
    c.generalBound = 1 + scale c + min (powerTerm c) (linearTerm c) := by
  have hd := mul_pos c.diff_pos c.drop_pos
  have he : c.a / (c.D*c.G) = scale c := by rw [a_eq,mul_div_cancel_right₀ _ hd.ne']
  rw [← convert_flux c ha,Params.fluxBound,add_div,← min_div_div_right hd.le,he,← add_assoc]
  rfl

lemma power_cube (c : Params) : powerTerm c ^ 3 = 4 * scale c ^ 4 * c.d^2 := by
  have hD := c.diff_pos
  have hG := c.drop_pos
  rw [powerTerm,div_pow,← Real.rpow_mul_natCast (b_nonneg c)]
  norm_num only [Nat.cast_ofNat,show (4:ℝ)/3*3=4 by norm_num,Real.rpow_ofNat]
  rw [b_four,scale_four]
  field_simp
  ring

lemma linear_square (c : Params) (ha : 0 < c.α) :
    linearTerm c ^ 2 = scale c ^ 3 * c.d^2 := by
  have hu := scale_pos ha
  have hd := mul_pos c.diff_pos c.drop_pos
  have hD := c.diff_pos
  have hG := c.drop_pos
  have hp : 0 < c.a := by rw [a_eq]; positivity
  rw [linearTerm,b_sq,div_pow,div_pow,mul_pow 2,Real.sq_sqrt hp.le,a_eq,
    mul_pow _ (√(c.D*c.G)), Real.sq_sqrt hd.le]
  field_simp

def baseLo : ℝ := 3649384353/100000000
def baseHi : ℝ := 3649384354/100000000
def linLo : ℝ := 66868647/10000000
def linHi : ℝ := 66868648/10000000

lemma base_range {c : Params} (hm : c.μ = 1/1000) (hd : c.D = 11/10000)
    (ha : c.α = 10) (hg : c.G = 16/5) : scale c ∈ Icc baseLo baseHi := by
  have hp := scale_pos (c := c) (by rw [ha]; norm_num)
  have he : c.R = 10000 := by rw [Params.R,ha,hm]; norm_num
  have h4 := scale_four c
  rw [hg,hd,he,show √(10000:ℝ) = 100 by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at h4
  have hl : 0 < pLo := by norm_num [pLo]
  obtain ⟨hp1,hp2⟩ := pi_bracket
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num [baseLo]) hp.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [h4]
    refine le_trans (b := 8/(1215*pHi)*100*((16/5:ℝ)/(11/10000))^2)
      (by norm_num [baseLo,pHi]) ?_
    gcongr
  · apply (pow_le_pow_iff_left₀ hp.le (by norm_num [baseHi]) (by decide : (4:ℕ) ≠ 0)).mp
    rw [h4]
    refine le_trans (b := 8/(1215*pLo)*100*((16/5:ℝ)/(11/10000))^2)
      ?_ (by norm_num [baseHi,pLo])
    gcongr

lemma correction_range {c : Params} (ha : 0 < c.α)
    (hb : scale c ∈ Icc baseLo baseHi) (hd : c.d^2 = 1/(100*(1+π^2))) :
    linLo ≤ min (powerTerm c) (linearTerm c) ∧ min (powerTerm c) (linearTerm c) ≤ linHi := by
  have hD := c.diff_pos
  have hG := c.drop_pos
  have hl : 0 < lo := by norm_num [lo]
  have hh : 0 < hi := by norm_num [hi]
  have hu := scale_pos ha
  have h1 : 0 < baseLo := by norm_num [baseLo]
  have h2 : 0 < baseHi := by norm_num [baseHi]
  have h3 : 0 < linLo := by norm_num [linLo]
  have ht : 0 ≤ linearTerm c := by unfold linearTerm; positivity
  obtain ⟨hb1,hb2⟩ := hb
  obtain ⟨hp,hq⟩ := pi_bounds
  refine ⟨le_min ?_ ?_,(min_le_right _ _).trans ?_⟩
  · have hn : 0 ≤ powerTerm c := by
      have := b_nonneg c
      unfold powerTerm
      positivity
    apply (pow_le_pow_iff_left₀ h3.le hn (by decide : (3:ℕ) ≠ 0)).mp
    rw [power_cube,hd]
    refine le_trans (b := 4*baseLo^4*(1/(100*(1+hi)))) (by norm_num [linLo,baseLo,hi]) ?_
    gcongr
  · apply (pow_le_pow_iff_left₀ h3.le ht (by decide : (2:ℕ) ≠ 0)).mp
    rw [linear_square c ha,hd]
    refine le_trans (b := baseLo^3*(1/(100*(1+hi)))) (by norm_num [linLo,baseLo,hi]) ?_
    gcongr
  · apply (pow_le_pow_iff_left₀ ht (by norm_num [linHi]) (by decide : (2:ℕ) ≠ 0)).mp
    rw [linear_square c ha,hd]
    refine le_trans (b := baseHi^3*(1/(100*(1+lo)))) ?_ (by norm_num [linHi,baseHi,lo])
    gcongr

end Numerical

theorem general_example (c : Params) (hm : c.μ = 1/1000) (hd : c.D = 11/10000)
    (ha : c.α = 10) (hg : c.G = 16/5) (hy : c.Ly = 2*π) :
    Example.upward c.generalBound (44180709/1000000) ∧
    ∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (44180709/1000000) := by
  have hp : 0 < c.α := by rw [ha]; norm_num
  have hb := base_range hm hd ha hg
  obtain ⟨hl,hu⟩ := correction_range hp hb (d_example hm hd hy)
  have h : Example.upward c.generalBound (44180709/1000000) := by
    rw [general_split c hp]
    obtain ⟨h1,h2⟩ := hb
    unfold baseLo at h1
    unfold baseHi at h2
    unfold linLo at hl
    unfold linHi at hu
    constructor <;> linarith only [h1,h2,hl,hu]
  refine ⟨h,fun u hs => ?_⟩
  obtain ⟨hu1,hu2,hu3⟩ := (general_transport c u hs hp).2
  exact ⟨hu1,hu2,hu3.trans h.2⟩

end Transport.Proofs
end
