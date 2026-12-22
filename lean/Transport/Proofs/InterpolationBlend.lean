/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InterpolationWeight
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Interpolation
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

variable {r : ℝ}

lemma entry_blend (c : Params) (hg : c.G = (1-r)*(57/20)+r*(16/5))
    (k s : ℝ) (n q a b w : ℂ) :
    Tail.entry (profile r) c k s n q ((r:ℂ)*a) ((r:ℂ)*b) w =
    (1-r)*Tail.entry (profile 0) (lower c) k s n q 0 0 w +
      r*Tail.entry (B2.profile 1) (upper c) k s n q a b w -
        r*(1-r)*B2.γ*realPair q (q+w) := by
  have hz (v : ℂ) : realPair 0 v = 0 := by simp [realPair]
  simp only [Tail.entry_exact,Profile.commonLoss,profile,lower,upper,Fixture.profile,
    Transfer.pair_scale,Tail.pair_sum,Tail.pair_self,hz,zero_mul,mul_zero,
    add_zero,one_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),hg]
  ring

theorem block_blend (c : Params) (hg : c.G = (1-r)*(57/20)+r*(16/5))
    (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    (profile r).block c k N n q =
    (1-r)*(profile 0).block (lower c) k N n q +
      r*(B2.profile 1).block (upper c) k N n q - r*(1-r)*B2.γ*weightSum N q := by
  rw [block_entry, block_entry, block_entry, weightSum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA : (profile r).a = scaleHarmonics r B2.a := rfl
  have hB : (profile r).b = scaleHarmonics r B2.b := rfl
  have h0A : (profile 0).a = scaleHarmonics 0 B2.a := rfl
  have h0B : (profile 0).b = scaleHarmonics 0 B2.b := rfl
  rw [hA,hB,Transfer.action_scale B2.a N n i r,Transfer.action_scale B2.b N q i r,
    h0A,h0B,slope_zero,slope_zero]
  exact entry_blend c hg k _ _ _ _ _ _

theorem interpolated_positive (hc : B2.At c c.G) (hr : r ∈ Icc (0:ℝ) 1)
    (hg : c.G = (1-r)*(57/20)+r*(16/5)) (hp : (B2.profile 1).BlocksPositive (upper c)) :
    (profile r).BlocksPositive c := by
  intro m hm N n q
  have hw : wave c m = (m:ℝ) := by
    rw [wave,hc.2.2.2.1]
    field_simp
  have h1 := hp m hm N n q
  change 0 ≤ (B2.profile 1).block (upper c) (wave c m) N n q at h1
  rw [hw] at h1
  rw [hw,block_blend c hg]
  have h0 := weighted_reserve hc m hm N n q hr
  linarith only [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr h0),mul_nonneg hr.1 h1]

end Transport.Proofs.Interpolation
