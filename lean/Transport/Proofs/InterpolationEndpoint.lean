/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InterpolationWeight
public import Transport.Proofs.MasterSpectral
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

open Master

private lemma signed_reserve (hc : B2.At c c.G) (hm : m ≠ 0)
    (N : ℕ) (n q : ℕ → ℂ) :
    1/100000 * (∑ i ∈ Finset.range N, ‖q i‖^2) ≤
      (profile 0).block (lower c) (signedWave (lower c) m) N n q := by
  have hw : |signedWave (lower c) m| = (m.natAbs:ℝ) := by
    rw [Channel.lattice,wave,show (lower c).Ly = 2*π from hc.2.2.2.1]
    field_simp
  have h := lower_reserve hc m.natAbs (Int.natAbs_pos.mpr hm) N
  rw [← hw] at h
  rcases le_total 0 (signedWave (lower c) m) with hpos|hneg
  · rw [abs_of_nonneg hpos] at h
    exact h n q
  rw [abs_of_nonpos hneg] at h
  rw [← block_conj]
  simpa only [Complex.norm_conj] using h (fun i => conj (n i)) (fun i => conj (q i))

private lemma reserve_by_mode (hc : B2.At c c.G) (hu : Test (lower c) u) (ht : 0 ≤ t)
    (hs : Summable (Master.diagonal (lower c) (profile 0) u t)) (m : ℤ) :
    1/100000 * (∑' i, ‖mode (lower c) (fluct (lower c) (u.ζ-u.n)) t (m,i)‖^2) ≤
      fiber (lower c) (profile 0) u t m := by
  by_cases hm : m = 0
  · subst m
    simp [fiber_zero hu ht,fluct_mode hu.q hu.pq ht]
  have hpos := valid 0
  have hd := (hs.prod_factor m).hasSum.tendsto_sum_nat
  have hlim := (hd.add ((weight_limit hu hpos ht hm).const_mul (profile 0).γ)).add
    ((mix_limit hu hpos ht hm).const_mul 2)
  have hq := regular_norm_sum (fluct_regular hu.q.cont (lower c)) (fluct_base (lower c) hu.wq ht)
    (lower c) ht
  apply le_of_tendsto_of_tendsto (((hq.summable.prod_factor m).hasSum.tendsto_sum_nat).const_mul
    (1/100000)) hlim
  apply Eventually.of_forall
  intro N
  simp only [fluct_mode hu.q hu.pq ht,hm,↓reduceIte]
  exact (signed_reserve hc hm N (radialSeq (lower c) u.n t m)
    (radialSeq (lower c) (u.ζ-u.n) t m)).trans_eq (block_expansion hu ht hm (profile 0) N)

lemma physical_floor (hc : B2.At c c.G) (hu : Test (lower c) u) (ht : 0 ≤ t) :
    1/100000 * normSq (lower c) (fluct (lower c) (u.ζ-u.n)) t ≤
      (profile 0).form (lower c) u t := by
  obtain ⟨B,hB,hd⟩ := diagonal_sum hu ht (valid 0)
  have hv := variance_sum hu ht (profile 0)
  have hw := mixed_sum hu ht (profile 0)
  have hq := regular_norm_sum (fluct_regular hu.q.cont (lower c)) (fluct_base (lower c) hu.wq ht)
    (lower c) ht
  have group {F : ℤ × ℕ → ℝ} {b : ℝ} (h : HasSum F b) :
      HasSum (fun m => ∑' i, F (m,i)) b :=
    h.prod_fiberwise fun m => (h.summable.prod_factor m).hasSum
  have hall := ((group hd).add ((group hv).mul_left (profile 0).γ)).add ((group hw).mul_left 2)
  have hn := hasSum_le (reserve_by_mode hc hu ht hd.summable)
    ((group hq).mul_left (1/100000)) hall
  exact hn.trans (add_le_add_left (add_le_add_left hB _) _)

lemma variance_floor (hu : Test c u) (ht : 0 ≤ t) :
    (B2.γ:ℝ) * (profile 0).variance c u t ≤ 1/100000 * normSq c (fluct c (u.ζ-u.n)) t := by
  let q := fluct c (u.ζ-u.n)
  have hq : Regular q := fluct_regular hu.q.cont c
  have ha := (radial_regular (prof_cont (profile 0)) (hq.prod hq)).scale (B2.γ:ℝ)
  have hb := (hq.prod hq).scale (1/100000)
  have hw (x : ℝ) : (B2.γ:ℝ) * (profile 0).weight x ≤ 1/100000 := by
    norm_num [profile,Profile.weight,Fixture.profile,B2,cosSeries,scaleHarmonics]
    linarith only [Real.neg_one_le_cos (2*π*x)]
  have he := mean_compare ha hb c ht (by
    intro x _ y
    change (B2.γ:ℝ) * ((profile 0).weight x * (q t x y*q t x y)) ≤ 1/100000 * (q t x y*q t x y)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw x) (mul_self_nonneg _))
  rw [mean_smul,mean_smul] at he
  exact he

/-- At the zero-denominator endpoint the form pays for the entire weighted
variance term even on spatial tests that obey no evolution equation. -/
theorem endpoint_reserve (hc : B2.At c c.G) (hu : SpatialTest (lower c) u) (ht : 0 ≤ t) :
    (profile 0).den (lower c) = 0 ∧
    (B2.γ:ℝ) * (profile 0).variance (lower c) u t ≤
      1/100000 * normSq (lower c) (fluct (lower c) (u.ζ-u.n)) t ∧
    1/100000 * normSq (lower c) (fluct (lower c) (u.ζ-u.n)) t ≤
      (profile 0).form (lower c) u t :=
  ⟨lower_den c,variance_floor (test_of_spatial hu) ht,physical_floor hc (test_of_spatial hu) ht⟩

end Transport.Proofs.Interpolation
