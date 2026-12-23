/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ArchiveStrict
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
open Real Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


open Finset

namespace FullSections

lemma low_indices (P : Profile) (c : Params) (k : ℝ) (J d N : ℕ)
    (n q : ℕ → ℂ) (hN : J+d ≤ N) (hb : P.Band d)
    (m : ℝ) (hm : 0 < m)
    (hh : m * modeMass N (high J n) (high J q) ≤ P.block c k N (high J n) (high J q))
    (hl : 0 < P.augmented c k J d m n q) : 0 < P.block c k N n q := by
  have h := mul_le_mul_of_nonneg_left (mass_mono hN (high J n) (high J q)) hm.le
  rw [Profile.augmented,Tail.block_delta P c k hb hN] at hl
  linarith only [h,hh,hl]

lemma strict_radial (P : Profile) (c : Params) (hv : P.Valid) (k : ℝ) (hk : 0 < k)
    (J d : ℕ) (hb : P.Band d) (ht : Tail.passes P c k J)
    (hcut : ∀ n q : ℕ → ℂ, (∃ i < J+d, n i ≠ 0 ∨ q i ≠ 0) →
      0 < P.augmented c k J d (Tail.margin P c k J) n q)
    (N : ℕ) (n q : ℕ → ℂ) (hz : ∃ i < N, n i ≠ 0 ∨ q i ≠ 0) :
    0 < P.block c k N n q := by
  let M := max (J+d) N
  have hN : J+d ≤ M := le_max_left _ _
  have hn : N ≤ M := le_max_right _ _
  let x := Tail.pad N n
  let y := Tail.pad N q
  have hxy : ∃ i < M, x i ≠ 0 ∨ y i ≠ 0 := by
    obtain ⟨i,hi,hz⟩ := hz
    exact ⟨i,hi.trans_le hn,by simpa only [x,y,Tail.pad,ite_eq_left hi] using hz⟩
  have hh := Tail.high_mass_bound P c hv k hk J M ht x y
  have hm := RationalTest.margin_positive ht
  rw [← Tail.block_pad P c k hn n q]
  by_cases low : ∃ i < J+d, x i ≠ 0 ∨ y i ≠ 0
  · exact low_indices P c k J d M x y hN hb _ hm hh (hcut x y low)
  push Not at low
  have hx : high J x = x := RationalTest.high_eq fun i hi => (low i (by omega)).1
  have hy : high J y = y := RationalTest.high_eq fun i hi => (low i (by omega)).2
  rw [hx,hy] at hh
  exact (mul_pos hm (Tail.nonzero_mass M x y hxy)).trans_le hh

lemma data (f : Fixture) (hf : f ∈ [B1,B2,B3,B4,B5,Archive.earlier])
    (c : Params) (hc : f.At c f.G) :
    (f.profile 1).Valid ∧ ∃ J d : ℕ, (f.profile 1).FiniteTests c J 64 d ∧
      ((f ∈ [B1,B2,B3,B4,Archive.earlier] ∧ J = 32 ∧ d = 8) ∨
        (f = B5 ∧ J = 64 ∧ d = 16)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(fixture_valid B1 (by simp) 1).1,_,_,finite_B1 c hc,by simp⟩
  · exact ⟨(fixture_valid B2 (by simp) 1).1,_,_,finite_B2 c hc,by simp⟩
  · exact ⟨(fixture_valid B3 (by simp) 1).1,_,_,finite_B3 c hc,by simp⟩
  · exact ⟨(fixture_valid B4 (by simp) 1).1,_,_,finite_B4 c hc,by simp⟩
  · exact ⟨(fixture_valid B5 (by simp) 1).1,_,_,finite_B5 c hc,by simp⟩
  · have h : Archive.earlier.At c 2 := by
      rwa [show (Archive.earlier.G:ℝ) = 2 by norm_num [Archive.earlier]] at hc
    exact ⟨earlier_valid.1,_,_,earlier_finite c h,by simp⟩

end FullSections
open FullSections

/-- Every nonzero finite section at each positive frequency is positive
at the drive used for the archive tests. -/
theorem archive_strict_blocks (f : Fixture) (hf : f ∈ [B1,B2,B3,B4,B5,Archive.earlier])
    (c : Params) (hc : f.At c f.G) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (n q : ℕ → ℂ)
    (hz : ∃ i < N, n i ≠ 0 ∨ q i ≠ 0) :
    0 < (f.profile 1).block c k N n q := by
  obtain ⟨hv,J,d,⟨hb,ho,hl⟩,hshape⟩ := data f hf c hc
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases hu : k ≤ 64
  · exact strict_radial _ c hv k hp J d hb (hl k hk hu).1
      (archive_strict f J d hshape c hc k hk hu) N n q hz
  have hs : 0 < spectrum 1 (↑(64+1:ℕ)) := by unfold spectrum; positivity
  have hu' : (↑(64+1:ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hu)
  have hspec (i : ℕ) (_ : 0 ≤ i) (_ : i < N) :
      spectrum 1 (↑(64+1:ℕ)) ≤ spectrum (i+1) k ∧
      (k:ℝ) / spectrum (i+1) k ≤ 1/(↑(64+1:ℕ)) := by
    constructor
    · unfold spectrum
      gcongr
      omega
    · rw [div_le_div_iff₀ (by unfold spectrum; positivity) (by positivity),one_mul]
      refine (mul_le_mul_of_nonneg_left hu' hp.le).trans ?_
      rw [← sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨hδ,hbnd⟩ := tail_coercivity _ c hv k _ _ hp hs (by positivity) ho 0 N n q hspec
  have hall (x : ℕ → ℂ) : high 0 x = x := by funext i; simp [high]
  rw [hall,hall] at hbnd
  exact (mul_pos hδ (Tail.nonzero_mass N n q hz)).trans_le hbnd

end Transport.Proofs
end
