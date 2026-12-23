/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ParitySums
public import Transport.Proofs.BlockCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Transport.Proofs.Parity

variable {P : Profile} {i j : ℕ}

lemma pair_swap (x y : ℂ) : realPair x y = realPair y x := by
  unfold realPair
  ring

lemma action_sum (a : Harmonics) (N : ℕ) (v : ℕ → ℂ) (i : ℕ) (z : ℂ) :
    realPair (cosAction a N v i) z =
      ∑ j ∈ range N, cosEntry a i j * realPair (v j) z := by
  induction N with
  | zero => simp [cosAction,realPair]
  | succ N ih =>
    rw [cosAction,sum_range_succ,pair_swap,Tail.pair_sum,pair_swap z,sum_range_succ]
    rw [cosAction] at ih
    rw [ih]
    congr 1
    simp [realPair]
    ring

/-- The contribution from the j-th inputs to the i-th weight and drift terms. -/
def interaction (P : Profile) (k : ℝ) (n q : ℕ → ℂ) (i j : ℕ) :=
  P.γ*(cosEntry P.p i j*realPair (q j) (q i)) +
  2*(k/spectrum (i+1) k) *
    (P.aE*(cosEntry P.a i j*realPair (n j) (Complex.I*(n i+q i))) +
     P.aQ*(cosEntry P.b i j*realPair (q j) (Complex.I*(n i+q i))))

def bare (P : Profile) (c : Params) (k : ℝ) (n q : ℕ → ℂ) (i : ℕ) :=
  Tail.entry P c k (spectrum (i+1) k) (n i) (q i) 0 0 0

def self (P : Profile) (c : Params) (k : ℝ) (n q : ℕ → ℂ) (i : ℕ) :=
  bare P c k n q i + interaction P k n q i i

def cross (P : Profile) (k : ℝ) (n q : ℕ → ℂ) (i j : ℕ) :=
  interaction P k n q i j + interaction P k n q j i

def row (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) (i : ℕ) :=
  self P c k n q i + ∑ j ∈ range N, if i < j then cross P k n q i j else 0

lemma split_entry (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) (i : ℕ) :
    Tail.atIndex P c k N n q i = bare P c k n q i +
      ∑ j ∈ range N, interaction P k n q i j := by
  have hz (v : ℂ) : realPair 0 v = 0 := by simp [realPair]
  have hz' (v : ℂ) : realPair v 0 = 0 := by simp [realPair]
  rw [Tail.atIndex,bare,Tail.entry_exact,Tail.entry_exact,pair_swap (q i) (cosAction _ _ _ _)]
  simp only [interaction,sum_add_distrib,← mul_sum,hz,hz',action_sum]
  ring

theorem block_ordered (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    P.block c k N n q = ∑ i ∈ range N, row P c k N n q i := by
  simp only [Tail.block_sum,split_entry,sum_add_distrib]
  rw [ordered_sum N (interaction P k n q)]
  simp only [row,self,cross,sum_add_distrib,add_assoc]

lemma cross_zero (hP : evenHarmonics P) (h : i%2 ≠ j%2) (k : ℝ) (n q : ℕ → ℂ) :
    cross P k n q i j = 0 := by
  obtain ⟨ha,hb,hp⟩ := hP
  simp [cross,interaction,opposite _ ha h,opposite _ hb h,opposite _ hp h,
    opposite _ ha (Ne.symm h),opposite _ hb (Ne.symm h),opposite _ hp (Ne.symm h)]

def cutRow (P : Profile) (c : Params) (k : ℝ) (N L : ℕ) (m : ℝ) (n q : ℕ → ℂ) (i : ℕ) :=
  if i < L then row P c k N n q i else m*(‖n i‖^2+‖q i‖^2)

theorem augmented_rows (P : Profile) (c : Params) (k : ℝ) (L d : ℕ) (m : ℝ) (n q : ℕ → ℂ) :
    P.augmented c k L d m n q =
      ∑ i ∈ range (L+d), cutRow P c k (L+d) L m n q i := by
  rw [Profile.augmented,block_ordered,block_ordered,modeMass,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < L
  · have hz (j : ℕ) : cross P k (high L n) (high L q) i j = 0 := by
      simp [cross,interaction,high,hi,realPair]
    have he : self P c k (high L n) (high L q) i = 0 := by
      simp [self,bare,interaction,high,hi,Tail.zero_entry,realPair]
    simp only [cutRow,hi,↓reduceIte,row,hz,he,ite_self,sum_const_zero,add_zero,sub_zero]
    simp [high,hi]
  · have he : row P c k (L+d) (high L n) (high L q) i = row P c k (L+d) n q i := by
      unfold row
      congr 1
      · simp [self,bare,interaction,high,hi]
      · refine sum_congr rfl fun j _ => ?_
        split
        · next h => simp [cross,interaction,high,hi,show ¬ j < L by omega]
        · rfl
    rw [he,sub_self,zero_add,cutRow,ite_eq_right hi]
    simp [high,hi]

end Transport.Proofs.Parity
