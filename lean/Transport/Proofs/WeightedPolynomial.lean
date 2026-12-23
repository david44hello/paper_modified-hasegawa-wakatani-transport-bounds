/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SineProducts
public import Transport.Proofs.TailEntry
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
open Weight

namespace Weighted
open Finset MeasureTheory Master

lemma pair_sum_right (s : Finset ℕ) (x : ℂ) (u : ℕ → ℂ) :
    realPair x (∑ j ∈ s, u j) = ∑ j ∈ s, realPair x (u j) := by
  induction s using Finset.induction_on with
  | empty => simp [realPair]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Tail.pair_sum,ih]

lemma pair_sum_left (s : Finset ℕ) (x : ℂ) (u : ℕ → ℂ) :
    realPair (∑ j ∈ s, u j) x = ∑ j ∈ s, realPair (u j) x := by
  have hs (a b : ℂ) : realPair a b = realPair b a := by unfold realPair; ring
  rw [hs,pair_sum_right]
  exact sum_congr rfl (fun _ _ => hs _ _)

lemma squared_poly (N : ℕ) (v : ℕ → ℂ) (x : ℝ) :
    ‖polynomial N v x‖^2 = ∑ i ∈ range N, ∑ j ∈ range N,
      (wavelet i x * wavelet j x) * realPair (v i) (v j) := by
  rw [← Tail.pair_self,polynomial,pair_sum_left]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_sum_right]
  refine sum_congr rfl fun j _ => ?_
  simp only [realPair,wavelet,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

lemma polynomial_cont (N : ℕ) (v : ℕ → ℂ) : Continuous (polynomial N v) := by
  unfold polynomial
  fun_prop

lemma integrate_poly {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ) (v : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, f x * ‖polynomial N v x‖^2) =
    ∑ i ∈ range N, ∑ j ∈ range N,
      (∫ x in (0:ℝ)..1, f x * (wavelet i x * wavelet j x)) * realPair (v i) (v j) := by
  let W (i j : ℕ) (x : ℝ) := f x * (wavelet i x * wavelet j x) * realPair (v i) (v j)
  have hc (i j : ℕ) : Continuous (W i j) :=
    (hf.mul ((wavelet_cont i).mul (wavelet_cont j))).mul continuous_const
  have hh (i : ℕ) : Continuous (fun x => ∑ j ∈ range N, W i j x) :=
    continuous_finsetSum _ fun j _ => hc i j
  simp_rw [squared_poly,mul_sum,← mul_assoc (f _) _ (realPair _ _)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hh i).intervalIntegrable _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
  exact sum_congr rfl fun j _ => intervalIntegral.integral_mul_const (realPair (v i) (v j))
    (fun x => f x * (wavelet i x * wavelet j x))

lemma norm_poly (N : ℕ) (v : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖polynomial N v x‖^2) = ∑ i ∈ range N, ‖v i‖^2 := by
  have h := integrate_poly (f := fun _ => 1) continuous_const N v
  simp only [one_mul,wavelet_integral,ite_mul,one_mul,zero_mul,sum_ite_eq] at h
  rw [h]
  exact sum_congr rfl (fun i hi => by rw [ite_eq_left hi,Tail.pair_self])

lemma cosine_poly (a : Harmonics) (ha : ∀ e ∈ a, 0 < e.1) (N : ℕ) (v : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, (1+cosSeries a x) * ‖polynomial N v x‖^2) =
    (∑ i ∈ range N, ‖v i‖^2) +
    ∑ i ∈ range N, ∑ j ∈ range N, cosEntry a i j * realPair (v i) (v j) := by
  have hp : Continuous (fun x => ‖polynomial N v x‖^2) := (polynomial_cont N v).norm.pow _
  have hc : Continuous (fun x => cosSeries a x * ‖polynomial N v x‖^2) := (series_cont a).mul hp
  simp only [add_mul,one_mul]
  rw [intervalIntegral.integral_add (hp.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),norm_poly,integrate_poly (series_cont a)]
  simp_rw [series_wavelet _ ha]

def coefficients : ℕ → Harmonics
  | 0 => []
  | n+1 => (2*(n+1),-(2/(4*((n:ℝ)+1)^2-1))) :: coefficients n

lemma coefficients_pos (n : ℕ) : ∀ e ∈ coefficients n, 0 < e.1 := by
  induction n with
  | zero => simp [coefficients]
  | succ n ih =>
    simp only [coefficients,List.mem_cons]
    rintro e (rfl|he)
    · simp
    · exact ih _ he

lemma cosine_eq (n : ℕ) (x : ℝ) : cosine n x = 1+cosSeries (coefficients n) x := by
  induction n with
  | zero => simp [cosine,coefficients,cosSeries]
  | succ n ih =>
    rw [recurrence,coefficients,series_cons,ih]
    push_cast
    ring

end Weighted
end Transport.Proofs
end
