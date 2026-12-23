/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.CosineWeights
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

def wavelet (i : ℕ) (x : ℝ) := √2*Real.sin ((↑(i+1):ℝ)*π*x)

lemma wavelet_cont (i : ℕ) : Continuous (wavelet i) := by unfold wavelet; fun_prop

lemma wavelet_pair (i j : ℕ) (x : ℝ) :
    wavelet i x * wavelet j x =
      tone (↑(i-j+(j-i)):ℤ) x - tone (↑(i+j+2):ℤ) x := by
  let A := (↑(i+1):ℝ)*π*x
  let B := (↑(j+1):ℝ)*π*x
  have h₁ : tone (↑(i-j+(j-i)):ℤ) x = Real.cos (A-B) := by
    unfold tone A B
    rcases le_total j i with h|h
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero,Int.cast_natCast,Nat.cast_sub h]
      push_cast
      congr 1
      ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add,Int.cast_natCast,Nat.cast_sub h,← Real.cos_neg (_ - _)]
      push_cast
      congr 1
      ring
  have h₂ : tone (↑(i+j+2):ℤ) x = Real.cos (A+B) := by
    unfold tone A B
    push_cast
    congr 1
    ring
  rw [h₁,h₂,Real.cos_sub,Real.cos_add]
  change √2*Real.sin A * (√2*Real.sin B) = _
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num)]
  ring

lemma wavelet_integral (i j : ℕ) :
    (∫ x in (0:ℝ)..1, wavelet i x * wavelet j x) = if i = j then 1 else 0 := by
  simp_rw [wavelet_pair]
  rw [intervalIntegral.integral_sub ((tone_cont _).intervalIntegrable _ _)
    ((tone_cont _).intervalIntegrable _ _),tone_integral,tone_integral]
  split_ifs <;> first | omega | norm_num

lemma tone_pair (r j : ℕ) (hr : 0 < r) :
    (∫ x in (0:ℝ)..1, tone r x * tone j x) = if j = r then 1/2 else 0 := by
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero,show tone 0 = fun _ => 1 by funext x; simp [tone],mul_one]
    rw [tone_integral,ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [orthogonal_tones _ _ hr (by omega)]
    simp only [eq_comm (a := r)]

lemma tone_wavelet (r i j : ℕ) (hr : 0 < r) :
    (∫ x in (0:ℝ)..1, tone r x * (wavelet i x * wavelet j x)) =
      ((if i-j+(j-i) = r then 1 else 0) - (if i+j+2 = r then 1 else 0))/2 := by
  simp_rw [wavelet_pair,mul_sub]
  have hc (k : ℕ) : Continuous (fun x => tone r x * tone k x) := (tone_cont _).mul (tone_cont _)
  rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _),
    tone_pair _ _ hr,tone_pair _ _ hr]
  split_ifs <;> ring

lemma series_wavelet (a : Harmonics) (ha : ∀ e ∈ a, 0 < e.1) (i j : ℕ) :
    (∫ x in (0:ℝ)..1, cosSeries a x * (wavelet i x * wavelet j x)) = cosEntry a i j := by
  induction a with
  | nil => simp [cosSeries,cosEntry]
  | cons e a ih =>
    specialize ih fun u hu => ha u (List.mem_cons_of_mem _ hu)
    have he := ha e List.mem_cons_self
    have hw : Continuous (fun x => wavelet i x * wavelet j x) :=
      (wavelet_cont _).mul (wavelet_cont _)
    have hl : Continuous (fun x => e.2 * tone e.1 x * (wavelet i x * wavelet j x)) :=
      (continuous_const.mul (tone_cont _)).mul hw
    have ht : Continuous (fun x => cosSeries a x * (wavelet i x * wavelet j x)) :=
      (series_cont a).mul hw
    simp_rw [series_cons,add_mul]
    rw [intervalIntegral.integral_add (hl.intervalIntegrable _ _) (ht.intervalIntegrable _ _),ih]
    simp_rw [mul_assoc e.2 (tone _ _) _]
    rw [intervalIntegral.integral_const_mul,tone_wavelet _ _ _ he]
    simp only [cosEntry,List.map_cons,List.sum_cons]
    ring

end Weighted
end Transport.Proofs
end
