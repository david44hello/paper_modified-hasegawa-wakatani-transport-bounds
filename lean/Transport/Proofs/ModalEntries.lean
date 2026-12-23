/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.ModalMatrix
public import Transport.Proofs.OnsetAlgebra
public import Transport.Proofs.WeightedPolynomial
public import Transport.Proofs.Bandwidth
import Mathlib.Tactic.Abel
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


open ModalMatrix
namespace Blocks
open Finset
variable {i j : ℕ} {P : Profile} {c : Params} {k : ℝ}

lemma symmetric (b : ℝ) (a : Harmonics) (i j : ℕ) : M b a i j = M b a j i := by
  rw [M,M,entry_symm a i j,delta,delta]
  split_ifs <;> first | rfl | omega

lemma invert (k : ℝ) (n q : ℕ → ℂ) (i : ℕ) :
    n i + q i = -(S k i:ℂ)*potential k n q i := by
  have hs : 0 < S k i := by unfold S spectrum; positivity
  have he := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [potential]
  field_simp

lemma inverse_left (k : ℝ) (n φ : ℕ → ℂ) :
    potential k n (Onset.pv k n φ) = φ := by
  funext i
  have hs : 0 < S k i := by unfold S spectrum; positivity
  rw [potential,Near.pv_sum,div_eq_iff (Complex.ofReal_ne_zero.mpr hs.ne'),S]
  ring

lemma inverse_right (k : ℝ) (n q : ℕ → ℂ) :
    Onset.pv k n (potential k n q) = q := by
  funext i
  change -(S k i:ℂ)*potential k n q i - n i = q i
  rw [← invert,add_sub_cancel_left]

lemma nn_swap (P : Profile) (c : Params) (k : ℝ) (i j : ℕ) :
    NN P c k i j = star (NN P c k j i) := by
  by_cases h : i = j
  · subst j
    simp [NN]
  simp only [NN,delta,h,Ne.symm h,↓reduceIte,mul_zero,zero_add,symmetric 1 P.p j i,
    Complex.star_def,Complex.conj_ofReal]

lemma pp_swap (P : Profile) (c : Params) (k : ℝ) (i j : ℕ) :
    PP P c k i j = star (PP P c k j i) := by
  by_cases h : i = j
  · subst j
    simp [PP,ModalMatrix.comm]
  simp only [PP,ModalMatrix.comm,delta,h,Ne.symm h,↓reduceIte,mul_zero,zero_add,
    symmetric 1 P.p j i,symmetric c.G P.b j i,Complex.star_def,map_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

end Blocks
open Blocks

theorem modal_multiplication (b : ℝ) (a : Harmonics) (d : ℕ)
    (ha : ∀ e ∈ a, 0 < e.1 ∧ e.1 ≤ d) (i j : ℕ) :
    let M := ModalMatrix.M b a
    M i j = (∫ x in (0:ℝ)..1, (b+cosSeries a x) *
      (2*Real.sin (↑(i+1:ℕ)*π*x)*Real.sin (↑(j+1:ℕ)*π*x))) ∧
    M i j = M j i ∧ (i+d < j ∨ j+d < i → M i j = 0) := by
  intro A
  refine ⟨?_,symmetric b a i j,?_⟩
  · have hw : Continuous (fun x => Weighted.wavelet i x * Weighted.wavelet j x) :=
      (Weighted.wavelet_cont _).mul (Weighted.wavelet_cont _)
    have he (x : ℝ) : 2*Real.sin (↑(i+1:ℕ)*π*x)*Real.sin (↑(j+1:ℕ)*π*x) =
        Weighted.wavelet i x * Weighted.wavelet j x := by
      rw [Weighted.wavelet,Weighted.wavelet,mul_mul_mul_comm (√2),Real.mul_self_sqrt (by norm_num)]
      ring
    simp_rw [he,add_mul]
    rw [intervalIntegral.integral_add (g := fun x => cosSeries a x * (Weighted.wavelet i x * Weighted.wavelet j x))
      ((hw.const_mul b).intervalIntegrable _ _)
      (((Master.series_cont a).mul hw).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      Weighted.wavelet_integral,Weighted.series_wavelet a (fun e h => (ha e h).1)]
    rfl
  · intro h
    have hn : i ≠ j := by omega
    unfold A
    rw [ModalMatrix.M,ModalMatrix.delta,ite_eq_right hn,cosine_band a d i j (fun e he => (ha e he).2) h,
      mul_zero,zero_add]

theorem modal_coordinates (c : Params) (P : Profile) (h : P.Valid)
    (k : ℝ) (n φ q : ℕ → ℂ) :
    ModalMatrix.potential k n (Onset.pv k n φ) = φ ∧
    Onset.pv k n (ModalMatrix.potential k n q) = q ∧
    (∀ i, n i + q i = -(ModalMatrix.S k i:ℂ)*ModalMatrix.potential k n q i) ∧
    (∫ x in (0:ℝ)..1, P.aE*P.densitySlope c x + P.lam/2) = -P.aE*c.G+P.lam/2 ∧
    (∫ x in (0:ℝ)..1, P.aQ*P.pvSlope c x) = P.aQ*c.G := by
  obtain ⟨hx,hy,_⟩ := profile_integrals c P h
  refine ⟨inverse_left k n φ,inverse_right k n q,invert k n q,?_,?_⟩
  · have hc : Continuous (P.densitySlope c) := continuous_const.add (Master.series_cont _)
    rw [intervalIntegral.integral_add ((hc.const_mul _).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,hx,intervalIntegral.integral_const]
    simp
  · rw [intervalIntegral.integral_const_mul,hy]

theorem modal_hermitian (c : Params) (P : Profile) (k : ℝ)
    (n φ : ℕ → ℂ) (i j : ℕ) :
    ModalMatrix.NN P c k i j = star (ModalMatrix.NN P c k j i) ∧
    ModalMatrix.PP P c k i j = star (ModalMatrix.PP P c k j i) ∧
    ModalMatrix.term P c k n φ i j = star (ModalMatrix.term P c k n φ j i) := by
  refine ⟨nn_swap P c k i j,pp_swap P c k i j,?_⟩
  rw [term,term,nn_swap P c k i j,pp_swap P c k i j]
  simp only [star_add,star_mul,star_star]
  ring

theorem modal_indefinite (a : ℝ) (ha : 0 < a) :
    (∃ n q : ℂ, 0 < a*realPair n (n+q)) ∧
    (∃ n q : ℂ, a*realPair n (n+q) < 0) := by
  exact ⟨⟨1,0,by simpa [realPair]⟩,⟨1,-2,by norm_num [realPair]; linarith⟩⟩

end Transport.Proofs
end
