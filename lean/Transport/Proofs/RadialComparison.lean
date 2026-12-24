/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialMultiplier
public import Transport.Proofs.RadialDiagonal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace RadialForm
open RadialL2 Onset
open scoped ComplexConjugate

variable {v w : ℝ → ℂ} {p : ℝ → ℝ} {N : ℕ}

variable {d : ℕ → ℝ} {γ : ℝ}
open Finset

lemma term_nn (hd : ∀ j : ℕ, 1 ≤ j → 0 ≤ d j) (v : ℝ → ℂ) (i : ℕ) :
    0 ≤ term d v i := mul_nonneg (hd (i+1) (by omega)) (sq_nonneg _)

/-- For a fixed initial segment use every larger polynomial test, and
then take the limit on the weighted side. No bound on d is needed. -/
lemma segment_le (hp : Weight.Admissible p) (hd : ∀ j : ℕ, 1 ≤ j → 0 ≤ d j)
    (h : Weight.Dominates p γ d) (hv : MemLp v 2 RadialL2.measure) (N : ℕ) :
    ∑ i ∈ range N, term d v i ≤ γ * quadratic p v := by
  apply ge_of_tendsto ((form_limit (multiply_spec hp) hv).const_mul γ)
  filter_upwards [eventually_ge_atTop N] with M hM
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun i _ _ => term_nn hd v i)).trans
    (h M (sineCoeff v))

lemma comparison (hp : Weight.Admissible p) (hd : ∀ j : ℕ, 1 ≤ j → 0 ≤ d j)
    (h : Weight.Dominates p γ d) : Comparison p γ d := by
  intro v hv
  have hs := summable_of_sum_range_le (term_nn hd v) (segment_le hp hd h hv)
  exact ⟨weighted_integrable hp hv,hs,hs.tsum_le_of_sum_range_le (segment_le hp hd h hv)⟩

lemma finite_test (h : Comparison p γ d) : Weight.Dominates p γ d := by
  intro N a
  have hv := (Lp.memLp (poly N a)).ae_eq (poly_ae N a)
  exact (finite_diag N a d).tsum_eq.ge.trans (h _ hv).2.2

lemma envelope_test (hp : Weight.Admissible p) (h : Weight.Dominates p γ Weight.envelope) :
    Comparison p γ Weight.envelope :=
  comparison hp (fun j _ => envelope_nn j) h

lemma diagonal_summable (v : ℝ → ℂ) (hv : MemLp v 2 RadialL2.measure) :
    Summable (term Weight.envelope v) := by
  refine Summable.of_nonneg_of_le (term_nn (fun j _ => envelope_nn j) v)
    (fun i => ?_) (parseval hv).summable
  exact mul_le_of_le_one_left (sq_nonneg _) (envelope_bound i)

end RadialForm
open RadialForm

theorem radial_test_iff (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (γ : ℝ) (d : ℕ → ℝ) (hd : ∀ j : ℕ, 1 ≤ j → 0 ≤ d j) :
    Weight.Dominates p γ d ↔ RadialL2.Comparison p γ d := by
  exact ⟨comparison hp hd,finite_test⟩

theorem radial_operator_iff (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ)
    (P D : RadialL2.Operator) (hP : RadialL2.Multiplies p P)
    (hD : RadialL2.Diagonal Weight.envelope D) :
    Weight.Dominates p f Weight.envelope ↔
      ∀ v : RadialL2.Space, (inner ℂ v (D v)).re ≤ f*(inner ℂ v (P v)).re := by
  constructor
  · intro h v
    rw [← (diag_series hD v).tsum_eq,(product_form hP v).2]
    exact (RadialForm.envelope_test hp h v (Lp.memLp v)).2.2
  · intro h
    apply finite_test
    intro v hv
    have he := h (hv.toLp v)
    rw [← (diag_series hD _).tsum_eq,(product_form hP _).2,quad_congr p hv.coeFn_toLp] at he
    have hh : RadialL2.term Weight.envelope (hv.toLp v) = RadialL2.term Weight.envelope v := by
      funext i
      rw [RadialL2.term,RadialL2.term,coeff_congr hv.coeFn_toLp]
    rw [hh] at he
    exact ⟨weighted_integrable hp hv,diagonal_summable v hv,he⟩

theorem radial_first_test (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ)
    (hd : Weight.Dominates p f Weight.envelope)
    (v : ℝ → ℂ) (hv : MemLp v 2 RadialL2.measure) :
    ‖∫ x in (0:ℝ)..1, (↑(√2*Real.sin (π*x)):ℂ) * v x‖^2 ≤
      f * ∫ x in (0:ℝ)..1, p x * ‖v x‖^2 := by
  obtain ⟨_,hs,hb⟩ := RadialForm.envelope_test hp hd v hv
  have h := (hs.le_tsum 0 (fun i _ => mul_nonneg (envelope_nn _) (sq_nonneg _))).trans hb
  have he : Onset.sineCoeff v 0 =
      ∫ x in (0:ℝ)..1, (↑(√2*Real.sin (π*x)):ℂ) * v x := by
    simp only [Onset.sineCoeff,zero_add,Nat.cast_one,one_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x _
    exact mul_comm _ _
  simpa only [RadialL2.term,he,zero_add,Weight.envelope,↓reduceIte,one_mul,RadialL2.quadratic] using h

end Transport.Proofs
end
