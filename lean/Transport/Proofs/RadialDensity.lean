/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialHilbert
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

open Finset

def poly (N : ℕ) (a : ℕ → ℂ) : Space := ∑ i ∈ range N, a i • vector i

lemma poly_ae (N : ℕ) (a : ℕ → ℂ) :
    (poly N a : ℝ → ℂ) =ᵐ[RadialL2.measure] Weight.polynomial N a := by
  refine (Lp.coeFn_fun_finsetSum (range N) (fun i => a i • vector i)).trans ?_
  have he : ∀ᵐ x ∂RadialL2.measure, ∀ i : ℕ, (a i • vector i : Space) x = sine i x * a i := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (a i) (vector i),vector_ae i] with x hx h
    rw [hx,Pi.smul_apply,h,smul_eq_mul,mul_comm]
  filter_upwards [he] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)

lemma poly_coeff (N : ℕ) (a : ℕ → ℂ) (i : ℕ) :
    sineCoeff (poly N a) i = if i ∈ range N then a i else 0 := by
  rw [← vector_inner,poly,inner_sum]
  simp only [inner_smul_right,orthonormal_iff_ite.mp orthonormal,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq]

lemma finite_diag (N : ℕ) (a : ℕ → ℂ) (d : ℕ → ℝ) :
    HasSum (term d (Weight.polynomial N a)) (∑ i ∈ range N, d (i+1)*‖a i‖^2) := by
  have he : HasSum (term d (Weight.polynomial N a))
      (∑ i ∈ range N, term d (Weight.polynomial N a) i) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    simp [term,← coeff_congr (poly_ae N a),poly_coeff,hi]
  convert he using 1
  exact sum_congr rfl fun i hi => by simp [term,← coeff_congr (poly_ae N a),poly_coeff,hi]

lemma poly_norm (N : ℕ) (a : ℕ → ℂ) : ‖poly N a‖^2 = ∑ i ∈ range N, ‖a i‖^2 := by
  apply (coord_sum (poly N a)).unique
  have h := finite_diag N a (fun _ => 1)
  unfold term at h
  simpa only [one_mul,coeff_congr (poly_ae N a)] using h

lemma split_norm (V : Space) (N : ℕ) :
    ‖V - poly N (sineCoeff V)‖^2 = ‖V‖^2 - ∑ i ∈ range N, ‖sineCoeff V i‖^2 := by
  rw [← poly_norm,eq_sub_iff_add_eq]
  apply ((coord_sum (V - poly N (sineCoeff V))).add (coord_sum (poly N (sineCoeff V)))).unique
  refine (coord_sum V).congr_fun fun i => ?_
  rw [← vector_inner,inner_sub_right,vector_inner,vector_inner,poly_coeff]
  split <;> simp

lemma poly_limit (hv : MemLp v 2 RadialL2.measure) :
    Tendsto (fun N => poly N (sineCoeff v)) atTop (𝓝 (hv.toLp v)) := by
  have h := (basis.hasSum_repr (hv.toLp v)).tendsto_sum_nat
  simp only [transform,coeff_congr hv.coeFn_toLp,basis_eq] at h
  exact h

lemma error_formula (hv : MemLp v 2 RadialL2.measure) (N : ℕ) :
    (∫ x in (0:ℝ)..1, ‖v x - truncation v N x‖^2) =
      (∫ x in (0:ℝ)..1, ‖v x‖^2) - ∑ i ∈ range N, ‖sineCoeff v i‖^2 := by
  let V := hv.toLp v
  have he := split_norm V N
  rw [coeff_congr hv.coeFn_toLp,← integral_sq,← integral_sq] at he
  simp only [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub V (poly N (sineCoeff v)),hv.coeFn_toLp,poly_ae N (sineCoeff v)]
      with x h1 h2 h3
    rw [h1,Pi.sub_apply,h3]
    change ‖v x - truncation v N x‖^2 = ‖hv.toLp v x - _‖^2
    rw [h2,truncation]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x h
    rw [h]

end RadialForm
open RadialForm

theorem radial_sine_density (v : ℝ → ℂ) (hv : MemLp v 2 RadialL2.measure) :
    let error := fun N => ∫ x in (0:ℝ)..1, ‖v x - RadialL2.truncation v N x‖^2
    (∀ N, error N = (∫ x in (0:ℝ)..1, ‖v x‖^2) -
      ∑ i ∈ Finset.range N, ‖Onset.sineCoeff v i‖^2) ∧ Tendsto error atTop (𝓝 0) := by
  refine ⟨error_formula hv,?_⟩
  have h := (RadialForm.parseval hv).tendsto_sum_nat
  rw [RadialL2.measure,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one] at h
  have hh := h.const_sub (∫ x in (0:ℝ)..1, ‖v x‖^2)
  rw [sub_self] at hh
  simpa only [error_formula hv] using hh

end Transport.Proofs
end
