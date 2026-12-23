/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewSine
public import Transport.Defs.RadialL2
public import Transport.Proofs.SineProducts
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

lemma measure_eq : SpectralFlux.radialMeasure = RadialL2.measure :=
  restrict_Ioc_eq_restrict_Icc

lemma coeff_congr (h : v =ᵐ[RadialL2.measure] w) : sineCoeff v = sineCoeff w := by
  rw [← measure_eq] at h
  exact SpectralFlux.sine_congr h

lemma parseval (hv : MemLp v 2 RadialL2.measure) :
    HasSum (fun i => ‖sineCoeff v i‖^2) (∫ x, ‖v x‖^2 ∂RadialL2.measure) := by
  rw [← measure_eq] at hv ⊢
  exact SpectralFlux.radial_parseval hv

lemma integral_sq (V : Space) : (∫ x, ‖V x‖^2 ∂RadialL2.measure) = ‖V‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) V
  rw [L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h

lemma coord_sum (V : Space) : HasSum (fun i => ‖sineCoeff V i‖^2) (‖V‖^2) := by
  rw [← integral_sq]
  exact parseval (Lp.memLp V)

lemma continuous_mem (hv : Continuous v) : MemLp v 2 RadialL2.measure :=
  (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr
    (hv.norm.pow 2).integrableOn_Icc

lemma sine_mem (i : ℕ) : MemLp (sine i) 2 RadialL2.measure :=
  continuous_mem (Complex.continuous_ofReal.comp (Weighted.wavelet_cont i))

def vector (i : ℕ) : Space := (sine_mem i).toLp _

lemma vector_ae (i : ℕ) : (vector i : ℝ → ℂ) =ᵐ[RadialL2.measure] sine i :=
  (sine_mem i).coeFn_toLp

lemma vector_inner (V : Space) (i : ℕ) : inner ℂ (vector i) V = sineCoeff V i := by
  rw [L2.inner_def,sineCoeff,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [vector_ae i] with x hx
  rw [hx,RCLike.inner_apply,sine,Complex.conj_ofReal]

lemma sine_single (i j : ℕ) : sineCoeff (sine j) i = if i = j then 1 else 0 := by
  change (∫ x in (0:ℝ)..1, (Weighted.wavelet j x:ℂ)*(Weighted.wavelet i x:ℂ)) = _
  simp_rw [← Complex.ofReal_mul]
  rw [intervalIntegral.integral_ofReal,Weighted.wavelet_integral]
  by_cases h : i = j
  · simp [h]
  · simp [h,Ne.symm h]

lemma orthonormal : Orthonormal ℂ vector := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [vector_inner,coeff_congr (vector_ae j),sine_single]

lemma total : (Submodule.span ℂ (Set.range vector))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro V hV
  have hz (i : ℕ) : sineCoeff V i = 0 := by
    rw [← vector_inner]
    exact hV _ (Submodule.subset_span (Set.mem_range_self i))
  have hs := coord_sum V
  simp only [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hs.unique hasSum_zero))

def basis : HilbertBasis ℕ ℂ Space := HilbertBasis.mkOfOrthogonalEqBot orthonormal total

lemma basis_eq : ⇑basis = vector := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

lemma transform (V : Space) (i : ℕ) : basis.repr V i = sineCoeff V i := by
  rw [HilbertBasis.repr_apply_apply,basis_eq,vector_inner]

end RadialForm
open RadialForm

theorem radial_sine_basis :
    ∃ B : HilbertBasis ℕ ℂ RadialL2.Space,
      (∀ i, (B i : ℝ → ℂ) =ᵐ[RadialL2.measure] RadialL2.sine i) ∧
      ∀ (v : RadialL2.Space) (i : ℕ), B.repr v i = Onset.sineCoeff v i := by
  exact ⟨basis,by rw [basis_eq]; exact vector_ae,transform⟩

end Transport.Proofs
end
