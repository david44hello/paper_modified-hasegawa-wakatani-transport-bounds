/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewSine
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
namespace SpectralFlux
open SkewFlux
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

abbrev circleMeasure (c : Params) := volume.restrict (Ioc (0:ℝ) c.Ly)

lemma cell_measure (c : Params) : measure c = radialMeasure.prod (circleMeasure c) := by
  rw [SkewFlux.measure,Measure.volume_eq_prod,← Measure.prod_restrict]

variable {F G : ℝ × ℝ → ℂ}

lemma coefficient_congr (h : F =ᵐ[measure c] G) : coefficient c F = coefficient c G := by
  rw [cell_measure] at h
  funext z
  exact congrFun (sine_congr ((Measure.ae_ae_of_ae_prod h).mono fun x hx =>
    congrFun (fourierCoeffOn_congr_ae c.period_pos hx) z.1)) z.2

def sliceFreq (c : Params) (F : ℝ × ℝ → ℂ) (m : ℤ) (x : ℝ) :=
  fourierCoeffOn c.period_pos (fun y => F (x,y)) m

def sliceNorm (c : Params) (F : ℝ × ℝ → ℂ) (x : ℝ) :=
  c.Ly⁻¹ * ∫ y, ‖F (x,y)‖^2 ∂circleMeasure c

lemma slice_meas (hf : MemLp F 2 (radialMeasure.prod (circleMeasure c))) (m : ℤ) :
    AEStronglyMeasurable (sliceFreq c F m) radialMeasure := by
  have he : Continuous (fun z : ℝ × ℝ => fourier (-m) (z.2 : AddCircle (c.Ly - 0))) :=
    ((map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' _)).comp continuous_snd
  change AEStronglyMeasurable (fun x => sliceFreq c F m x) radialMeasure
  simp only [sliceFreq,fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le c.period_pos.le,
    sub_zero,Complex.real_smul,smul_eq_mul]
  have hi := (he.aestronglyMeasurable.mul hf.aestronglyMeasurable).integral_prod_right'
  simp only [Pi.mul_apply,circleMeasure] at hi
  apply AEStronglyMeasurable.const_mul
  exact hi

lemma slice_series (hf : MemLp F 2 (radialMeasure.prod (circleMeasure c))) :
    ∀ᵐ x ∂radialMeasure, HasSum (fun m => ‖sliceFreq c F m x‖^2) (sliceNorm c F x) := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,hf.norm.integrable_sq.prod_right_ae]
    with x hx hs
  have h := hasSum_sq_fourierCoeffOn c.period_pos ((memLp_two_iff_integrable_sq_norm hx).mpr hs)
  simpa only [sliceFreq,sliceNorm,circleMeasure,sub_zero,smul_eq_mul,
    intervalIntegral.integral_of_le c.period_pos.le] using h

lemma slice_mem (hf : MemLp F 2 (radialMeasure.prod (circleMeasure c))) (m : ℤ) :
    MemLp (sliceFreq c F m) 2 radialMeasure := by
  have hm := slice_meas hf m
  refine (memLp_two_iff_integrable_sq_norm hm).mpr (Integrable.mono'
    (hf.norm.integrable_sq.integral_prod_left.const_mul c.Ly⁻¹)
    (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_)
  filter_upwards [slice_series hf] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),← show (∑' k, ‖sliceFreq c F k x‖^2) =
    c.Ly⁻¹ * ∫ y, ‖F (x,y)‖^2 ∂circleMeasure c from hx.tsum_eq]
  exact hx.summable.le_tsum m (fun _ _ => sq_nonneg _)

lemma integral_square (v : Space c) : (∫ z, ‖v z‖^2 ∂measure c) = ‖v‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h

lemma slice_total (v : Space c) :
    HasSum (fun m => ∫ x, ‖sliceFreq c v m x‖^2 ∂radialMeasure) (‖v‖^2/c.Ly) := by
  have hv : MemLp (v : ℝ × ℝ → ℂ) 2 (radialMeasure.prod (circleMeasure c)) := by
    rw [← cell_measure]
    exact Lp.memLp v
  have hs := slice_series hv
  have hi : Integrable (sliceNorm c v) radialMeasure :=
    hv.norm.integrable_sq.integral_prod_left.const_mul _
  have htot : Integrable (fun x => ∑' m, ‖sliceFreq c v m x‖^2) radialMeasure :=
    hi.congr (hs.mono fun _ h => h.tsum_eq.symm)
  have he : (∫ x, sliceNorm c v x ∂radialMeasure) = ‖v‖^2/c.Ly := by
    rw [← integral_square v]
    unfold sliceNorm
    rw [integral_const_mul,← integral_prod _ hv.norm.integrable_sq,← cell_measure c,div_eq_inv_mul]
  rw [← he]
  exact hasSum_integral_of_dominated_convergence (μ := radialMeasure)
    (F := fun m x => ‖sliceFreq c v m x‖^2) (fun m x => ‖sliceFreq c v m x‖^2)
    (fun m => (slice_mem hv m).norm.integrable_sq.aestronglyMeasurable)
    (fun m => Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (hs.mono fun _ h => h.summable) htot hs

lemma sum_pairs {a : Index → ℝ} {b : ℤ → ℝ} {s : ℝ} (ha : ∀ z, 0 ≤ a z)
    (hr : ∀ m, HasSum (fun i => a (m,i)) (b m)) (hy : HasSum b s) :
    HasSum a s := by
  have hs : Summable a := (summable_prod_of_nonneg ha).mpr
    ⟨fun m => (hr m).summable,hy.summable.congr fun m => (hr m).tsum_eq.symm⟩
  rw [← (hs.hasSum.prod_fiberwise hr).unique hy]
  exact hs.hasSum

lemma full_parseval (v : Space c) :
    HasSum (fun z => ‖coefficient c v z‖^2) (‖v‖^2/c.Ly) := by
  have hv : MemLp (v : ℝ × ℝ → ℂ) 2 (radialMeasure.prod (circleMeasure c)) := by
    rw [← cell_measure]
    exact Lp.memLp v
  unfold coefficient
  refine sum_pairs (b := fun m => ∫ x, ‖sliceFreq c v m x‖^2 ∂radialMeasure)
    (fun _ => sq_nonneg _) (fun m => ?_) (slice_total v)
  have h := radial_parseval (slice_mem hv m)
  have he : sliceFreq c v m = fun x => fourierCoeffOn c.period_pos (fun y => v (x,y)) m :=
    funext fun _ => rfl
  rw [he] at h ⊢
  exact h

end SpectralFlux
open SpectralFlux

theorem skew_plancherel (c : Params) (v : SkewFlux.Space c) (F : ℝ × ℝ → ℂ)
    (hF : (v : ℝ × ℝ → ℂ) =ᵐ[SkewFlux.measure c] F) :
    SkewFlux.coefficient c v = SkewFlux.coefficient c F ∧
    HasSum (fun z => ‖SkewFlux.coefficient c F z‖^2) (‖v‖^2/c.Ly) := by
  have he := coefficient_congr hF
  exact ⟨he,he ▸ full_parseval v⟩

end Transport.Proofs
end
