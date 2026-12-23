/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewCoordinates
public import Transport.Defs.WallStrain
public import Transport.Proofs.StrainWork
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
namespace WallEstimate
open WallStrain Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {δ t x T : ℝ} {f g : Field} {m : ℤ}

open Master FourierForm

lemma projected_eq (hf : smooth f) (hp : PeriodicY c f) (ht : 0 ≤ t) :
    gradSq c (fluct c f) t = projectedGrad c f t := by
  rw [gradSq,Pi.add_apply,projectedGrad]
  congr 1
  · apply mean_congr
    intro x hx y
    have hx' := Ioo_subset_Icc_self hx
    have he : dx (fluct c f) t x y = fluct c (dx f) t x y :=
      (fluct_dx hf c ht hx' y).derivWithin (uniqueDiffOn_Icc_zero_one x hx')
    simp only [Pi.mul_apply,he]
  · rw [SpectralFlux.derivative_project]
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,proj_dy hf hp ht (Ioo_subset_Icc_self hx)]

lemma power_eq (hu : Solution c u .stressFree) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    modePower c u t z = if z.1 = 0 then 0 else ‖mode c u.φ t z‖^2 := by
  rw [modePower,SpectralFlux.coeff_mode (fluct_regular hu.potential_smooth.cont c)
    (fluct_base c hu.zeroφ ht) c ht,fluct_mode hu.potential_smooth hu.periodicφ ht]
  split <;> simp

lemma zeta_power (hu : Solution c u .stressFree) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    SkewFlux.eigenvalue c z ^ 2 * modePower c u t z = ‖mode c (fluct c u.ζ) t z‖^2 := by
  obtain ⟨m,i⟩ := z
  have hz : smooth u.ζ := hu.potential_smooth.lap
  rw [power_eq hu ht,fluct_mode hz hu.periodicφ.lap ht]
  by_cases hm : m = 0
  · simp [hm]
  simp only [hm,↓reduceIte,mode,SkewFlux.eigenvalue,SkewFlux.waveNumber,
    sine_lap_sq hu ht hm,spectrum,sq_abs,signedWave]

lemma loss_power (hu : Solution c u .stressFree) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    SkewFlux.eigenvalue c z ^ 3 * modePower c u t z = loss c u.ζ t z := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  rw [pow_succ',mul_assoc,zeta_power hu ht,fluct_mode hz hu.periodicφ.lap ht,loss]
  split <;> simp [SkewFlux.eigenvalue,SkewFlux.waveNumber,eigen,spectrum,signedWave]

lemma grad_nonneg (c : Params) (f : Field) (t : ℝ) : 0 ≤ projectedGrad c f t :=
  add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)

lemma X_sq (c : Params) (u : Fields) (t : ℝ) :
    X c u t ^ 2 = 2/(3*π) * √(normSq c (fluct c u.ζ) t) * √(projectedGrad c u.ζ t) :=
  Real.sq_sqrt (by positivity)

end WallEstimate
open WallEstimate

theorem wall_projected_gradient (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    gradSq c (fluct c u.ζ) t = projectedGrad c u.ζ t ∧
    projectedGrad c u.ζ t ≤ gradSq c u.ζ t := by
  exact ⟨projected_eq hu.potential_smooth.lap hu.periodicφ.lap ht,
    Master.grad_project hu.potential_smooth.lap c ht⟩

theorem wall_projected_moments (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    let a := WallStrain.modePower c u t
    (∀ i, a (0,i) = 0) ∧
    HasSum (fun z => SkewFlux.eigenvalue c z ^ 2 * a z) (normSq c (fluct c u.ζ) t) ∧
    HasSum (fun z => SkewFlux.eigenvalue c z ^ 3 * a z) (projectedGrad c u.ζ t) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have h0 := Channel.zeta_wall hu
  refine ⟨fun i => by simp [power_eq hu ht],?_,?_⟩
  · exact (Master.regular_norm_sum (fluct_regular hz.cont c)
      (Master.fluct_base c h0 ht) c ht).congr_fun (zeta_power hu ht)
  · exact (FourierForm.gradient_exact hz h0 hu.periodicφ.lap ht).congr_fun (loss_power hu ht)

end Transport.Proofs
end
