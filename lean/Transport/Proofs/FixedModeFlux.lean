/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialDiagonal
public import Transport.Proofs.PoloidalRegularity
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
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


/-- Radial sine coefficients with arbitrary continuous complex profiles.
The two squared norms and the signed flux are preserved. -/
theorem radial_flux_coordinates (v w : ℝ → ℂ)
    (hv : ContinuousOn v (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1)) (k : ℝ) :
    let a := Onset.sineCoeff v
    let b := Onset.sineCoeff w
    HasSum (fun i => ‖a i‖^2) (∫ x in (0:ℝ)..1, ‖v x‖^2) ∧
    HasSum (fun i => ‖b i‖^2) (∫ x in (0:ℝ)..1, ‖w x‖^2) ∧
    HasSum (fun i => (star (a i)*(-Complex.I*(k:ℂ)*b i)).re)
      (∫ x in (0:ℝ)..1, star (v x)*(-Complex.I*(k:ℂ)*w x)).re := by
  intro a b
  have mv : MemLp v 2 RadialL2.measure := (memLp_two_iff_integrable_sq_norm
    hv.integrableOn_Icc.aestronglyMeasurable).mpr (hv.norm.pow 2).integrableOn_Icc
  have mw : MemLp w 2 RadialL2.measure := (memLp_two_iff_integrable_sq_norm
    hw.integrableOn_Icc.aestronglyMeasurable).mpr (hw.norm.pow 2).integrableOn_Icc
  have hnorm (g : ℝ → ℂ) (h : MemLp g 2 RadialL2.measure) :
      HasSum (fun i => ‖Onset.sineCoeff g i‖^2) (∫ x in (0:ℝ)..1, ‖g x‖^2) := by
    rw [intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc]
    exact RadialForm.parseval h
  refine ⟨hnorm _ mv,hnorm _ mw,?_⟩
  let V := mv.toLp v
  let W := mw.toLp w
  have hp := RadialForm.pairing V W
  rw [RadialForm.coeff_congr mv.coeFn_toLp,RadialForm.coeff_congr mw.coeFn_toLp] at hp
  have hint : (∫ x in (0:ℝ)..1, star (v x)*(-Complex.I*(k:ℂ)*w x)) =
      (-Complex.I*(k:ℂ))*inner ℂ V W := by
    rw [intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc,
      MeasureTheory.L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
    change star (v x) * _ = _ * inner ℂ (mv.toLp v x) (mw.toLp w x)
    rw [hx,hy,RCLike.inner_apply]
    simp only [Complex.star_def]
    ring
  rw [hint]
  refine (Complex.hasSum_re (hp.mul_left (-Complex.I*(k:ℂ)))).congr_fun fun i => ?_
  change _ = (-Complex.I*(k:ℂ) * inner ℂ (a i) (b i)).re
  rw [RCLike.inner_apply]
  simp only [Complex.star_def]
  congr 1
  ring

/-- Appendix B.1. Sine coordinates of the physical mode of frequency m+1. -/
theorem fixed_mode_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    let l := (m:ℤ)+1
    let k := SkewFlux.waveNumber c l
    let v := SkewFlux.yCoeff c u.n t l
    let w := SkewFlux.yCoeff c u.φ t l
    let a := Onset.sineCoeff v
    let b := Onset.sineCoeff w
    HasSum (fun i => ‖a i‖^2) (∫ x in (0:ℝ)..1, ‖v x‖^2) ∧
    HasSum (fun i => ‖b i‖^2) (∫ x in (0:ℝ)..1, ‖w x‖^2) ∧
    HasSum (fun i => (star (a i)*(-Complex.I*(k:ℂ)*b i)).re)
      (SkewFlux.modalFlux c u t m) := by
  intro l k v w a b
  have hn : ContinuousOn v (Icc 0 1) := Channel.y_cont hu.2.1 c ht l
  have hp : ContinuousOn w (Icc 0 1) := Channel.y_cont hu.1 c ht l
  exact radial_flux_coordinates v w hn hp k

end Transport.Proofs
end
