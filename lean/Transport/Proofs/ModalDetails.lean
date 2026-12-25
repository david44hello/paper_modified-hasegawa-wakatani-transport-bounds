/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallModeBound
public import Transport.Proofs.TailSchur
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


/-- Radial velocity in the signed Fourier convention, including the zonal coefficient. -/
theorem velocity_coefficient (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    zonal c (-dy u.φ) t x = 0 ∧
    ∀ m : ℤ, SkewFlux.yCoeff c (-dy u.φ) t m x =
      -Complex.I * ↑(SkewFlux.waveNumber c m) * SkewFlux.yCoeff c u.φ t m x := by
  have hp : PeriodicY c u.φ := fun τ hτ r hr => (hu.2.2.1 τ hτ r hr).1
  have hz : Channel.yCoef c (-dy u.φ) t 0 x = 0 := by
    rw [show Channel.yCoef c (-dy u.φ) t 0 x = _ from WallEstimate.y_neg c _ t 0 x,
      Channel.y_dy_zero hu.1 hp ht hx,neg_zero]
  constructor
  · rw [Channel.y_zero] at hz
    exact Complex.ofReal_eq_zero.mp hz
  · intro m
    by_cases hm : m = 0
    · subst m
      simpa [SkewFlux.waveNumber,Channel.yCoef,SkewFlux.yCoeff] using hz
    rw [WallEstimate.y_neg,Channel.y_dy hu.1 hp ht hx hm]
    change -(((SkewFlux.waveNumber c m:ℂ)*Complex.I)*SkewFlux.yCoeff c u.φ t m x) = _
    ring

/-- At each nonzero low vector, strict positivity of the augmented
form is equivalent to the strict Schur inequality. The minimizing
tail vector is explicit. -/
theorem strict_schur_minimum {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L δ : ℝ) (hδ : 0 < δ) (w : Y) :
    let F := fun y : Y => L + 2*inner ℝ w y + δ*‖y‖^2
    F (-(δ⁻¹ • w)) = L - δ⁻¹*‖w‖^2 ∧
    ((∀ y, 0 < F y) ↔ 0 < L - δ⁻¹*‖w‖^2) := by
  intro F
  have h (y : Y) : F y = L - δ⁻¹*‖w‖^2 + δ*‖δ⁻¹ • w+y‖^2 := by
    unfold F
    rw [norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hδ)]
    field_simp
    ring
  have he : F (-(δ⁻¹ • w)) = L - δ⁻¹*‖w‖^2 := by rw [h]; simp
  refine ⟨he,fun hpos => (hpos _).trans_eq he,fun hp y => ?_⟩
  rw [h]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg hδ.le (sq_nonneg _))

end Transport.Proofs
end
