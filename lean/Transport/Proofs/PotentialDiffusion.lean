/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.PotentialSplit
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
namespace Shared
open SkewFlux SharedSpectrum Master
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma scaled_sq {a q : ℂ} {s : ℝ} (hs : 0 < s) (ha : ↑(1+s)*a = -q) :
    ‖q‖^2 = (1+s)^2*‖a‖^2 := by
  rw [← norm_neg q,← ha,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

end Shared
open Shared

theorem potential_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) :
    HasSum (SharedSpectrum.splitFlux c u t) (flux c u t) := by
  have h := (projected_pair (Master.test_of_spatial hu) ht).neg
  rw [neg_neg] at h
  exact h.congr_fun fun z => (potential_coordinates c u hu t ht z).2.2.2.2.2

theorem potential_diffusion (c : Params) (u : Fields) (hu : SpatialTest c u)
    (he : c.μ = c.D) (t : ℝ) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    let s := SkewFlux.eigenvalue c z
    let a := SharedSpectrum.adiabatic c u t z
    let b := SharedSpectrum.nonadiabatic c u t z
    let d := c.D*s*‖SharedSpectrum.density c u t z‖^2 +
      c.μ*s^2*‖SharedSpectrum.potential c u t z‖^2
    d = c.D*s*(1+s)*(‖a‖^2+s*‖b‖^2) ∧
    d = c.D*s/(1+s)*‖SharedSpectrum.pv c u t z‖^2 +
      c.D*s^2/(1+s)*‖SharedSpectrum.mismatch c u t z‖^2 := by
  obtain ⟨ha,hb,_,_,hs,_⟩ := potential_coordinates c u hu t ht z
  have hz := SpectralFlux.eigen_pos c z
  dsimp only
  rw [he]
  have h := congrArg (fun r => c.D * SkewFlux.eigenvalue c z * r) hs
  have hd : c.D*SkewFlux.eigenvalue c z*‖SharedSpectrum.density c u t z‖^2 +
      c.D*SkewFlux.eigenvalue c z^2*‖SharedSpectrum.potential c u t z‖^2 =
      c.D*SkewFlux.eigenvalue c z*(1+SkewFlux.eigenvalue c z)*
        (‖SharedSpectrum.adiabatic c u t z‖^2 +
          SkewFlux.eigenvalue c z*‖SharedSpectrum.nonadiabatic c u t z‖^2) := by linarith only [h]
  refine ⟨hd,hd.trans ?_⟩
  rw [scaled_sq hz ha,scaled_sq hz hb]
  field_simp

end Transport.Proofs
end
