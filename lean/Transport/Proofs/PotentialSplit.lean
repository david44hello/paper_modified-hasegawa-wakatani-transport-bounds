/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewFlux
public import Transport.Defs.SharedSpectrum
import Mathlib.Tactic.LinearCombination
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

open SpectralFlux

lemma mismatch_eq (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    mismatch c u t z = density c u t z - potential c u t z := by
  rw [mismatch,w_mode hu ht,density,potential,
    coeff_mode (fluct_regular hu.n.cont c) (fluct_base c hu.wn ht) c ht,
    coeff_mode (fluct_regular hu.p.cont c) (fluct_base c hu.wp ht) c ht,
    fluct_mode hu.n hu.pn ht,fluct_mode hu.p hu.pp ht]
  split <;> simp

lemma pv_eq (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    pv c u t z = -(eigenvalue c z:ℂ)*potential c u t z - density c u t z := by
  have h : pv c u t z =
      -↑(1+eigenvalue c z)*potential c u t z - mismatch c u t z := coordinate_rel hu ht z
  rw [h,mismatch_eq hu ht]
  push_cast
  ring

lemma projected_pair (hu : Test c u) (ht : 0 ≤ t) :
    HasSum (fun z : Index => realPair (density c u t z)
      (Complex.I*↑(waveNumber c z.1)*potential c u t z)) (-flux c u t) := by
  rw [flux,mean_neg,neg_neg,← projected_velocity hu hu.n.cont ht]
  refine (regular_pair (fluct_regular hu.n.cont c) hu.p.dy.cont (fluct_base c hu.wn ht)
    (Channel.wall_base hu.wp.dy ht) c ht).congr_fun fun z => ?_
  rw [density,potential,← derivative_mode hu ht,derivative_project,
    coeff_mode (fluct_regular hu.n.cont c) (fluct_base c hu.wn ht) c ht,
    coeff_mode hu.p.dy.cont (Channel.wall_base hu.wp.dy ht) c ht]

lemma potential_sum (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    potential c u t z = adiabatic c u t z + nonadiabatic c u t z ∧
    density c u t z = adiabatic c u t z - ↑(eigenvalue c z)*nonadiabatic c u t z := by
  have hn : (↑(1+eigenvalue c z):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by have := eigen_pos c z; positivity)
  rw [adiabatic,nonadiabatic,pv_eq hu ht,mismatch_eq hu ht]
  constructor <;> field_simp <;> push_cast <;> ring

lemma energy_split (a b : ℂ) (s : ℝ) :
    ‖a-s*b‖^2+s*‖a+b‖^2 = (1+s)*(‖a‖^2+s*‖b‖^2) := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

lemma flux_split (a b : ℂ) (s k : ℝ) :
    (1+s)*realPair b (Complex.I*k*a) =
      -realPair (a-s*b) (Complex.I*k*(a+b)) := by
  simp [realPair]
  ring

end Shared
open Shared

theorem potential_coordinates (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    let s := SkewFlux.eigenvalue c z
    let a := SharedSpectrum.adiabatic c u t z
    let b := SharedSpectrum.nonadiabatic c u t z
    let n := SharedSpectrum.density c u t z
    let φ := SharedSpectrum.potential c u t z
    ↑(1+s)*a = -SharedSpectrum.pv c u t z ∧
    ↑(1+s)*b = -SharedSpectrum.mismatch c u t z ∧
    φ = a+b ∧ n = a-↑s*b ∧
    ‖n‖^2+s*‖φ‖^2 = (1+s)*(‖a‖^2+s*‖b‖^2) ∧
    SharedSpectrum.splitFlux c u t z =
      -realPair n (Complex.I * ↑(SkewFlux.waveNumber c z.1) * φ) := by
  have hs := Master.test_of_spatial hu
  have hn : (↑(1+SkewFlux.eigenvalue c z):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by have := SpectralFlux.eigen_pos c z; positivity)
  obtain ⟨hp,hd⟩ := potential_sum hs ht z
  dsimp only
  refine ⟨mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn,hp,hd,?_,?_⟩
  · rw [hp,hd]
    exact energy_split _ _ _
  · rw [hp,hd]
    exact flux_split _ _ _ _

end Transport.Proofs
end
