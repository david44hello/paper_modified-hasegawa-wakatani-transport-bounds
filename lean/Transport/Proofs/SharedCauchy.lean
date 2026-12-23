/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharedBalance
import Mathlib.Algebra.QuadraticDiscriminant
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

lemma square_pair_nonneg (d : ℝ) (hd : 0 < d) (v w : ℂ) (a : ℝ) :
    0 ≤ (a*a)*(‖v‖^2/d) + (2*a)*realPair v w + d*‖w‖^2 := by
  have he := complete_scalar d (2*a) hd w v
  rw [pair_symm w v] at he
  linarith only [he,mul_nonneg hd.le (sq_nonneg ‖w + ↑(2*a/2)*(v/↑d)‖)]

lemma second_time (hu : Test c u) (z : Index) :
    ContinuousOn (fun t => second c u t z) (Ici 0) := by
  have h := ((pv_time hu z).norm.pow 2).const_mul (kSq c z/M c z)
  exact h.congr fun _ ht => second_eq hu ht z

lemma avg_Y (hu : Test c u) (hT : 0 < T) :
    HasSum (fun z => avg (fun t => second c u t z) T) (Y c u T) := by
  obtain ⟨hs,hi,he⟩ := second_sum hu hT
  have hn (t) (_ : 0 ≤ t) (z) : 0 ≤ second c u t z :=
    div_nonneg (sq_nonneg _) (M_pos c z).le
  have h := positive_average (A := second c u) hT (second_time hu) hn hs hi
  rw [← he.tsum_eq] at h
  exact h

lemma each_quadratic (hu : Test c u) (hT : 0 < T) (a : ℝ) (z : Index) :
    0 ≤ (a*a)*avg (fun t => second c u t z) T +
      (2*a)*avg (fun t => pairingTerm c u t z) T + avg (fun t => square c u t z) T := by
  have h1 := (second_time hu z).const_mul (a*a)
  have h2 := (pairing_time hu z).const_mul (2*a)
  have h3 := square_time hu z
  rw [← avg_mul,← avg_mul,← avg_add h1 h2 hT,
    ← avg_add (F := fun t => (a*a)*second c u t z + (2*a)*pairingTerm c u t z) (h1.add h2) h3 hT]
  exact avg_nonneg (fun _ => square_pair_nonneg _ (M_pos c z) _ _ a) hT

lemma shared_discriminant (hu : Solution c u .stressFree) (hT : 0 < T) :
    let S := fun t => ∑' z, square c u t z
    (avg (flux c u) T)^2 ≤ Y c u T * avg S T := by
  intro S
  have hs := test_of_spatial (spatial hu)
  have he := (shared_square c u hu T hT).2.2.1
  have h (a : ℝ) : 0 ≤ Y c u T*(a*a)+(-2*avg (flux c u) T)*a+avg S T := by
    have hsum := (((avg_Y hs hT).mul_left (a*a)).add
      ((signed_average hs hT).mul_left (2*a))).add he
    have hn := hasSum_le (each_quadratic hs hT a) hasSum_zero hsum
    dsimp only [S]
    linarith only [hn]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

end Shared
open Shared

theorem shared_cauchy (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let X := SharedSpectrum.X c u T
    let Y := SharedSpectrum.Y c u T
    let S := fun t => ∑' z, SharedSpectrum.square c u t z
    |avg (flux c u) T| ≤ √Y * √(avg S T) ∧
    |avg (flux c u) T| ≤ √Y * √(c.α^2/4*X + Variant.K c u 0/T) := by
  have h := (shared_moments c u hu T hT).2.2.2.2.2.1
  intro X Y S
  have he : |avg (flux c u) T| ≤ √Y*√(avg S T) := by
    rw [← Real.sqrt_mul h]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact shared_discriminant hu hT
  exact ⟨he,he.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (shared_square c u hu T hT).2.2.2) (sqrt_nonneg _))⟩

end Transport.Proofs
end
