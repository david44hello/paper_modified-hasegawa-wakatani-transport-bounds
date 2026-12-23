/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialSquares
public import Transport.Proofs.WeightEnvelope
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
namespace Radial
open Master Clip Channel

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma high_modes (hu : Solution c u .stressFree) (ht : 0 < t) (hm : m ≠ 0) (i : ℕ) :
    let z := (m,i)
    let s := eigen c z
    let n := mode c u.n t z
    let φ := mode c u.φ t z
    mode c u.ζ t z = -(s:ℂ)*φ ∧ mode c (u.ζ-u.n) t z = -(s:ℂ)*φ-n ∧
      mode c (force c u) t z = (c.α:ℂ)*(φ-n) := by
  have hz : mode c u.ζ t (m,i) = -(eigen c (m,i):ℂ)*mode c u.φ t (m,i) :=
    sine_lap hu ht.le hm i
  dsimp only
  rw [mode_sub (f := u.ζ) hu.potential_smooth.lap hu.density_smooth (zeta_wall hu) hu.zeroN c ht.le,
    mode_force hu ht,hz]
  simp [hm]

lemma kinetic_modes (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (ha : 0 < c.α) (hb : 0 < β) :
    ModalBound c u 1 β 0 (fun l => Weight.price c β (wave c l)) := by
  intro t ht m hm i
  obtain ⟨hz,hq,hf⟩ := high_modes hu ht hm i
  dsimp only [Weight.price]
  rw [bill,injection,transfer,mode_dy hu.potential_smooth hu.periodicφ ht.le,
    hz,hq,hf,he,← Channel.lattice]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add,add_zero,zero_sub,
    one_mul,sq_abs]
  exact kinetic_square c ha hb (eigen_pos c (m,i)) (signedWave c m) _ _

lemma pv_modes (hu : Solution c u .stressFree) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 2*π) :
    ModalBound c u c.G 1 1 (fun _ j => (c.G^2*Weight.B c)*Weight.envelope j) := by
  intro t ht m hm i
  obtain ⟨hz,hq,hf⟩ := high_modes hu ht hm i
  have hB := (weight_maximum c ha).1
  have hD := (div_le_iff₀' hB).mp
    (weight_envelope c ha (i+1) m.natAbs (by omega) (Int.natAbs_pos.mpr hm))
  have hsign : |signedWave c m| = m.natAbs := by
    rw [Channel.lattice,wave,hL]
    field_simp
  rw [Weight.d,← hsign,sq_abs] at hD
  have hs : 0 < eigen c (m,i) := eigen_pos _ _
  rw [bill,injection,transfer,mode_dy hu.potential_smooth hu.periodicφ ht.le,hz,hq,hf,he]
  simp only [loss,hm,↓reduceIte,one_pow,one_mul,mul_one,← two_mul]
  refine (pv_square c ha hs (signedWave c m) (mode c u.n t (m,i)) (mode c u.φ t (m,i))).trans ?_
  rw [mul_assoc (c.G^2) (Weight.B c)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) (sq_nonneg _)

end Radial
end Transport.Proofs
