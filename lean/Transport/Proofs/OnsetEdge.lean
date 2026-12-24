/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetDiagonal
public import Transport.Proofs.TailEntry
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
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

lemma young {A B X x y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (h : X^2 ≤ 4*A*B) :
    X*x*y ≤ A*x^2 + B*y^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg x) (sq_nonneg y)),
    sq_nonneg (A*x^2-B*y^2)]

lemma spectrum_mono (k : ℝ) (h : j ≤ m) : spectrum j k ≤ spectrum m k := by
  unfold spectrum
  gcongr

lemma spectrum_step (i : ℕ) (k : ℝ) :
    spectrum (i+1) k-spectrum (i+3) k = -4*π^2*((i:ℝ)+2) := by
  unfold spectrum
  push_cast
  ring

lemma radius_square (i : ℕ) {k : ℝ} (hk : 0 < k) :
    2*π^3*k ≤ spectrum (i+1) k^2 ∧ ((i:ℝ)+2)*π^5*k ≤ spectrum (i+1) k^3 := by
  have h := spectral_pi (by omega : 1 ≤ i+1) k
  have h1 : ((i:ℝ)+2)*π*k ≤ spectrum (i+1) k := by
    unfold spectrum
    push_cast
    linarith only [sq_nonneg (((i:ℝ)+1)*π-k),show 0 ≤ (i:ℝ)*π*k by positivity]
  have h2 : 2*π*k ≤ spectrum (i+1) k :=
    (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) i] : 2*π*k ≤ ((i:ℝ)+2)*π*k).trans h1
  constructor
  · linarith only [mul_le_mul h2 h (sq_nonneg _) (spectral_pos (by omega : 1 ≤ i+1) k).le]
  · linarith only [mul_le_mul h1 (pow_le_pow_left₀ (sq_nonneg _) h 2) (sq_nonneg _)
      (spectral_pos (by omega : 1 ≤ i+1) k).le]

lemma edge_lower (hr : r ∈ Ioo (0:ℝ) 1) (he : 0 < η) (hk : 0 < k)
    (n φ : ℕ → ℂ) (i : ℕ) :
    -edge r η k n φ i ≤
      k*η*‖n i‖*‖φ (i+2)‖ + k*η*‖φ i‖*‖n (i+2)‖ +
      (4*π^2*r*((i:ℝ)+2)*k*η)*‖φ i‖*‖φ (i+2)‖ := by
  have h1 := (abs_le.mp (Tail.pair_I (n i) (φ (i+2)))).1
  have h2 := (abs_le.mp (Tail.pair_I (n (i+2)) (φ i))).1
  have h3 := (abs_le.mp (Tail.pair_I (φ i) (φ (i+2)))).2
  have hp := hr.1
  rw [edge,spectrum_step]
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos hk he).le,
    mul_le_mul_of_nonneg_left h2 (mul_pos hk he).le,
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4*π^2*r*((i:ℝ)+2)*k*η)]

lemma weight_floor (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (_hs : 0 < s) :
    c.D*s ≤ a c r s ∧ r*c.D*s^3 ≤ b c r s := by
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have h1 := sub_pos.mpr hr.2
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  unfold b
  linarith only [mul_nonneg h1.le ha,mul_nonneg (mul_nonneg h1.le hD.le) (sq_nonneg s)]

variable (H : Setup c r δ K₀ h η)

include H in
lemma Setup.edge_limits (hk : 0 < k) (i : ℕ) :
    let s := spectrum (i+1) k
    let κ := kappa c r δ
    (k*η)^2 ≤ 4*(κ/8*a c r s)*(κ/8*b c r s) ∧
    (4*π^2*r*((i:ℝ)+2)*k*η)^2 ≤ 4*(κ/8*b c r s)*(κ/8*b c r s) := by
  let s := spectrum (i+1) k
  let κ := kappa c r δ
  have hp := H.hr.1
  have hκ : 0 < κ := H.fraction.1
  have hD := c.diff_pos
  have hη := H.amplitude.1
  have hs : 0 < s := spectral_pos (by omega : 1 ≤ i+1) _
  obtain ⟨h1,h2⟩ := radius_square i hk
  obtain ⟨hA,hB⟩ := weight_floor c H.hr hs
  have hx : η ≤ κ/4 * (2*π^3*c.D*√r) := H.amplitude.2.1.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hy : η ≤ κ/4 * (π^3*c.D/4) := H.amplitude.2.1.trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  constructor
  · calc
      _ ≤ (κ/4*c.D*√r*(2*π^3*k))^2 :=
        pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hx hk.le).trans_eq (by ring)) _
      _ ≤ (κ/4*c.D*√r*s^2)^2 := by gcongr
      _ = 4*(κ/8*(c.D*s))*(κ/8*(r*c.D*s^3)) := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]; ring
      _ ≤ 4*(κ/8*a c r s)*(κ/8*b c r s) := by
        have hna := (a_pos c H.hr hs).le
        gcongr
  · have hxy : 4*π^2*r*((i:ℝ)+2)*k*η ≤ κ/4*b c r s := by
      calc
        _ ≤ 4*π^2*r*((i:ℝ)+2)*k*(κ/4*(π^3*c.D/4)) := by gcongr
        _ = κ/4*(r*c.D*(((i:ℝ)+2)*π^5*k)) := by ring
        _ ≤ κ/4*(r*c.D*s^3) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hxy 2).trans_eq (by ring)

end Near
end Transport.Proofs
