/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharedCauchy
public import Transport.Proofs.SharedJensen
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

lemma zero_weights (hu : Solution c u .stressFree) (hT : 0 < T) (hx : X c u T = 0) :
    (∀ z, Z c u T z = 0) ∧ Y c u T = 0 ∧ Variant.Q c u T = 0 := by
  obtain ⟨hn,hs,hy,hQ,_⟩ := shared_moments c u hu T hT
  have he (z : Index) : Z c u T z = 0 :=
    le_antisymm ((hs.summable.le_tsum z (fun i _ => hn i)).trans_eq hx) (hn z)
  simp only [he,mul_zero] at hy hQ
  exact ⟨he,hy.unique hasSum_zero,hQ.unique hasSum_zero⟩

lemma product_cap (hu : Solution c u .stressFree) (hT : 0 < T) :
    c.α/2*√(X c u T*Y c u T) ≤ Variant.best c * Variant.Q c u T := by
  obtain ⟨_,_,_,_,hx,_⟩ := shared_moments c u hu T hT
  have ha := c.coupling_nonneg
  have hq : 0 ≤ Variant.Q c u T := avg_nonneg (normSq_nonneg _ _) hT
  rcases hx.eq_or_lt with hz|hp
  · rw [← hz,zero_mul,Real.sqrt_zero,mul_zero]
    exact mul_nonneg (variant_maximum c).1 hq
  let r := Y c u T/X c u T
  obtain ⟨hr,_,_,_,_,_,_,hs⟩ := shared_jensen c u hu T hT hp
  have hm := (variant_maximum c).2.2
    (show Weight.factor (Variant.viscous c) r ∈ Weight.factor (Variant.viscous c) '' Ici 0
      from ⟨r,hr,rfl⟩)
  have he : Variant.Q c u T*√r/minimumCost c r =
      Weight.factor (Variant.viscous c) r * Variant.Q c u T := by
    rw [Weight.factor,minimumCost,mul_comm (Variant.Q c u T),div_mul_eq_mul_div]
  rw [Variant.best,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hs.trans (he.le.trans (mul_le_mul_of_nonneg_right hm hq))

lemma sqrt_split (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a+b) ≤ √a + √b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (add_nonneg ha hb),add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  linarith only [show 0 ≤ √a * √b by positivity]

lemma separated {a b k x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hT : 0 < T) (h : b ≤ √y*√(a^2/4*x+k/T)) :
    b ≤ a/2*√(x*y) + √(y*k/T) := by
  refine h.trans ((mul_le_mul_of_nonneg_left
    (sqrt_split _ _ (by positivity) (by positivity)) (Real.sqrt_nonneg y)).trans_eq ?_)
  rw [show a^2/4 = (a/2)^2 by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),
    Real.sqrt_mul hx,mul_div_assoc,Real.sqrt_mul hy,mul_add]
  ring

end Shared
open Shared

theorem shared_zero (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) (hx : SharedSpectrum.X c u T = 0) :
    (∀ z, SharedSpectrum.Z c u T z = 0) ∧ SharedSpectrum.Y c u T = 0 ∧
    Variant.Q c u T = 0 ∧ avg (flux c u) T = 0 := by
  obtain ⟨hz,hy,hq⟩ := zero_weights hu hT hx
  refine ⟨hz,hy,hq,?_⟩
  have h := (shared_cauchy c u hu T hT).2
  rw [hy,Real.sqrt_zero,zero_mul] at h
  exact abs_nonpos_iff.mp h

theorem shared_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let X := SharedSpectrum.X c u T
    let Y := SharedSpectrum.Y c u T
    let e := SharedSpectrum.remainder c u T
    |avg (flux c u) T| ≤ c.α/2*√(X*Y) + e ∧
    c.α/2*√(X*Y) + e ≤ Variant.best c * Variant.Q c u T + e := by
  obtain ⟨_,_,_,_,hx,hy,_⟩ := shared_moments c u hu T hT
  have hk : 0 ≤ Variant.K c u 0 := div_nonneg (gradSq_nonneg _ _ _) (by norm_num)
  exact ⟨separated c.coupling_nonneg hx hy hk hT (shared_cauchy c u hu T hT).2,
    add_le_add_left (product_cap hu hT) _⟩

end Transport.Proofs
end
