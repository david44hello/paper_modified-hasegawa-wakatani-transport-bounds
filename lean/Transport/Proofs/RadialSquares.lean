/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialPrice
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

variable {s k : ℝ}

private lemma pv_pair (s : ℝ) (n φ : ℂ) :
    dot (-(s:ℂ)*φ-n) (Complex.I*(n-φ)) = (1+s)*dot n (Complex.I*φ) := by
  simp [dot]
  ring

private lemma force_pair (α : ℝ) (n φ : ℂ) :
    dot n (α*(φ-n)) - dot φ (α*(φ-n)) = -α*‖n-φ‖^2 := by
  simp [dot,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma pv_square (c : Params) (ha : 0 < c.α) (hs : 0 < s) (k : ℝ) (n φ : ℂ) :
    (2*c.G)*(-dot n (((k:ℂ)*Complex.I)*φ)) +
      (dot n (c.α*(φ-n)) - dot φ (c.α*(φ-n))) -
      (c.D*(s*‖n‖^2)+c.D*‖-(s:ℂ)*φ‖^2) ≤
      c.G^2*(k^2/((1+s)^2*Weight.H c s))*‖-(s:ℂ)*φ-n‖^2 := by
  let A := c.G^2*(k^2/((1+s)^2*Weight.H c s))
  have hD := c.diff_pos
  have hH : 0 < Weight.H c s := by unfold Weight.H; positivity
  have ha' : 0 ≤ A := by unfold A; positivity
  have ht : (0:ℝ)^2 + (-2*c.G*k/(1+s))^2 ≤ (1:ℝ)^2*(4*A*Weight.H c s) := by
    apply le_of_eq
    unfold A
    field_simp
    ring
  have he := coercive ha' hH.le zero_le_one ht (-(s:ℂ)*φ-n) (n-φ)
  rw [zero_mul,zero_add,pv_pair,← mul_assoc,div_mul_cancel₀ _ (by positivity),one_mul] at he
  rw [dot_scale_I,force_pair,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold A Weight.H at he
  unfold Weight.H
  linarith only [he,orthogonal c.D c.α s hs n φ,
    show 0 ≤ c.D*s/(1+s)*‖-(s:ℂ)*φ-n‖^2 by positivity]

private lemma kinetic_identity (c : Params) (s k β : ℝ) (n φ : ℂ) :
    -dot n (((k:ℂ)*Complex.I)*φ) + β*(-dot φ (c.α*(φ-n))) - β*(c.D*‖-(s:ℂ)*φ‖^2) =
      (-β*c.α)*dot (-(s:ℂ)*φ-n) φ + k*dot (-(s:ℂ)*φ-n) (Complex.I*φ) -
      β*Weight.M c s*‖φ‖^2 := by
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp [dot,Weight.M,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma kinetic_square (c : Params) (ha : 0 < c.α) (hb : 0 < β) (hs : 0 < s)
    (k : ℝ) (n φ : ℂ) :
    -dot n (((k:ℂ)*Complex.I)*φ) + β*(-dot φ (c.α*(φ-n))) - β*(c.D*‖-(s:ℂ)*φ‖^2) ≤
      (β^2*c.α^2+k^2)/(4*β*Weight.M c s)*‖-(s:ℂ)*φ-n‖^2 := by
  let A := (β^2*c.α^2+k^2)/(4*β*Weight.M c s)
  have hD := c.diff_pos
  have hM : 0 < Weight.M c s := by unfold Weight.M; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have ht : (-β*c.α)^2+k^2 ≤ (1:ℝ)^2*(4*A*(β*Weight.M c s)) := by
    apply le_of_eq
    unfold A
    field_simp
  rw [kinetic_identity,sub_le_iff_le_add]
  simpa only [one_mul] using! coercive hA (mul_pos hb hM).le zero_le_one ht (-(s:ℂ)*φ-n) φ

end Radial
end Transport.Proofs
