/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Variant
public import Transport.Proofs.WeakWindow
public import Transport.Proofs.ExactVorticity
public import Transport.Proofs.KineticBound
public import Transport.Proofs.RadialModes
public import Transport.Proofs.RadialWindow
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
open Weight Variant

namespace ViscousTest
open Channel Radial
variable {c : Params} {u : Fields} {A s β γ T : ℝ}

lemma modal_square (c : Params) (ha : A^2 = 1) (hb : 0 < β) (hs : 0 < s)
    (k : ℝ) (n φ : ℂ) :
    A*(-dot n (((k:ℂ)*Complex.I)*φ)) + β*(-dot φ (c.α*(φ-n))) - β*(c.μ*‖-(s:ℂ)*φ‖^2) ≤
      (β^2*c.α^2+k^2)/(4*β*M (viscous c) s)*‖-(s:ℂ)*φ-n‖^2 := by
  let P := (β^2*c.α^2+k^2)/(4*β*M (viscous c) s)
  have hM := Kinetic.cost_pos (viscous c) hs
  have hP : 0 ≤ P := by unfold P; positivity
  have ht : (-β*c.α)^2+(A*k)^2 ≤ (1:ℝ)^2*(4*P*(β*M (viscous c) s)) := by
    apply le_of_eq
    rw [mul_pow A,ha]
    unfold P
    field_simp
  have hh := coercive hP (mul_pos hb hM).le zero_le_one ht (-(s:ℂ)*φ-n) φ
  have hid : A*(-dot n (((k:ℂ)*Complex.I)*φ)) + β*(-dot φ (c.α*(φ-n))) - β*(c.μ*‖-(s:ℂ)*φ‖^2) =
      (-β*c.α)*dot (-(s:ℂ)*φ-n) φ + A*k*dot (-(s:ℂ)*φ-n) (Complex.I*φ) -
      β*M (viscous c) s*‖φ‖^2 := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    simp [dot,M,viscous,Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [hid,sub_le_iff_le_add]
  simpa only [one_mul] using! hh

lemma modal (hu : Solution c u .stressFree) (ha : A^2 = 1) (hb : 0 < β) :
    ModalBound c u A β 0 (fun l => price (viscous c) β (wave c l)) := by
  intro t ht m hm i
  obtain ⟨hz,hq,hf⟩ := high_modes hu ht hm i
  dsimp only [price]
  rw [bill,injection,transfer,mode_dy hu.potential_smooth hu.periodicφ ht.le,
    hz,hq,hf,← Channel.lattice]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add,add_zero,zero_sub,sq_abs]
  exact modal_square c ha hb (eigen_pos c (m,i)) (signedWave c m) _ _

lemma signed (hu : Solution c u .stressFree) {p : ℝ → ℝ} (hp : Admissible p)
    (ha : A^2 = 1) (hb : 0 < β) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m → Dominates p γ (price (viscous c) β (wave c m))) (hT : 0 < T) :
    A*avg (flux c u) T ≤ γ*avg (variance c u p) T + β*Variant.K c u 0/T := by
  have hr := rate_continuous hu 0
  have hs := avg_mono (((flux_cont hu).const_mul A).add (hr.const_mul β))
    ((continuous_variance hu hp).const_mul γ)
    (fun _ ht => bill_bound hu ht hb.le hp hg hd (modal hu ha hb)) hT
  rw [WeakLift.avg_add_fn ((flux_cont hu).const_mul A) (hr.const_mul β) hT,avg_mul,avg_mul,
    avg_mul,integrate_rate (weighted_cont hu 0) hr (fun _ ht => weighted_deriv hu 0 ht) hT] at hs
  have hk : Variant.K c u 0 = weighted c u 0 0 := by simp [Variant.K,weighted]
  rw [hk]
  have hz := mul_nonneg hb.le (div_nonneg (weighted_nonneg c u 0 T) hT.le)
  rw [sub_div] at hs
  rw [mul_div_assoc]
  linarith only [hs,hz]

end ViscousTest

theorem kinetic_schur_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (p : ℝ → ℝ) (hp : Weight.Admissible p) (β γ : ℝ) (hb : 0 < β) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m →
      Weight.Dominates p γ (Weight.price (Variant.viscous c) β (wave c m)))
    (T : ℝ) (hT : 0 < T) :
    let q := fluct c (u.ζ-u.n)
    |avg (flux c u) T| ≤ γ*avg (mean c (radialWeight p (q*q))) T + β*Variant.K c u 0/T := by
  intro q
  apply abs_le.mpr
  constructor
  · exact neg_le.mp (by simpa only [neg_one_mul] using!
      ViscousTest.signed hu hp (by norm_num : (-1:ℝ)^2 = 1) hb hg hd hT)
  · simpa only [one_mul] using!
      ViscousTest.signed hu hp (by norm_num : (1:ℝ)^2 = 1) hb hg hd hT

end Transport.Proofs
end
