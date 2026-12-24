/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.CoupledWindow
import Transport.Proofs.Optimize
import Transport.Proofs.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
noncomputable section
open Real Filter
namespace Transport.Proofs
namespace Coupled

lemma factor :
    coupledConstant ^ 15 = (2/3:ℝ)^16 * 4 / (15*π)^4 := by
  unfold coupledConstant
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num only [Nat.cast_ofNat, show (16:ℝ)/15*15 = 16 by norm_num, Real.rpow_ofNat]
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 15*π)]
  rw [show (1:ℝ)/8 * (↑(16:ℕ):ℝ) = 2 by norm_num,
    show (-((1:ℝ)/4)) * (↑(16:ℕ):ℝ) = -4 by norm_num, Real.rpow_neg (by positivity)]
  norm_num only [Real.rpow_ofNat]
  ring

lemma bound_power (c : Params) :
    c.coupledBound ^ 15 = ((2/3:ℝ)^16 * 4 / (15*π)^4) * c.D^6 * c.α * c.G^23 := by
  rw [Params.coupledBound,mul_pow,mul_pow,mul_pow,factor,
    ← Real.rpow_mul_natCast c.diff_pos.le, ← Real.rpow_mul_natCast c.coupling_nonneg,
    ← Real.rpow_mul_natCast c.drop_pos.le]
  norm_num only [Nat.cast_ofNat, show (2:ℝ)/5*15=6 by norm_num,
    show (1:ℝ)/15*15=1 by norm_num, show (23:ℝ)/15*15=23 by norm_num,
    Real.rpow_ofNat,Real.rpow_one]

private lemma scaled_power (c : Params) (L : ℝ) (hl : 0 ≤ L) :
    (32/27 * coeff c L)^4 * (c.D*c.G)^16 = c.coupledBound^15*L := by
  have hg := c.drop_pos
  have hd := c.diff_pos
  have ha := c.coupling_nonneg
  have hs {x : ℝ} (hx : 0 ≤ x) : (√x)^4 = x^2 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hx]
  rw [bound_power,coeff,mul_pow,mul_pow,mul_pow,hs (by positivity),
    div_pow _ c.D, mul_pow (√(c.α*(c.G*L))), Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem solve {c : Params} {L : ℝ} (ha : 0 < c.α) (hl : 0 ≤ L)
    (h : ∀ δ : ℝ, layer δ → 1 + L/(c.D*c.G) ≤ 1/(2*δ) + δ^3 * coeff c L) :
    L ≤ c.coupledBound := by
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hb : 0 ≤ c.coupledBound := by unfold Params.coupledBound coupledConstant; positivity
  rcases hl.eq_or_lt with he|hp
  · exact he.ge.trans hb
  have hc : 0 < coeff c L := by unfold coeff; positivity
  let U := √(√(32/27 * coeff c L))
  have hU : 0 < U := by unfold U; positivity
  have h4 : U^4 = 32/27*coeff c L := by
    unfold U
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hopt : L/(c.D*c.G) ≤ U := by
    apply (optimize (X := L/(c.D*c.G)) hU ?_).1
    intro δ hδ
    rw [h4]
    exact (h δ hδ).trans_eq (by ring)
  have h16 := pow_le_pow_left₀ hl ((div_le_iff₀ (mul_pos hd hg)).mp hopt) 16
  rw [mul_pow,show U^16 = (32/27*coeff c L)^4 by rw [← h4,← pow_mul],
    scaled_power c L hl] at h16
  apply (pow_le_pow_iff_left₀ hl hb (by decide : (15:ℕ) ≠ 0)).mp
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_succ]
  exact h16

end Coupled

theorem coupled_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) : Upper (avg (flux c u)) c.coupledBound := by
  obtain ⟨_,hb,hl,hn⟩ := from_lift c _ (channel_lift c u _ hu)
  exact ⟨hb,hl,Coupled.solve ha hn (fun _ hδ => Coupled.limit_window hu he ha hδ)⟩

end Transport.Proofs
end
