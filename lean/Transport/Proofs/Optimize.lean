/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Balances
import Transport.Proofs.Coefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real
namespace Transport.Proofs

/-- The larger widths are unavailable. At the crossover, the minimizing
width is exactly one half. -/
lemma optimize {X U : ℝ} (hu : 0 < U)
    (h : ∀ δ : ℝ, layer δ → 1+X ≤ 1/(2*δ)+δ^3*(27/32)*U^4) :
    X ≤ U ∧ (4/3 ≤ U → 1+X ≤ U) := by
  by_cases hbig : 4/3 ≤ U
  · have hδ : layer (2/(3*U)) :=
      ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 3*U)).mpr (by linarith)⟩
    have hval : 1/(2*(2/(3*U)))+(2/(3*U))^3*(27/32)*U^4 = U := by field_simp; ring
    have hb := (h _ hδ).trans_eq hval
    exact ⟨by linarith, fun _ => hb⟩
  · have hh := h (1/2) ⟨by norm_num, le_rfl⟩
    have hc := pow_le_pow_left₀ hu.le (le_of_not_ge hbig) 3
    refine ⟨?_, fun h' => (hbig h').elim⟩
    linarith only [hu,hh,mul_le_mul_of_nonneg_right hc hu.le]

private lemma reduced_wall {c : Params} {L : ℝ} (h : WallLaw c L) (δ : ℝ) (hδ : layer δ) :
    1 + L/(c.D*c.G) ≤ 1/(2*δ) + δ^3*(27/32)*
      (scale c * √(1+2*c.d*√(L/(c.D*c.G))))^4 := by
  have hg := c.drop_pos
  have hd := c.diff_pos
  have hm := mismatch_nonneg c
  have hl := h.1
  have hr : √(c.G*L/c.D) = c.G * √(L/(c.D*c.G)) := by
    calc
      _ = √(c.G^2 * (L/(c.D*c.G))) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg c.G), Real.sqrt_sq hg.le]
  apply (h.2 δ hδ).trans_eq
  rw [hr, mul_pow (scale c), scale_four]
  have hp : 0 ≤ 1 + 2*c.d*√(L/(c.D*c.G)) := by positivity
  have h4 : (√(1 + 2*c.d*√(L/(c.D*c.G))))^4 = (1 + 2*c.d*√(L/(c.D*c.G)))^2 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt hp]
  rw [h4]
  field_simp
  ring

theorem wall_high (c : Params) (L : ℝ) (he : c.μ = c.D) (ha : 0 < c.α)
    (hg : ¬ lowDrive c) (h : WallLaw c L) : 1 + L/(c.D*c.G) ≤ c.equalBound := by
  have hd : c.d = 0 := by simp [Params.d, he]
  have hw := reduced_wall h
  simp only [hd, mul_zero, zero_mul, add_zero, Real.sqrt_one, mul_one] at hw
  have hs := scale_pos ha
  have hh : 4/3 ≤ scale c := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hs.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [scale_four]
    have hge := le_of_not_gt (show ¬ (c.G/c.D)^2 * √c.R < 480*π from hg)
    have hp := Real.pi_pos
    have hd' := c.diff_pos
    field_simp at hge ⊢
    linarith
  exact ((optimize hs hw).2 hh).trans (le_max_right _ _)

theorem wall_quadratic (c : Params) (L : ℝ) (ha : 0 < c.α) (h : WallLaw c L) :
    L^2 ≤ c.a^2 + c.b^2 * √L := by
  have hg := c.drop_pos
  have hd := c.diff_pos
  have hm := mismatch_nonneg c
  have hl := h.1
  have hs := scale_pos ha
  have hx := (optimize (U := scale c * √(1+2*c.d*√(L/(c.D*c.G))))
    (by positivity) (reduced_wall h)).1
  have hb := pow_le_pow_left₀ hl ((div_le_iff₀ (mul_pos hd hg)).mp hx) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sqrt_div hl] at hb
  rw [a_eq, b_sq]
  apply hb.trans_eq
  have hpos := Real.sqrt_pos.mpr (mul_pos hd hg)
  have hid : (c.D*c.G)^2 / √(c.D*c.G) = (c.D*c.G) * √(c.D*c.G) := by
    rw [div_eq_iff hpos.ne', mul_assoc, Real.mul_self_sqrt (mul_pos hd hg).le, sq]
  calc
    _ = (scale c * (c.D*c.G))^2 +
          2 * scale c ^ 2 * c.d * ((c.D*c.G)^2/√(c.D*c.G)) * √L := by ring
    _ = _ := by rw [hid]; ring

end Transport.Proofs
end
