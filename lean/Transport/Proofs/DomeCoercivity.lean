/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeLimit
public import Transport.Proofs.CoupledRate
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

/-- Relative bound for the imaginary cross term. -/
lemma cross_bound {A B C ρ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ ρ)
    (h : C^2 ≤ ρ^2*(4*A*B)) (q w : ℂ) :
    |C*(star w*q).im| ≤ ρ*(A*‖q‖^2+B*‖w‖^2) := by
  have hi := Complex.abs_im_le_norm (star w*q)
  rw [norm_mul,norm_star] at hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow]
  have hj := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,mul_pow] at hj
  refine (mul_le_mul h hj (sq_nonneg _) (by positivity)).trans ?_
  nlinarith only [mul_nonneg (sq_nonneg ρ) (sq_nonneg (A*‖q‖^2-B*‖w‖^2))]

/-- Test the form on a real amplitude and a purely imaginary one for necessity. -/
lemma cross_iff {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) :
    (∃ ρ ∈ Ico (0:ℝ) 1, ∀ q w : ℂ, |C*(star w*q).im| ≤ ρ*(A*‖q‖^2+B*‖w‖^2)) ↔
      C^2 < 4*A*B := by
  constructor
  · rintro ⟨ρ,hρ,h⟩
    have he := h (Complex.I*↑(2*B)) C
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_add, add_zero,
      one_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
    rw [abs_of_pos hb, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    have hlt := he.trans_lt (mul_lt_of_lt_one_left (by positivity) hρ.2)
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [(le_abs_self _).trans_lt hlt]
  · intro h
    let ρ := C/√(4*A*B)
    have hρ : 0 < ρ := by unfold ρ; positivity
    have hu : ρ < 1 := (div_lt_one (by positivity)).mpr ((Real.lt_sqrt hc.le).mpr h)
    refine ⟨ρ,⟨hρ.le,hu⟩,cross_bound ha.le hb.le hρ.le ?_⟩
    rw [show ρ = C/√(4*A*B) from rfl, div_pow,Real.sq_sqrt (by positivity),
      div_mul_cancel₀ _ (by positivity)]

lemma product_identity (c : Params) (r : ℝ) (hs : 0 < s) :
    dissDet c.D c.α r s = (1+s)^2*
      (((1-r)/(1+s)+r)*c.D*s*((1-r)*(c.α+c.D*s^2/(1+s)))) := by
  rw [determinant_factor]
  field_simp
  ring

lemma mode_product (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (hk : 0 < k) :
    4*(((1-r)/(1+s)+r)*c.D*s)*((1-r)*(c.α+c.D*s^2/(1+s))) =
      k^2*modeNL c r s k^2/(1+s)^2 := by
  have h := determinant_threshold c he ha _ _ _ hr hs hk
  rw [product_identity c r hs] at h
  rw [eq_div_iff (by positivity)]
  linarith only [h]

end Comparison
open Comparison Stability

theorem dome_coordinates (c : Params) (r s : ℝ) (hs : 0 < s) (n φ : ℂ) :
    let q := -(s:ℂ)*φ-n
    let w := n-φ
    n = ((s:ℂ)*w-q)/(1+s) ∧ φ = -(q+w)/(1+s) ∧
    Dome.diagonal c r s q w = (1-r)*(c.D*s*‖n‖^2+c.D*s^2*‖φ‖^2+c.α*‖w‖^2) +
      r*c.D*s*‖q‖^2 ∧
    4*(1-r)*s*(1+r*s) = (1+s)^2*(1-((1+(2*r-1)*s)/(1+s))^2) := by
  intro q w
  have hd : 1+(s:ℂ) ≠ 0 := by
    exact_mod_cast (show 1+s ≠ 0 by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · unfold q w
    field_simp
    ring
  · unfold q w
    field_simp
    ring
  · rw [orthogonal c.D c.α s hs]
    unfold Dome.diagonal q w
    ring
  · field_simp
    ring

theorem dome_coercivity (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r s k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hk : 0 < k) :
    let A := ((1-r)/(1+s)+r)*c.D*s
    let B := (1-r)*(c.α+c.D*s^2/(1+s))
    ((∃ ρ ∈ Ico (0:ℝ) 1, ∀ q w : ℂ,
      |c.G*k/(1+s)*(star w*q).im| ≤ ρ*Dome.diagonal c r s q w) ↔
      c.G^2*k^2/(1+s)^2 < 4*A*B) ∧
    (c.G^2*k^2/(1+s)^2 < 4*A*B ↔ c.G < modeNL c r s k) := by
  intro A B
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hD := c.diff_pos
  have hG := c.drop_pos
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < c.G*k/(1+s) := by positivity
  constructor
  · rw [← mul_pow, ← div_pow]
    exact cross_iff hA hB hC
  · have hm : 0 ≤ modeNL c r s k := by unfold modeNL; positivity
    unfold A B
    rw [mode_product he ha hr hs hk, div_lt_div_iff_of_pos_right (by positivity),
      mul_comm (k^2), mul_lt_mul_iff_left₀ (by positivity : 0 < k^2),
      pow_lt_pow_iff_left₀ hG.le hm (by decide)]

theorem dome_fraction (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    allModes c (fun s k => c.G / modeNL c r s k ≤ c.G / Neutral.energy c r ∧
      ∀ q w : ℂ, |c.G*k/(1+s)*(star w*q).im| ≤
        c.G / modeNL c r s k * Dome.diagonal c r s q w) := by
  intro j m hj hm
  let k := wave c m
  let s := spectrum j k
  let M := modeNL c r s k
  have hk : 0 < k := Near.wave_pos c hm
  have hs : 0 < s := Near.spectral_pos hj k
  have hD := c.diff_pos
  have hG := c.drop_pos
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hp : 0 < Neutral.energy c r := Near.critical_pos he ha hr
  have hu : Neutral.energy c r ≤ M := Near.critical_le c r hj hm
  have hM := hp.trans_le hu
  refine ⟨div_le_div_of_nonneg_left hG.le hp hu, ?_⟩
  change ∀ q w : ℂ, |c.G*k/(1+s)*(star w*q).im| ≤ c.G/M * Dome.diagonal c r s q w
  unfold Dome.diagonal
  apply cross_bound (by positivity) (by positivity) (by positivity)
  rw [mode_product he ha hr hs hk]
  change _ ≤ _ * (k^2*M^2/(1+s)^2)
  exact le_of_eq (by field_simp)

end Transport.Proofs
end
