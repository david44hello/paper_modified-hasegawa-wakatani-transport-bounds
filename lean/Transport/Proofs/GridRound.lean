/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transport.Proofs.Grid
open RationalTest

def Near (z : ℤ) (x e : ℝ) := |(z:ℝ) - S*x| ≤ e

variable {a b s : ℤ} {x y e f r : ℝ}

lemma precise (h : (a:ℝ) = S*x) : Near a x 0 := by
  simp [Near,h]

lemma Near.add (ha : Near a x e) (hb : Near b y f) : Near (a+b) (x+y) (e+f) := by
  unfold Near
  rw [Int.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma Near.sub (ha : Near a x e) (hb : Near b y f) : Near (a-b) (x-y) (e+f) := by
  unfold Near
  rw [Int.cast_sub,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ha hb)

lemma Near.scaleNat (k : ℕ) (ha : Near a x e) :
    Near ((k:ℤ)*a) ((k:ℝ)*x) ((k:ℝ)*e) := by
  unfold Near
  rw [Int.cast_mul,Int.cast_natCast,mul_left_comm S,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

lemma Near.relax (ha : Near a x e) (he : e ≤ f) : Near a x f :=
  le_trans ha he

lemma quotient (u : ℤ) {v : ℤ} (hv : 0 < v) :
    |((u/v:ℤ):ℝ) - (u:ℝ)/v| ≤ 1 := by
  have hv' : 0 < (v:ℝ) := by positivity
  have hlo : ((u/v:ℤ):ℝ) ≤ (u:ℝ)/v :=
    (le_div_iff₀ hv').mpr (by exact_mod_cast Int.ediv_mul_le u hv.ne')
  have hhi : (u:ℝ)/v < ((u/v:ℤ):ℝ)+1 :=
    (div_lt_iff₀ hv').mpr (by exact_mod_cast Int.lt_ediv_add_one_mul_self u hv)
  exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩

lemma Near.half (ha : Near a x e) : Near (a/2) (x/2) (1+e/2) := by
  unfold Near
  refine (abs_sub_le _ ((a:ℝ)/2) _).trans (add_le_add ?_ ?_)
  · simpa only [Int.cast_ofNat] using quotient a (show (0:ℤ) < 2 by decide)
  · rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact div_le_div_of_nonneg_right ha (by norm_num)

private lemma multiplier {u v : ℤ} {l h : ℝ} (hv : 0 < v)
    (h₁ : (u:ℝ)/v = (a:ℝ)*l) (h₂ : (a:ℝ) = S*x)
    (h₃ : |S*(l-h)| ≤ f) (hx : |x| ≤ e) :
    Near (u/v) (x*h) (1+e*f) := by
  unfold Near
  refine (abs_sub_le _ ((u:ℝ)/v) _).trans (add_le_add (quotient u hv) ?_)
  rw [h₁,h₂,show S*x*l - S*(x*h) = x*(S*(l-h)) by ring,abs_mul]
  exact mul_le_mul hx h₃ (abs_nonneg _) ((abs_nonneg x).trans hx)

lemma Encloses.direct_bound (hs : Encloses s r) (ha : (a:ℝ) = S*x) (hx : |x| ≤ 1) :
    Near (direct a s) (x*r) 6401 := by
  have hS : 0 < (scale:ℤ) := by norm_num [scale]
  have h : |S*((s:ℝ)/S-r)| ≤ 6400 := by
    rw [← neg_sub,mul_neg,abs_neg,abs_of_nonneg (mul_nonneg positive.le (sub_nonneg.mpr hs.upper))]
    exact hs.close
  have hex : ((a*s:ℤ):ℝ)/(scale:ℤ) = (a:ℝ)*((s:ℝ)/S) := by
    rw [Int.cast_mul,Int.cast_natCast,mul_div_assoc]; rfl
  exact (multiplier hS hex ha h hx).relax (by norm_num)

lemma Encloses.inverse_bound (hs : Encloses s r) (ha : (a:ℝ) = S*x) (hx : |x| ≤ e) :
    Near (inverse a s) (x/r) (1+e) := by
  have hex : ((a*scale:ℤ):ℝ)/s = (a:ℝ)*((s:ℝ)/S)⁻¹ := by
    rw [Int.cast_mul,Int.cast_natCast,inv_div,mul_div_assoc]; rfl
  rw [div_eq_mul_inv]
  exact (multiplier hs.pos hex ha hs.inv hx).relax (by rw [mul_one])

lemma Encloses.square_bound (hs : Encloses s r) (ha : (a:ℝ) = S*x) (hx : |x| ≤ e) :
    Near (twice a s) (x/r^2) (1+e*2) := by
  have hex : ((a*scale*scale:ℤ):ℝ)/(s*s:ℤ) = (a:ℝ)*(((s:ℝ)/S)⁻¹)^2 := by
    push_cast
    rw [inv_div,div_pow,← mul_div_assoc]
    unfold S
    ring
  rw [div_eq_mul_inv,← inv_pow]
  exact multiplier (mul_pos hs.pos hs.pos) hex ha hs.invSq hx

end Transport.Proofs.Grid
end
