/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetSpectrum
public import Transport.Defs.Neutral
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Proofs
namespace Stability
open Neutral

variable {c : Params} {r s t k R h : ℝ} {j m : ℕ}

private lemma singular (A B C D : ℂ) (hb : B ≠ 0) :
    (∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ A*x-B*y = 0 ∧ C*x+D*y = 0) ↔ A*D+B*C = 0 := by
  constructor
  · rintro ⟨x,y,h,h1,h2⟩
    have hx : x ≠ 0 := by
      intro he
      subst x
      have hy : y = 0 := by simpa [hb] using h1
      simp [hy] at h
    apply (mul_eq_zero.mp (show (A*D+B*C)*x = 0 by linear_combination D*h1 + B*h2)).resolve_right hx
  · exact fun h => ⟨B,A,.inl hb,by ring,by linear_combination h⟩

def damping (c : Params) (s p : ℝ) := 2*s*p+c.α*(1+s)
def growth (c : Params) (s p : ℝ) :=
  (p^2+c.α*(1+s)*p/s)*(damping c s p)^2

lemma real_system (c : Params) (s k : ℝ) (z : ℂ) :
    let p := z.re+c.D*s
    characteristic c s k z = 0 ↔
    s*(p^2-z.im^2)+c.α*(1+s)*p = 0 ∧ damping c s p*z.im+k*c.G*c.α = 0 := by
  rw [Complex.ext_iff]
  simp only [characteristic,damping,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.zero_re,Complex.zero_im,
    pow_two]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith only [h1,h2]

lemma eliminate (ha : 0 < c.α) (hs : 0 < s) {p y : ℝ} (hp : 0 < p) (k : ℝ) :
    (s*(p^2-y^2)+c.α*(1+s)*p = 0 ∧ damping c s p*y+k*c.G*c.α = 0) ↔
    growth c s p = (k*c.G*c.α)^2 ∧ y = -(k*c.G*c.α)/damping c s p := by
  have hd : 0 < damping c s p := by unfold damping; positivity
  have h1 : s*(p^2-y^2)+c.α*(1+s)*p = 0 ↔ p^2+c.α*(1+s)*p/s = y^2 := by
    field_simp
    constructor <;> intro h <;> linarith only [h]
  have h2 : damping c s p*y+k*c.G*c.α = 0 ↔ y = -(k*c.G*c.α)/damping c s p := by
    rw [eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith only [h]
  rw [h1,h2]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨?_,h'⟩
    rw [growth,h,h',div_pow,neg_sq,div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')]
  · rintro ⟨h,h'⟩
    refine ⟨?_,h'⟩
    rw [h',div_pow,neg_sq,eq_div_iff (pow_ne_zero 2 hd.ne')]
    exact h

lemma at_neutral (he : c.μ = c.D) (ha : 0 < c.α) (hs : 0 < s) (hk : 0 < k) :
    growth c s (c.D*s) = (k*modeLinear c s k*c.α)^2 := by
  have hD := c.diff_pos
  rw [growth,damping,modeLinear,Params.R,he]
  simp only [mul_pow,div_pow,Real.sq_sqrt (show 0 ≤ c.α*c.D by positivity),
    Real.sq_sqrt (show 0 ≤ 1+s+s^2/(c.α/c.D) by positivity)]
  field_simp
  ring

lemma linear_pos (ha : 0 < c.α) (hs : 0 < s) (hk : 0 < k) :
    0 < modeLinear c s k := by
  have hD := c.diff_pos
  have hμ := c.visc_pos
  unfold modeLinear Params.R
  positivity

lemma strict_growth (ha : 0 < c.α) (hs : 0 < s) :
    StrictMonoOn (growth c s) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  unfold growth damping
  gcongr

end Stability
open Stability

theorem linear_characteristic (c : Params) (_he : c.μ = c.D) (ha : 0 < c.α)
    (s k : ℝ) (z : ℂ) :
    Neutral.Eigen c s k z ↔ Neutral.characteristic c s k z = 0 := by
  unfold Neutral.Eigen
  dsimp only
  rw [Stability.singular _ _ _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  unfold Neutral.characteristic
  push_cast
  ring_nf

end Transport.Proofs
