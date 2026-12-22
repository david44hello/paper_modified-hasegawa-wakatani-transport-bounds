/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.VariationResidual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set
open scoped Topology
namespace Transport.Proofs

open Variation
namespace FirstVariation
open scoped ContDiff

lemma regular (j : ℕ) (k : ℝ) (z A : ℂ) : smooth (carrier j k z A) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      A * Complex.exp (z*p.1 + Complex.I*↑(k*p.2.2)) * ↑(√2 * Real.sin (j*π*p.2.1))) := by
    simp only [show Complex.ofReal = ⇑Complex.ofRealCLM from rfl]
    fun_prop
  exact (Complex.reCLM.contDiff.comp h).contDiffOn

lemma real_deriv {u : ℝ → ℂ} {d : ℂ} {x : ℝ} (h : HasDerivAt u d x) :
    HasDerivAt (fun v => (u v).re) d.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

lemma in_time (j : ℕ) (k : ℝ) (z A : ℂ) (t x y : ℝ) :
    HasDerivAt (fun v => carrier j k z A v x y) (carrier j k z (z*A) t x y) t := by
  have h := (((((hasDerivAt_id' t).ofReal_comp.const_mul z).add_const
    (Complex.I*↑(k*y))).cexp).const_mul A).mul_const (↑(√2 * Real.sin (j*π*x)):ℂ)
  convert! real_deriv h using 1
  unfold carrier
  congr 1
  push_cast
  ring

lemma around (j : ℕ) (k : ℝ) (z A : ℂ) (t x y : ℝ) :
    HasDerivAt (carrier j k z A t x) (carrier j k z (Complex.I*k*A) t x y) y := by
  have h := ((((((hasDerivAt_id' y).const_mul k).ofReal_comp.const_mul Complex.I).const_add
    (z*(t:ℂ))).cexp).const_mul A).mul_const (↑(√2 * Real.sin (j*π*x)):ℂ)
  convert! real_deriv h using 1
  unfold carrier
  congr 1
  push_cast
  ring

lemma real_factor (j : ℕ) (k : ℝ) (z A : ℂ) (t x y : ℝ) :
    carrier j k z A t x y =
      (A * Complex.exp (z*t+Complex.I*↑(k*y))).re * (√2 * Real.sin (j*π*x)) := by
  simp only [carrier,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma amplitude (j : ℕ) (k : ℝ) (z A : ℂ) (r t x y : ℝ) :
    carrier j k z ((r:ℂ)*A) t x y = r * carrier j k z A t x y := by
  simp only [carrier, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

lemma radial_second (j : ℕ) (k : ℝ) (z A : ℂ) (t x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    dx (dx (carrier j k z A)) t x y = -(j*π)^2*carrier j k z A t x y := by
  let r := (j:ℝ)*π
  let B := (A * Complex.exp (z*t+Complex.I*↑(k*y))).re
  have first (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      dx (carrier j k z A) t v y = B*(√2*(Real.cos (r*v)*r)) := by
    unfold dx
    simp_rw [real_factor]
    have h := ((((hasDerivAt_id' v).const_mul r).sin.const_mul (√2)).const_mul B)
    exact (h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one v hv)).trans (by ring)
  have h := (((((hasDerivAt_id' x).const_mul r).cos.mul_const r).const_mul (√2)).const_mul B)
  refine (derivWithin_congr (s := Icc (0:ℝ) 1) (x := x)
    (f := fun v => B*(√2*(Real.cos (r*v)*r)))
    (f₁ := fun v => dx (carrier j k z A) t v y) (fun v hv => first v hv) (first x hx)).trans ?_
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx), real_factor]
  unfold B r
  ring

lemma poloidal_second (j : ℕ) (k : ℝ) (z A : ℂ) (t x y : ℝ) :
    dy (dy (carrier j k z A)) t x y = -k^2*carrier j k z A t x y := by
  have h : dy (carrier j k z A) t x = carrier j k z (Complex.I*k*A) t x :=
    funext fun v => (around j k z A t x v).deriv
  change deriv (dy (carrier j k z A) t x) y = _
  rw [h, (around _ _ _ _ _ _ _).deriv]
  have he : Complex.I*k*(Complex.I*k*A) = ↑(-k^2)*A := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he, amplitude]

end FirstVariation
open FirstVariation

theorem variation_carrier (j : ℕ) (k : ℝ) (z A : ℂ) (t x y : ℝ)
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    let f := Variation.carrier j k z A
    smooth f ∧ dt f t x y = Variation.carrier j k z (z*A) t x y ∧
    dy f t x y = Variation.carrier j k z (Complex.I*k*A) t x y ∧
    lap f t x y = -spectrum j k * f t x y := by
  intro f
  refine ⟨regular _ _ _ _, (in_time j k z A t x y).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 t ht), (around j k z A t x y).deriv, ?_⟩
  unfold f
  rw [lap,radial_second _ _ _ _ _ _ _ hx,poloidal_second,spectrum]
  ring

namespace FirstVariation

lemma periodic (c : Params) (j : ℕ) (m : ℤ) (z A : ℂ) (t x : ℝ) :
    Function.Periodic (carrier j (SkewFlux.waveNumber c m) z A t x) c.Ly := by
  intro y
  let k := SkewFlux.waveNumber c m
  have full : k*c.Ly = 2*π*m := div_mul_cancel₀ _ c.period_pos.ne'
  have phase : Complex.I * ↑(k*c.Ly) = (m:ℂ)*(2*π*Complex.I) := by
    rw [full]
    push_cast
    ring
  change carrier j k z A t x (y+c.Ly) = carrier j k z A t x y
  unfold carrier
  rw [mul_add k, Complex.ofReal_add, mul_add Complex.I, ← add_assoc, phase,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma zero_mean (c : Params) (j : ℕ) (m : ℤ) (hm : m ≠ 0) (z A : ℂ) (t x : ℝ) :
    zonal c (carrier j (SkewFlux.waveNumber c m) z A) t x = 0 := by
  let k := SkewFlux.waveNumber c m
  have hk : k ≠ 0 := by unfold k SkewFlux.waveNumber; have := c.period_pos; positivity
  let B := A/(Complex.I*(k:ℂ))
  have hB : Complex.I*k*B = A :=
    mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk))
  have h (y : ℝ) : HasDerivAt (carrier j k z B t x) (carrier j k z A t x y) y := by
    simpa only [hB] using around j k z B t x y
  have hc : Continuous (carrier j k z A t x) :=
    continuous_iff_continuousAt.mpr fun y => (around j k z A t x y).continuousAt
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := c.Ly)
    (fun v _ => h v) (hc.intervalIntegrable _ _)
  have hp : carrier j k z B t x c.Ly = carrier j k z B t x 0 := by
    simpa only [zero_add] using periodic c j m z B t x 0
  rw [hp, sub_self] at hv
  change (∫ y in (0:ℝ)..c.Ly, carrier j k z A t x y)/c.Ly = 0
  rw [hv,zero_div]

end FirstVariation

theorem variation_projection (c : Params) (j : ℕ) (m : ℤ) (hm : m ≠ 0)
    (z A : ℂ) (t x y : ℝ) :
    let k := SkewFlux.waveNumber c m
    let f := Variation.carrier j k z A
    k ≠ 0 ∧ Function.Periodic (f t x) c.Ly ∧ zonal c f t x = 0 ∧
    fluct c f t x y = f t x y ∧ f t 0 y = 0 ∧ f t 1 y = 0 := by
  intro k f
  have hz : zonal c f t x = 0 := zero_mean c j m hm z A t x
  refine ⟨?_,periodic c j m z A t x,hz,?_,?_,?_⟩
  · unfold k SkewFlux.waveNumber
    have := c.period_pos
    positivity
  · rw [fluct,hz,sub_zero]
  · simp [f,carrier]
  · simp [f,carrier,Real.sin_nat_mul_pi]

theorem variation_nonzero (j : ℕ) (hj : 1 ≤ j) (k : ℝ) (hk : k ≠ 0)
    (z A : ℂ) :
    (∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, Variation.carrier j k z A t x y = 0) ↔ A = 0 := by
  constructor
  · intro h
    let r := 1/(2*(j:ℝ))
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hjp : 0 < (j:ℝ) := zero_lt_one.trans_le hj'
    have hr : r ∈ Ioo (0:ℝ) 1 :=
      ⟨by unfold r; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have he : (j:ℝ)*π*r = π/2 := by unfold r; field_simp
    have vanish : carrier j k z A 1 r = fun _ => 0 := funext (h 1 one_pos r hr)
    have hv := h 1 one_pos r hr 0
    have hd := (around j k z A 1 r 0).deriv
    rw [vanish, (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv, eq_comm] at hd
    have nz : √(2:ℝ) ≠ 0 := by positivity
    have re : (A*Complex.exp z).re = 0 := by
      rw [real_factor,he,Real.sin_pi_div_two,mul_one] at hv
      simpa using (mul_eq_zero.mp hv).resolve_right nz
    have hi : (Complex.I*k*A*Complex.exp z).re = 0 := by
      rw [real_factor,he,Real.sin_pi_div_two,mul_one] at hd
      simpa using (mul_eq_zero.mp hd).resolve_right nz
    rw [mul_assoc (Complex.I*(k:ℂ)),mul_assoc Complex.I] at hi
    have hi' : k * (A*Complex.exp z).im = 0 := by
      simpa only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,zero_add,add_zero,one_mul,zero_sub,neg_eq_zero] using hi
    have hz : A*Complex.exp z = 0 := Complex.ext re ((mul_eq_zero.mp hi').resolve_left hk)
    exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
  · rintro rfl t _ x _ y
    simp [carrier]

theorem variation_admissible (c : Params) (j : ℕ) (hj : 1 ≤ j) (m : ℤ) (hm : m ≠ 0)
    (z a b : ℂ) :
    let k := SkewFlux.waveNumber c m
    let u := Variation.mode j k z a b
    SpatialTest c u ∧
    ((∃ t > 0, ∃ x ∈ Ioo (0:ℝ) 1, ∃ y, u.φ t x y ≠ 0 ∨ u.n t x y ≠ 0) ↔ a ≠ 0 ∨ b ≠ 0) := by
  intro k u
  have hk : k ≠ 0 := (variation_projection c j m hm z a 0 0 0).1
  have hφ : smooth u.φ := regular _ _ _ _
  have hn : smooth u.n := regular _ _ _ _
  constructor
  · refine ⟨hφ,hn,fun t _ x _ => ⟨periodic c j m z a t x,periodic c j m z b t x⟩,?_⟩
    intro t ht x hx y
    have wall (A : ℂ) : carrier j k z A t x y = 0 := by
      rcases hx with rfl|hx
      · simp [carrier]
      rw [mem_singleton_iff] at hx
      simp [hx,carrier,Real.sin_nat_mul_pi]
    have hx' : x ∈ Icc (0:ℝ) 1 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl <;> simp
    refine ⟨wall a,wall b,?_⟩
    change lap (carrier j k z a) t x y = 0
    rw [(variation_carrier j k z a t x y ht hx').2.2.2,wall,mul_zero]
  · constructor
    · rintro ⟨t,ht,x,hx,y,ha|hb⟩
      · exact Or.inl fun h => ha ((variation_nonzero j hj k hk z a).mpr h t ht x hx y)
      · exact Or.inr fun h => hb ((variation_nonzero j hj k hk z b).mpr h t ht x hx y)
    · intro h
      by_contra hzero
      push Not at hzero
      exact h.elim (fun h => h ((variation_nonzero j hj k hk z a).mp
        fun t ht x hx y => (hzero t ht x hx y).1))
        (fun h => h ((variation_nonzero j hj k hk z b).mp
          fun t ht x hx y => (hzero t ht x hx y).2))

end Transport.Proofs
end
