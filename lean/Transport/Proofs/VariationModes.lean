/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.VariationCarrier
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

lemma lap_equal {f g : Field} {t x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (h : ∀ r ∈ Icc (0:ℝ) 1, ∀ y, f t r y = g t r y) (y : ℝ) :
    lap f t x y = lap g t x y := by
  have hr (r : ℝ) (h' : r ∈ Icc (0:ℝ) 1) : dx f t r y = dx g t r y :=
    derivWithin_congr (fun u hu => h u hu y) (h r h' y)
  have hp : dy f t x = dy g t x := congrArg deriv (funext (h x hx))
  exact congrArg₂ (· + ·) (derivWithin_congr hr (hr x hx))
    (congrArg (fun p : ℝ → ℝ => deriv p y) hp)

lemma amplitude_sub (j : ℕ) (k : ℝ) (z a b : ℂ) :
    carrier j k z (a-b) = carrier j k z a - carrier j k z b := by
  funext t x y
  simp only [carrier, sub_mul, Complex.sub_re, Pi.sub_apply]

lemma amplitude_add (j : ℕ) (k : ℝ) (z a b : ℂ) :
    carrier j k z (a+b) = carrier j k z a + carrier j k z b := by
  funext t x y
  simp only [carrier, add_mul, Complex.add_re, Pi.add_apply]

lemma carrier_lap (j : ℕ) (k : ℝ) (z a : ℂ) (t x y : ℝ) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    lap (carrier j k z a) t x y = -spectrum j k * carrier j k z a t x y :=
  (variation_carrier j k z a t x y ht hx).2.2.2

lemma carrier_lap_time (j : ℕ) (k : ℝ) (z a : ℂ) (t x y : ℝ) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    dt (lap (carrier j k z a)) t x y =
      -spectrum j k * carrier j k z (z*a) t x y := by
  have he := derivWithin_congr (s := Ici (0:ℝ)) (x := t)
    (f₁ := fun v => lap (carrier j k z a) v x y)
    (f := fun v => -spectrum j k * carrier j k z a v x y)
    (fun v hv => carrier_lap j k z a v x y hv hx) (carrier_lap j k z a t x y ht hx)
  rw [derivWithin_const_mul_field] at he
  exact he.trans (congrArg (-spectrum j k * ·)
    ((variation_carrier j k z a t x y ht hx).2.1))

lemma carrier_bilap (j : ℕ) (k : ℝ) (z a : ℂ) (t x y : ℝ) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    lap (lap (carrier j k z a)) t x y =
      spectrum j k ^ 2 * carrier j k z a t x y := by
  have he := lap_equal (f := lap (carrier j k z a)) (g := -spectrum j k • carrier j k z a)
    (t := t) hx (fun r hr v => carrier_lap j k z a t r v ht hr) y
  rw [he,lap_scale,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    carrier_lap _ _ _ _ _ _ _ ht hx]
  ring

end FirstVariation
open FirstVariation

theorem variation_modal (c : Params) (j : ℕ) (m : ℤ) (hm : m ≠ 0)
    (z a b : ℂ) (t x y : ℝ) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    let k := SkewFlux.waveNumber c m
    let s := spectrum j k
    let u := Variation.mode j k z a b
    fluct c (u.φ-u.n) t x y = Variation.carrier j k z (a-b) t x y ∧
    Variation.firstV c u t x y =
      Variation.carrier j k z (-(((s:ℂ)*(z+↑(c.μ*s))+c.α)*a-c.α*b)) t x y ∧
    Variation.firstN c u t x y =
      Variation.carrier j k z ((Complex.I*k*c.G-c.α)*a+(z+↑(c.D*s)+c.α)*b) t x y := by
  intro k s u
  have hx' := Ioo_subset_Icc_self hx
  have he : fluct c (u.φ-u.n) t x y = carrier j k z (a-b) t x y := by
    change fluct c (carrier j k z a - carrier j k z b) t x y = _
    rw [← amplitude_sub]
    exact (variation_projection c j m hm z (a-b) t x y).2.2.2.1
  refine ⟨he, ?_, ?_⟩
  · rw [Variation.firstV, he]
    change dt (lap (carrier j k z a)) t x y -
      (c.α * carrier j k z (a-b) t x y + c.μ*lap (lap (carrier j k z a)) t x y) = _
    rw [carrier_lap_time _ _ _ _ _ _ _ ht.le hx',carrier_bilap _ _ _ _ _ _ _ ht.le hx']
    have h : -(((s:ℂ)*(z+↑(c.μ*s))+c.α)*a-c.α*b) =
        ↑(-s)*(z*a) - (↑c.α*(a-b) + ↑(c.μ*s^2)*a) := by push_cast; ring
    rw [h]
    simp only [amplitude_sub,amplitude_add,Pi.add_apply,Pi.sub_apply,amplitude,s]
    ring
  · rw [Variation.firstN, he]
    change dt (carrier j k z b) t x y -
      (c.α*carrier j k z (a-b) t x y + c.D*lap (carrier j k z b) t x y -
        c.G*dy (carrier j k z a) t x y) = _
    rw [(variation_carrier _ _ _ _ _ _ _ ht.le hx').2.1,
      carrier_lap _ _ _ _ _ _ _ ht.le hx',(variation_carrier j k z a t x y ht.le hx').2.2.1]
    have h : (Complex.I*k*c.G-c.α)*a+(z+↑(c.D*s)+c.α)*b =
        z*b - (↑c.α*(a-b) + ↑(-c.D*s)*b - ↑c.G*(Complex.I*k*a)) := by push_cast; ring
    rw [h]
    simp only [amplitude_sub,amplitude_add,Pi.add_apply,Pi.sub_apply,amplitude,s]
    ring

theorem variation_equations (c : Params) (he : c.μ = c.D) (j : ℕ) (hj : 1 ≤ j) (m : ℤ) (hm : m ≠ 0)
    (z a b : ℂ) :
    let k := SkewFlux.waveNumber c m
    let s := spectrum j k
    let L := z + (↑(c.D*s):ℂ)
    Variation.Linearized c (Variation.mode j k z a b) ↔
      ((s:ℂ)*L+c.α)*a-c.α*b = 0 ∧ (Complex.I*k*c.G-c.α)*a+(L+c.α)*b = 0 := by
  intro k s L
  let u := Variation.mode j k z a b
  let V := ((s:ℂ)*L+c.α)*a-c.α*b
  let D := (Complex.I*k*c.G-c.α)*a+(L+c.α)*b
  have hk : k ≠ 0 := (variation_projection c j m hm z a 0 0 0).1
  have hu : SpatialTest c u := (variation_admissible c j hj m hm z a b).1
  have both (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) :
      firstV c u t x y = carrier j k z (-V) t x y ∧
      firstN c u t x y = carrier j k z D t x y := by
    have h := (variation_modal c j m hm z a b t x y ht hx).2
    rw [he] at h
    exact h
  change Linearized c u ↔ V = 0 ∧ D = 0
  rw [variation_linearized c u hu.1 hu.2.1]
  constructor
  · intro h
    constructor
    · apply neg_eq_zero.mp
      apply (variation_nonzero j hj k hk z (-V)).mp
      exact fun t ht x hx y => (both t ht x hx y).1.symm.trans (h t ht x hx y).1
    · apply (variation_nonzero j hj k hk z D).mp
      exact fun t ht x hx y => (both t ht x hx y).2.symm.trans (h t ht x hx y).2
  · rintro ⟨hv,hd⟩ t ht x hx y
    exact ⟨(both t ht x hx y).1.trans
      ((variation_nonzero j hj k hk z (-V)).mpr (neg_eq_zero.mpr hv) t ht x hx y),
      (both t ht x hx y).2.trans ((variation_nonzero j hj k hk z D).mpr hd t ht x hx y)⟩

theorem variation_eigen (c : Params) (he : c.μ = c.D) (j : ℕ) (hj : 1 ≤ j) (m : ℤ) (hm : m ≠ 0)
    (z : ℂ) :
    let k := SkewFlux.waveNumber c m
    Neutral.Eigen c (spectrum j k) k z ↔
      ∃ a b : ℂ, let u := Variation.mode j k z a b
        SpatialTest c u ∧ Variation.Linearized c u ∧
        ∃ t > 0, ∃ x ∈ Ioo (0:ℝ) 1, ∃ y, u.φ t x y ≠ 0 ∨ u.n t x y ≠ 0 := by
  intro k
  constructor
  · rintro ⟨a,b,hne,h⟩
    obtain ⟨hs,hw⟩ := variation_admissible c j hj m hm z a b
    exact ⟨a,b,hs,(variation_equations c he j hj m hm z a b).mpr h,hw.mpr hne⟩
  · rintro ⟨a,b,_,hl,hn⟩
    exact ⟨a,b,(variation_admissible c j hj m hm z a b).2.mp hn,
      (variation_equations c he j hj m hm z a b).mp hl⟩

end Transport.Proofs
end
