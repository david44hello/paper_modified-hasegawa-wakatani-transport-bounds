/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.FieldCalculus
public import Transport.Defs.Variation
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

namespace FirstVariation

lemma radial_scale (a : ℝ) (f : Field) : dx (a • f) = a • dx f := by
  funext t x y
  exact derivWithin_const_mul_field a

lemma poloidal_scale (a : ℝ) (f : Field) : dy (a • f) = a • dy f := by
  funext t x y
  exact deriv_const_mul_field a

lemma lap_scale (a : ℝ) (f : Field) : lap (a • f) = a • lap f := by
  funext t x y
  simp only [lap,radial_scale,poloidal_scale,Pi.smul_apply,smul_eq_mul,mul_add]

lemma jac_scale (a : ℝ) (f g : Field) (t x y : ℝ) :
    jac (a • f) (a • g) t x y = a^2*jac f g t x y := by
  simp only [jac,radial_scale,poloidal_scale,Pi.smul_apply,smul_eq_mul]
  ring

lemma time_scale {f : Field} (a : ℝ) (hf : smooth f) {t x : ℝ}
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dt (a • f) t x y = a * dt f t x y :=
  ((hf.hasDt ht hx y).const_mul a).derivWithin (uniqueDiffOn_Ici 0 t ht)

lemma projected_scale (c : Params) (a : ℝ) (f : Field) (t x y : ℝ) :
    fluct c (a • f) t x y = a * fluct c f t x y := by
  simp only [fluct,zonal,Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]
  ring

lemma quadratic_derivative (b d : ℝ) :
    HasDerivAt (fun a : ℝ => a*b + a^2*d) b 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  simpa [sq] using! (hi.mul_const b).add ((hi.mul hi).mul_const d)

end FirstVariation
open FirstVariation

theorem variation_residuals (c : Params) (u : Fields) :
    Solution c u .stressFree ↔ SpatialTest c u ∧
      ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
        Variation.vorticity c u t x y = 0 ∧ Variation.density c u t x y = 0 := by
  constructor
  · intro h
    refine ⟨⟨h.potential_smooth,h.density_smooth,h.periodic,h.boundary⟩, ?_⟩
    intro t ht x hx y
    exact ⟨sub_eq_zero.mpr (h.vorticity t ht x hx y),sub_eq_zero.mpr (h.density t ht x hx y)⟩
  · rintro ⟨⟨hφ,hn,hp,hw⟩,he⟩
    exact ⟨hφ,hn,hp,hw,fun t ht x hx y => sub_eq_zero.mp (he t ht x hx y).1,
      fun t ht x hx y => sub_eq_zero.mp (he t ht x hx y).2⟩

theorem variation_scale (c : Params) (u : Fields)
    (hφ : smooth u.φ) (hn : smooth u.n) (a : ℝ)
    (t x y : ℝ) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    let v := Variation.scale a u
    v.ζ t x y = a*u.ζ t x y ∧
    fluct c (v.φ-v.n) t x y = a*fluct c (u.φ-u.n) t x y ∧
    Variation.vorticity c v t x y = a*Variation.firstV c u t x y + a^2*jac u.φ u.ζ t x y ∧
    Variation.density c v t x y = a*Variation.firstN c u t x y + a^2*jac u.φ u.n t x y := by
  intro v
  have hz : v.ζ = a • u.ζ := lap_scale a u.φ
  have hp : fluct c (v.φ-v.n) t x y = a*fluct c (u.φ-u.n) t x y := by
    change fluct c (a • u.φ - a • u.n) t x y = _
    rw [← smul_sub, projected_scale]
  have hx' := Ioo_subset_Icc_self hx
  refine ⟨by rw [hz]; rfl, hp, ?_, ?_⟩
  · rw [Variation.vorticity, hz, hp, time_scale a (show smooth u.ζ from hφ.lap) ht.le hx' y,
      show v.φ = a • u.φ from rfl, jac_scale, lap_scale, Variation.firstV]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · rw [Variation.density, hp, show v.φ = a • u.φ from rfl, show v.n = a • u.n from rfl,
      time_scale a hn ht.le hx' y, jac_scale, lap_scale, poloidal_scale, Variation.firstN]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem variation_first (c : Params) (u : Fields)
    (hφ : smooth u.φ) (hn : smooth u.n)
    (t x y : ℝ) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun a => Variation.vorticity c (Variation.scale a u) t x y)
      (Variation.firstV c u t x y) 0 ∧
    HasDerivAt (fun a => Variation.density c (Variation.scale a u) t x y)
      (Variation.firstN c u t x y) 0 := by
  have h (a : ℝ) := (variation_scale c u hφ hn a t x y ht hx).2.2
  constructor
  · simp_rw [fun a => (h a).1]
    exact quadratic_derivative _ _
  · simp_rw [fun a => (h a).2]
    exact quadratic_derivative _ _

theorem variation_linearized (c : Params) (u : Fields)
    (hφ : smooth u.φ) (hn : smooth u.n) :
    Variation.Linearized c u ↔ ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
      Variation.firstV c u t x y = 0 ∧ Variation.firstN c u t x y = 0 := by
  constructor
  · intro h t ht x hx y
    have hd := variation_first c u hφ hn t x y ht hx
    exact ⟨hd.1.unique (h t ht x hx y).1, hd.2.unique (h t ht x hx y).2⟩
  · intro h t ht x hx y
    have hd := variation_first c u hφ hn t x y ht hx
    rwa [(h t ht x hx y).1,(h t ht x hx y).2] at hd

end Transport.Proofs
end
