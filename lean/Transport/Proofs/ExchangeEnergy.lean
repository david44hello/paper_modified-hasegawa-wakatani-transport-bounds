/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExchangeField
public import Transport.Proofs.VariationResidual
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

open ExchangeWork

theorem exchange_pairings (c : Params) (hL : c.Ly = 2*π) :
    let u := Exchange.sample
    let J := jac u.φ u.n
    mean c (Exchange.low * J) 0 = -π/8 ∧ mean c (Exchange.high * J) 0 = π/8 ∧
    mean c (u.n * J) 0 = 0 ∧ mean c (u.φ * jac u.φ u.ζ) 0 = 0 := by
  intro u J
  have H : SpatialTest c u := (exchange_spatial c hL).1
  have hp : PeriodicY c u.φ := fun t ht x hx => (H.2.2.1 t ht x hx).1
  have hn : PeriodicY c u.n := fun t ht x hx => (H.2.2.1 t ht x hx).2
  have wp : WallZero u.φ := fun t ht x hx y => (H.2.2.2 t ht x hx y).1
  have wn : WallZero u.n := fun t ht x hx y => (H.2.2.2 t ht x hx y).2.1
  have hj : smooth J := H.1.jac H.2.1
  have hnJ : mean c (u.n*J) 0 = 0 := mean_jac_zero_right H.1 H.2.1 hp hn wn le_rfl
  have hpJ : mean c (u.φ * jac u.φ u.ζ) 0 = 0 :=
    mean_jac_zero H.1 H.1.lap hp hp.lap wp le_rfl
  have hself := mean_jac_zero_right H.1 high_smooth hp (high_period c hL) high_zero le_rfl
  have hh : mean c (Exchange.high * J) 0 = π/8 := by
    have he : mean c (Exchange.high * J) 0 =
        mean c ((π/2) • (Exchange.high*Exchange.high) +
          Exchange.high * jac u.φ Exchange.high) 0 := by
      apply mean_congr
      intro x hx y
      have hx' := Ioo_subset_Icc_self hx
      change Exchange.high 0 x y * jac u.φ (Exchange.low + Exchange.high) 0 x y = _
      have hsplit : jac u.φ (Exchange.low + Exchange.high) 0 x y =
          jac Exchange.potential Exchange.low 0 x y + jac u.φ Exchange.high 0 x y := by
        change jac u.φ (Exchange.low + Exchange.high) 0 x y =
          jac u.φ Exchange.low 0 x y + jac u.φ Exchange.high 0 x y
        simp only [jac, dx_add low_smooth high_smooth le_rfl hx',
          dy_add low_smooth high_smooth le_rfl hx']
        ring
      rw [hsplit,advect_low x y hx']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      ring
    have hreg : Regular Exchange.high := high_smooth.cont
    have hjreg : Regular (jac u.φ Exchange.high) := (H.1.jac high_smooth).cont
    rw [he, regular_add ((hreg.prod hreg).scale (π/2))
      (hreg.prod hjreg) c le_rfl,mean_smul,hself]
    change π/2*normSq c Exchange.high 0 + 0 = _
    rw [high_norm c hL]
    ring
  have hsum : mean c ((Exchange.low + Exchange.high)*J) 0 = 0 := hnJ
  rw [add_mul,mean_add (low_smooth.mul hj) (high_smooth.mul hj) c le_rfl] at hsum
  exact ⟨by linarith only [hsum, hh],hh,hnJ,hpJ⟩

namespace ExchangeWork

lemma density_direction (c : Params) {f g : Field} (hf : Regular f) (hg : Regular g) :
    HasDerivAt (fun a : ℝ => normSq c (f - a • g) 0 / 2) (-mean c (f*g) 0) 0 := by
  have h (a : ℝ) : normSq c (f - a • g) 0 =
      normSq c f 0 - a*mean c (f*g) 0 - a*(mean c (f*g) 0 - a*normSq c g 0) := by
    have hv := hg.scale a
    unfold normSq
    rw [sub_mul, regular_sub (hf.prod (hf.diff hv)) (hv.prod (hf.diff hv)) c le_rfl,
      smul_mul_assoc,mean_smul,mul_sub,regular_sub (hf.prod hf) (hf.prod hv) c le_rfl,
      mul_sub, regular_sub (hg.prod hf) (hg.prod hv) c le_rfl, mul_comm g f,
      mul_smul_comm,mul_smul_comm,mean_smul,mean_smul]
  simp_rw [h]
  have hi := hasDerivAt_id' (0:ℝ)
  have hd := (((hasDerivAt_const (0:ℝ) (normSq c f 0)).sub (hi.mul_const (mean c (f*g) 0))).sub
    (hi.mul ((hasDerivAt_const (0:ℝ) (mean c (f*g) 0)).sub (hi.mul_const (normSq c g 0))))).div_const 2
  convert! hd using 1
  simp only [Pi.sub_apply]
  ring

lemma zonal_energy (c : Params) {f : Field} (hf : Regular f) :
    normSq c (f - fluct c f) 0 = normSq c f 0 - normSq c (fluct c f) 0 := by
  have hp := hf.project c
  unfold normSq
  rw [sub_mul,regular_sub (hf.prod (hf.diff hp)) (hp.prod (hf.diff hp)) c le_rfl,
    mul_sub,regular_sub (hf.prod hf) (hf.prod hp) c le_rfl, mul_sub,
    regular_sub (hp.prod hf) (hp.prod hp) c le_rfl, mul_comm (fluct c f) f,
    projected_mean c hf hf le_rfl]
  ring

end ExchangeWork

theorem exchange_derivatives (c : Params) (hL : c.Ly = 2*π) :
    let n := Exchange.displaced
    n 0 = Exchange.sample.n ∧ 0 < π/8 ∧
    HasDerivAt (fun a => normSq c (n a - fluct c (n a)) 0 / 2) (π/8) 0 ∧
    HasDerivAt (fun a => normSq c (fluct c (n a)) 0 / 2) (-π/8) 0 ∧
    HasDerivAt (fun a => normSq c (n a) 0 / 2) 0 0 := by
  intro n
  let u := Exchange.sample
  let J := jac u.φ u.n
  obtain ⟨hS,hf,_⟩ := exchange_spatial c hL
  have hu : Regular u.n := hS.2.1.cont
  have hj : Regular J := (hS.1.jac hS.2.1).cont
  have hn (a : ℝ) : Regular (n a) := hu.diff (hj.scale a)
  obtain ⟨_,hh,ht,_⟩ := exchange_pairings c hL
  have total : HasDerivAt (fun a => normSq c (n a) 0 / 2) 0 0 := by
    have hd := density_direction c hu hj
    rw [show mean c (u.n*J) 0 = 0 from ht, neg_zero] at hd
    exact hd
  have mix : mean c (fluct c u.n * fluct c J) 0 = π/8 := by
    rw [mul_comm, ← projected_mean c hj hu le_rfl, mul_comm J, show fluct c u.n = _ from hf]
    exact hh
  have projected : HasDerivAt (fun a => normSq c (fluct c (n a)) 0 / 2) (-π/8) 0 := by
    have he (a : ℝ) : normSq c (fluct c (n a)) 0 =
        normSq c (fluct c u.n - a • fluct c J) 0 := by
      apply mean_congr
      intro x hx y
      have he' : fluct c (n a) 0 x y = (fluct c u.n - a • fluct c J) 0 x y := by
        change fluct c (u.n - a • J) 0 x y = _
        rw [fluct_sub_eq c hu (hj.scale a) le_rfl (Ioo_subset_Icc_self hx) y,
          FirstVariation.projected_scale]
        rfl
      exact congrArg₂ (· * ·) he' he'
    simp_rw [he]
    have hd := density_direction c (hu.project c) (hj.project c)
    rwa [mix, ← neg_div] at hd
  refine ⟨by simp [n, Exchange.displaced], by positivity, ?_, projected, total⟩
  have split (a : ℝ) : normSq c (n a - fluct c (n a)) 0 / 2 =
      normSq c (n a) 0 / 2 - normSq c (fluct c (n a)) 0 / 2 := by
    rw [zonal_energy c (hn a),sub_div]
  simp_rw [split]
  convert! total.sub projected using 1
  ring

end Transport.Proofs
end
