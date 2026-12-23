/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SingleMean
import Mathlib.Tactic.FunProp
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
namespace SingleCalculation
open SingleMode
open scoped ComplexConjugate

variable {c : Params} {A a : ℂ} {w x y t ν Γ G : ℝ}

lemma paired_deriv (A : ℂ) (w t x y : ℝ) :
    deriv (paired A w t x) y = 2*Complex.I*SingleMode.wave A w t x y +
      star (2*Complex.I*SingleMode.wave A w t x y) := by
  have h := carrier_y A w t x y
  exact (h.add h.star).deriv

private lemma wave_norm (A : ℂ) (w t x y : ℝ) :
    ‖SingleMode.wave A w t x y‖^2 = ‖A‖^2*f x^2 := by
  have h : ‖phase w t y‖ = 1 := by
    rw [phase,Complex.norm_exp]
    simp
  rw [SingleMode.wave,norm_mul,norm_mul,h,mul_one,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

private lemma flux_algebra (a z : ℂ) :
    -(a*(2*Complex.I*z*z+z*(2*Complex.I*z))).re + (-4*a.im*‖z‖^2) =
      -((a*z+star (a*z))*(2*Complex.I*z+star (2*Complex.I*z))).re := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- The oscillatory part of the quadratic flux is a periodic derivative. -/
private lemma flux_primitive (a A : ℂ) (w t x y : ℝ) :
    let z := SingleMode.wave A w t x
    let K := 2*quadraticFlux a A*f x^2
    HasDerivAt (fun v => -(a*(z v*z v)).re + K*v)
      (-(paired (a*A) w t x y * deriv (paired A w t x) y).re) y := by
  intro z K
  have h : HasDerivAt z (2*Complex.I*z y) y := carrier_y A w t x y
  have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y ((h.mul h).const_mul a)).neg
  have he : SingleMode.wave (a*A) w t x y = a*z y := by
    unfold z SingleMode.wave
    ring
  convert! hd.add ((hasDerivAt_id' y).const_mul K) using 1
  rw [paired_deriv,paired,he,mul_one]
  change -((a*z y+star (a*z y))*(2*Complex.I*z y+star (2*Complex.I*z y))).re =
    -(a*(2*Complex.I*z y*z y+z y*(2*Complex.I*z y))).re + K
  rw [← flux_algebra]
  unfold K z quadraticFlux
  rw [wave_norm]
  ring

private lemma cycle (A : ℂ) (w t x : ℝ) :
    SingleMode.wave A w t x (2*π) = SingleMode.wave A w t x 0 := by
  unfold SingleMode.wave phase
  push_cast
  rw [mul_zero,zero_add,mul_add,Complex.exp_add,
    show Complex.I*(2*(2*↑π)) = (↑(2:ℤ):ℂ)*(2*↑π*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I,one_mul]

lemma averaged_flux (a A : ℂ) (w t x : ℝ) :
    zonalFlux a A w t x = 2*quadraticFlux a A*f x^2 := by
  let z := SingleMode.wave A w t x
  let K := 2*quadraticFlux a A*f x^2
  let g := fun y => -(a*(z y*z y)).re + K*y
  let H := fun y => -(paired (a*A) w t x y * deriv (paired A w t x) y).re
  have h : Continuous H := by
    unfold H
    simp_rw [paired_deriv]
    unfold paired SingleMode.wave phase
    fun_prop
  change (∫ y in (0:ℝ)..2*π, H y)/(2*π) = K
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g)
    (fun y _ => flux_primitive a A w t x y) (h.intervalIntegrable _ _)]
  unfold g z
  rw [cycle]
  field_simp
  ring

end SingleCalculation
open SingleCalculation
open scoped ComplexConjugate

theorem single_flux (a A : ℂ) (w t : ℝ) :
    (∀ x, SingleMode.zonalFlux a A w t x =
      2*SingleMode.quadraticFlux a A*SingleMode.f x^2) ∧
    (∫ x in (0:ℝ)..1, SingleMode.zonalFlux a A w t x) = SingleMode.quadraticFlux a A ∧
    (a.im < 0 → A ≠ 0 → 0 < SingleMode.quadraticFlux a A) := by
  refine ⟨averaged_flux a A w t,?_,?_⟩
  · simp_rw [averaged_flux]
    rw [intervalIntegral.integral_const_mul,radial_mass]
    ring
  · intro ha hA
    exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) ha) (sq_pos_of_pos (norm_pos_iff.mpr hA))

theorem single_feedback (ν Γ G : ℝ) (hν : 0 < ν) (A : ℂ) (w t x y : ℝ) :
    let p := SingleMode.wave A w t
    let F := SingleMode.feedback ν Γ A w t
    let H := Complex.I*2*A*SingleMode.phase w t y*↑(Γ/(2*ν))
    (-SingleMode.bracket p (fun x _ => ↑(SingleMode.meanProfile ν Γ x)) x y = F x y) ∧
    F x y = H*Complex.ofReal (SingleMode.f x-Real.sin (3*π*x)) ∧
    -(G:ℂ)*deriv (p x) y + H*↑(SingleMode.f x) = -Complex.ofReal (G-Γ/(2*ν))*deriv (p x) y ∧
    deriv (SingleMode.paired A w t x) y * ↑(deriv (SingleMode.meanProfile ν Γ) x) =
      F x y + star (F x y) := by
  intro p F H
  have hm := (profile_deriv hν Γ x).1
  have hy : deriv (p x) y = 2*Complex.I*p x y := (carrier_y A w t x y).deriv
  constructor
  · unfold SingleMode.bracket F SingleMode.feedback
    rw [hm.ofReal_comp.deriv,hm.deriv,deriv_const]
    simp [p]
  refine ⟨?_,?_,?_⟩
  · unfold F SingleMode.feedback
    rw [(carrier_y A w t x y).deriv,hm.deriv,← harmonics x]
    unfold H SingleMode.wave
    push_cast
    ring
  · rw [hy]
    unfold p H SingleMode.wave
    push_cast
    ring
  · unfold F SingleMode.feedback
    rw [paired_deriv,(carrier_y A w t x y).deriv]
    simp only [Complex.star_def,map_mul,Complex.conj_ofReal,add_mul]

end Transport.Proofs
end
