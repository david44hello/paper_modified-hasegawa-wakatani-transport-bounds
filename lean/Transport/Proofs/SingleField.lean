/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SingleLinear
public import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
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

lemma carrier_x (A : ℂ) (w t x y : ℝ) :
    HasDerivAt (fun u => SingleMode.wave A w t u y)
      (A*↑(π*Real.cos (π*x))*phase w t y) x := by
  have hd := (((((hasDerivAt_id' x).const_mul π).sin).ofReal_comp).const_mul A).mul_const
    (phase w t y)
  convert! hd using 1
  push_cast
  ring

lemma carrier_y (A : ℂ) (w t x y : ℝ) :
    HasDerivAt (SingleMode.wave A w t x) (2*Complex.I*SingleMode.wave A w t x y) y := by
  have hd := (((((hasDerivAt_id' y).const_mul 2).add_const (w*t)).ofReal_comp).const_mul
    Complex.I).cexp.const_mul (A*↑(f x))
  convert! hd using 1
  unfold SingleMode.wave phase
  push_cast
  ring

lemma carrier_time (A : ℂ) (w t x y : ℝ) :
    HasDerivAt (fun u => SingleMode.wave A w u x y)
      (Complex.I*w*SingleMode.wave A w t x y) t := by
  have hd := (((((hasDerivAt_id' t).const_mul w).const_add (2*y)).ofReal_comp).const_mul
    Complex.I).cexp.const_mul (A*↑(f x))
  convert! hd using 1
  unfold SingleMode.wave phase
  push_cast
  ring

lemma carrier_xx (A : ℂ) (w t x y : ℝ) :
    HasDerivAt (deriv (fun u => SingleMode.wave A w t u y))
      (-(π:ℂ)^2*SingleMode.wave A w t x y) x := by
  have hx := funext fun v => (carrier_x A w t v y).deriv
  rw [hx]
  have hd := (((((hasDerivAt_id' x).const_mul π).cos.const_mul π).ofReal_comp).const_mul
    A).mul_const (phase w t y)
  convert hd using 1
  unfold SingleMode.wave f
  push_cast
  ring

lemma carrier_yy (A : ℂ) (w t x y : ℝ) :
    HasDerivAt (deriv (SingleMode.wave A w t x)) (-4*SingleMode.wave A w t x y) y := by
  rw [funext fun v => (carrier_y A w t x v).deriv]
  convert (carrier_y A w t x y).const_mul (2*Complex.I) using 1
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma pair_second {g : ℝ → ℂ} (hg : Differentiable ℝ g) {d : ℂ}
    (hd : HasDerivAt (deriv g) d x) :
    deriv (deriv (fun u => g u + star (g u))) x = d + star d := by
  have h : deriv (fun u => g u + star (g u)) =
      fun u => deriv g u + star (deriv g u) := by
    funext u
    exact ((hg u).hasDerivAt.add (hg u).hasDerivAt.star).deriv
  rw [h]
  exact (hd.add hd.star).deriv

lemma paired_lap (A : ℂ) (w t x y : ℝ) :
    laplacian (paired A w t) x y = -(s:ℂ)*paired A w t x y := by
  have hx : Differentiable ℝ (fun v => SingleMode.wave A w t v y) :=
    fun v => (carrier_x A w t v y).differentiableAt
  have hy : Differentiable ℝ (SingleMode.wave A w t x) :=
    fun v => (carrier_y A w t x v).differentiableAt
  unfold laplacian paired
  rw [pair_second hx (carrier_xx A w t x y),pair_second hy (carrier_yy A w t x y)]
  simp [s]
  ring

lemma bracket_scale {p : ℝ → ℝ → ℂ} {u v : ℂ} (a : ℂ)
    (hx : HasDerivAt (fun z => p z y) u x) (hy : HasDerivAt (p x) v y) :
    bracket p (fun x y => a*p x y) x y = 0 := by
  simp only [bracket,hx.deriv,hy.deriv,(hx.const_mul a).deriv,(hy.const_mul a).deriv]
  ring

end SingleCalculation
open SingleCalculation
open scoped ComplexConjugate

theorem single_field (A : ℂ) (w t x y : ℝ) :
    let p := SingleMode.wave A w t
    let P := SingleMode.paired A w t
    deriv (fun u => p u y) x = A*↑(π*Real.cos (π*x))*SingleMode.phase w t y ∧
    deriv (p x) y = 2*Complex.I*p x y ∧
    deriv (fun u => SingleMode.wave A w u x y) t = Complex.I*w*p x y ∧
    SingleMode.laplacian p x y = -(SingleMode.s:ℂ)*p x y ∧
    P x y = ↑(2*(p x y).re) ∧
    SingleMode.laplacian P x y = -(SingleMode.s:ℂ)*P x y ∧
    P 0 y = 0 ∧ P 1 y = 0 := by
  intro p P
  refine ⟨(carrier_x A w t x y).deriv,(carrier_y A w t x y).deriv,
    (carrier_time A w t x y).deriv,?_,?_,paired_lap A w t x y,?_,?_⟩
  · unfold p SingleMode.laplacian
    rw [(carrier_xx A w t x y).deriv,(carrier_yy A w t x y).deriv]
    unfold SingleMode.s
    push_cast
    ring
  · change p x y + star (p x y) = _
    apply Complex.ext <;> simp
    ring
  · simp [P,SingleMode.paired,SingleMode.wave,SingleMode.f]
  · simp [P,SingleMode.paired,SingleMode.wave,SingleMode.f]

theorem single_brackets (a A : ℂ) (w t x y : ℝ) :
    let p := SingleMode.wave A w t
    let n := SingleMode.wave (a*A) w t
    let P := SingleMode.paired A w t
    n x y = a*p x y ∧
    SingleMode.bracket P (SingleMode.laplacian P) x y = 0 ∧
    SingleMode.bracket p n x y = 0 ∧
    SingleMode.bracket (fun x y => star (p x y)) (fun x y => star (n x y)) x y = 0 := by
  intro p n P
  have he : n = fun u v => a*p u v := by
    funext u v
    unfold n p SingleMode.wave
    ring
  have hx := carrier_x A w t x y
  have hy := carrier_y A w t x y
  have hl : SingleMode.laplacian P = fun u v => -(SingleMode.s:ℂ)*P u v :=
    funext fun u => funext fun v => paired_lap A w t u v
  rw [he,hl]
  refine ⟨rfl,bracket_scale (p := P) _ (hx.add hx.star) (hy.add hy.star),
    bracket_scale (p := p) a hx hy,?_⟩
  simp only [star_mul,mul_comm _ (star a)]
  exact bracket_scale (p := fun u v => star (p u v)) (star a) hx.star hy.star

end Transport.Proofs
end
