/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SingleNeutral
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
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
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace SingleCalculation
open SingleMode
open scoped ComplexConjugate

variable {c : Params} {A a : ℂ} {w x y t ν Γ G : ℝ}

def neutralRoot (c : Params) : ℂ := Complex.I*↑(ω c)
def coefficient (c : Params) : ℂ :=
  2*(neutralRoot c+↑(c.D*s))+↑(c.α*(1+1/s))
def forcing (c : Params) : ℂ := Complex.I*↑(2*c.α/s)

lemma coefficient_im (c : Params) : (coefficient c).im = 2*ω c := by
  simp [coefficient,neutralRoot]

lemma simple (hc : B2.At c c.G) : coefficient c ≠ 0 := by
  have hw : ω c < 0 := (single_neutral c hc).2.2.1
  intro he
  have h := coefficient_im c
  rw [he,Complex.zero_im] at h
  linarith

lemma slope_eq (c : Params) : SingleMode.slope c = -forcing c / coefficient c := by
  rw [forcing,← neg_mul]
  rfl

lemma transverse (hc : B2.At c c.G) : 0 < (SingleMode.slope c).re := by
  have hw : ω c < 0 := (single_neutral c hc).2.2.1
  have ha : 0 < c.α := by rw [(mode_data hc).2.2.1]; norm_num
  have hs := s_pos
  rw [slope_eq,Complex.div_re,coefficient_im]
  have hf : (forcing c).im = 2*c.α/s := by simp [forcing]
  have hr : (forcing c).re = 0 := by simp [forcing]
  rw [Complex.neg_re,Complex.neg_im,hr,hf,neg_zero,zero_mul,zero_div,zero_add]
  have hp := Complex.normSq_pos.mpr (simple hc)
  exact div_pos (mul_pos_of_neg_of_neg (by exact neg_neg_of_pos (by positivity))
    (by linarith)) hp

/-- Completing the square at the neutral root avoids choosing a sign at
the critical drive. The square root is evaluated near one. -/
def branch (c : Params) (x : ℂ) :=
  let B := coefficient c
  neutralRoot c + B/2*(Complex.sqrt (1-4*forcing c*(x-↑(Neutral.linear c))/B^2)-1)

lemma branch_base (c : Params) : branch c ↑(Neutral.linear c) = neutralRoot c := by
  simp [branch]

lemma smooth_branch (c : Params) : DifferentiableAt ℂ (branch c) ↑(Neutral.linear c) := by
  let u := fun x : ℂ => 1-4*forcing c*(x-↑(Neutral.linear c))/(coefficient c)^2
  have hu : Differentiable ℂ u := by unfold u; fun_prop
  have hx : u ↑(Neutral.linear c) ∈ Complex.slitPlane := by
    simp [u]
  have h := (Complex.differentiableAt_sqrt hx).comp _ (hu _)
  exact ((h.sub_const 1).const_mul (coefficient c/2)).const_add (neutralRoot c)

lemma increment (hc : B2.At c c.G) (G : ℝ) (z : ℂ) :
    SingleMode.polynomial c G z =
      (z-neutralRoot c)^2+coefficient c*(z-neutralRoot c)+
        forcing c*((G:ℂ)-↑(Neutral.linear c)) := by
  have h : SingleMode.polynomial c (Neutral.linear c) (neutralRoot c) = 0 :=
    (single_neutral c hc).2.2.2.2.2.2.2
  unfold SingleMode.polynomial at h ⊢
  unfold coefficient forcing
  push_cast at h ⊢
  linear_combination h

lemma branch_root (hc : B2.At c c.G) (G : ℝ) :
    SingleMode.polynomial c G (branch c G) = 0 := by
  let u := 4*forcing c*((G:ℂ)-↑(Neutral.linear c))/(coefficient c)^2
  have hs : Complex.sqrt (1-u) ^ 2 = 1-u := by
    simpa only [Complex.sqrt,Nat.cast_ofNat] using
      Complex.cpow_nat_inv_pow (1-u) (by decide : 2 ≠ (0:ℕ))
  have hb := simple hc
  have hx : coefficient c ^ 2 * (Complex.sqrt (1-u)^2-1) =
      -4*forcing c*((G:ℂ)-↑(Neutral.linear c)) := by
    rw [hs]
    unfold u
    field_simp
    ring
  rw [increment hc]
  change (neutralRoot c+coefficient c/2*(Complex.sqrt (1-u)-1)-neutralRoot c)^2 +
    coefficient c*(neutralRoot c+coefficient c/2*(Complex.sqrt (1-u)-1)-neutralRoot c) +
    forcing c*((G:ℂ)-↑(Neutral.linear c)) = 0
  linear_combination hx/4

lemma tangent (hc : B2.At c c.G) {l : ℝ → ℂ} {d : ℂ}
    (hl : l (Neutral.linear c) = neutralRoot c)
    (he : ∀ᶠ G in 𝓝 (Neutral.linear c), SingleMode.polynomial c G (l G) = 0)
    (hd : HasDerivAt l d (Neutral.linear c)) : d = SingleMode.slope c := by
  let E := Neutral.linear c
  let u := fun G => l G-neutralRoot c
  have hu : HasDerivAt u d E := hd.sub_const _
  have hz : u E = 0 := sub_eq_zero.mpr hl
  have hx := (((hu.mul hu).add (hu.const_mul (coefficient c))).add
    (((hasDerivAt_id' E).ofReal_comp.sub_const (E:ℂ)).const_mul (forcing c)))
  have h0 : HasDerivAt (fun _ : ℝ => (0:ℂ))
      (d*u E+u E*d+coefficient c*d+forcing c*↑(1:ℝ)) E := by
    apply hx.congr_of_eventuallyEq
    filter_upwards [he] with G hG
    rw [increment hc,sq] at hG
    exact hG.symm
  have h := h0.unique (hasDerivAt_const E (0:ℂ))
  simp only [hz,zero_mul,mul_zero,zero_add,Complex.ofReal_one,mul_one] at h
  rw [slope_eq,eq_div_iff (simple hc)]
  linear_combination h

end SingleCalculation
open SingleCalculation
open scoped ComplexConjugate

theorem single_crossing (c : Params) (hc : B2.At c c.G) :
    let E := Neutral.linear c
    let z := Complex.I*↑(SingleMode.ω c)
    let d := SingleMode.slope c
    0 < d.re ∧ ∃ l : ℝ → ℂ, l E = z ∧
      (∀ᶠ G in 𝓝 E, SingleMode.polynomial c G (l G) = 0) ∧ HasDerivAt l d E ∧
      HasDerivAt (fun G => (l G).re) d.re E := by
  intro E z d
  have hd := (smooth_branch c).hasDerivAt
  have ht := tangent hc (branch_base c) (Eventually.of_forall (branch_root hc)) hd.comp_ofReal
  rw [ht] at hd
  exact ⟨transverse hc,fun x => branch c x,branch_base c,
    Eventually.of_forall (branch_root hc),hd.comp_ofReal,hd.real_of_complex⟩

theorem single_tangent (c : Params) (hc : B2.At c c.G) :
    let E := Neutral.linear c
    let z := Complex.I*↑(SingleMode.ω c)
    (∀ (l : ℝ → ℂ) (d : ℂ), l E = z →
      (∀ᶠ G in 𝓝 E, SingleMode.polynomial c G (l G) = 0) →
      HasDerivAt l d E → d = SingleMode.slope c) ∧
    ∀ b γ : ℝ, (SingleMode.slope c * ↑b + Complex.I*↑γ).re = 0 ↔ b = 0 := by
  intro E z
  refine ⟨fun _ _ h₁ h₂ h₃ => tangent hc h₁ h₂ h₃, fun b γ => ?_⟩
  simp [Complex.mul_re,(transverse hc).ne']

end Transport.Proofs
end
