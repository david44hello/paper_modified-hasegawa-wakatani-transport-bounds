/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeFigure
public import Transport.Defs.SingleMode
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

lemma mode_data (hc : B2.At c c.G) :
    c.D = 1/1000 ∧ c.μ = c.D ∧ c.α = 10 ∧ c.Ly = 2*π ∧ c.R = 10000 := by
  have hd : c.D = 1/1000 := by simpa [B2] using hc.2.1
  have he := hc.1.trans hc.2.1.symm
  have ha : c.α = 10 := by simpa [B2] using hc.2.2.1
  exact ⟨hd,he,ha,hc.2.2.2.1,by rw [Params.R,ha,he,hd]; norm_num⟩

lemma s_pos : 0 < s := by unfold s; positivity

lemma polynomial_eq (c : Params) (z : ℂ) :
    (s:ℂ)*SingleMode.polynomial c c.G z = Neutral.characteristic c s 2 z := by
  have hs := Complex.ofReal_ne_zero.mpr s_pos.ne'
  unfold SingleMode.polynomial Neutral.characteristic
  push_cast
  field_simp
  ring

lemma normalized_pair (c : Params) (ha : 0 < c.α) (E w : ℝ)
    (hz : SingleMode.polynomial c E (Complex.I*w) = 0) :
    let L := ↑(c.D*s)+Complex.I*(w:ℂ)
    let a := 1+(s:ℂ)*L/c.α
    ((s:ℂ)*L+c.α)-c.α*a = 0 ∧ (Complex.I*2*E-c.α)+(L+c.α)*a = 0 := by
  intro L a
  have hα := Complex.ofReal_ne_zero.mpr ha.ne'
  have hs := Complex.ofReal_ne_zero.mpr s_pos.ne'
  have hh : (s:ℂ)*L^2+↑(c.α*(1+s))*L+Complex.I*2*E*c.α = 0 := by
    apply Eq.trans _ (mul_eq_zero_of_right (s:ℂ) hz)
    unfold L SingleMode.polynomial
    push_cast
    field_simp
    ring
  unfold a
  constructor
  · field_simp
    ring
  · field_simp
    push_cast at hh
    linear_combination hh

end SingleCalculation
open SingleCalculation

theorem single_characteristic (c : Params) (hc : B2.At c c.G) (z : ℂ) :
    Neutral.Eigen c SingleMode.s 2 z ↔ SingleMode.polynomial c c.G z = 0 := by
  obtain ⟨_,he,ha,_,_⟩ := mode_data hc
  rw [linear_characteristic c he (by linarith),← polynomial_eq,mul_eq_zero]
  exact or_iff_right (Complex.ofReal_ne_zero.mpr s_pos.ne')

theorem single_neutral (c : Params) (hc : B2.At c c.G) :
    let E := Neutral.linear c
    let s := SingleMode.s
    let w := SingleMode.ω c
    let a := SingleMode.ρ c
    let L := ↑(c.D*s)+Complex.I*(w:ℂ)
    E = modeLinear c s 2 ∧ E ∈ Ioo (2876215/1000000:ℝ) (2876225/1000000) ∧
    w < 0 ∧ a.im = s*w/c.α ∧ a.im < 0 ∧
    ((s:ℂ)*L+c.α)-c.α*a = 0 ∧ (Complex.I*2*E-c.α)+(L+c.α)*a = 0 ∧
    SingleMode.polynomial c E (Complex.I*w) = 0 := by
  intro E s w a L
  obtain ⟨hD,he,ha,hL,hR⟩ := mode_data hc
  have hα : 0 < c.α := by linarith
  have hs : 0 < s := s_pos
  have hν := c.diff_pos
  have hE : 0 < E := Stability.linear_positive hα
  obtain ⟨hm,hi,_⟩ := dome_figure_onset c he hD hL hR
  have hmode : E = modeLinear c s 2 := by
    change Neutral.linear c = _
    rw [Neutral.linear,← hm.1.2.2,(Stability.distinguished hL).2,(Stability.distinguished hL).1]
    rfl
  have hw : w < 0 := div_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity :
      0 < 2*E*c.α)) (by positivity : 0 < 2*c.D*s^2+c.α*(1+s))
  have him : a.im = s*w/c.α := by
    change (1+(s:ℂ)*L/c.α).im = _
    unfold L
    simp [Complex.mul_re,Complex.mul_im,Complex.div_ofReal_im]
  let C : Params := {c with G := E, drop_pos := hE}
  have hc' : B2.At C C.G := ⟨hc.1,hc.2.1,hc.2.2.1,hL,rfl⟩
  have hz : Neutral.Eigen C s 2 (Complex.I*w) :=
    ((linear_neutral C he hα _ _ hs (by norm_num)).1 w).mpr ⟨hmode, rfl⟩
  have hp : SingleMode.polynomial c E (Complex.I*w) = 0 :=
    (single_characteristic C hc' _).mp hz
  have hpair := normalized_pair c hα E w hp
  exact ⟨hmode,hi,hw,him,him.trans_lt (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hs hw) hα),hpair.1,hpair.2,hp⟩

end Transport.Proofs
end
