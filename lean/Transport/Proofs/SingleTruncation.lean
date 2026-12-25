/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SingleLinear
import Mathlib.Analysis.Calculus.Deriv.Inv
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

end SingleCalculation
open SingleCalculation
open scoped ComplexConjugate

theorem single_truncation (c : Params) (hc : B2.At c c.G)
    (G γ : ℝ) (hG : 0 < G) (A : ℂ) :
    let E := Neutral.linear c
    let Γ := SingleMode.quadraticFlux (SingleMode.ρ c) A
    let shift := G-E-Γ/(2*c.D)
    ((SingleMode.slope c * ↑shift + Complex.I*↑γ).re = 0 ↔ Γ = 2*c.D*(G-E)) ∧
    (Γ = 2*c.D*(G-E) → G-Γ/(2*c.D) = E ∧
      1+Γ/(c.D*G) = SingleMode.nusselt E G) := by
  intro E Γ shift
  have hd := c.diff_pos
  have hh : shift = 0 ↔ Γ = 2*c.D*(G-E) := by
    unfold shift
    rw [sub_eq_zero,eq_div_iff (by positivity),mul_comm (G-E),eq_comm]
  refine ⟨((single_tangent c hc).2 shift γ).trans hh,?_⟩
  intro h
  rw [h,SingleMode.nusselt]
  constructor <;> field_simp
  ring

theorem single_amplitude (c : Params) (hc : B2.At c c.G) :
    let E := Neutral.linear c
    let a := SingleMode.ρ c
    let C := SingleMode.amplitudeScale c
    0 < C ∧
    (∀ G ≥ E, ∀ A : ℂ, SingleMode.quadraticFlux a A = 2*c.D*(G-E) ↔
      ‖A‖ = C*SingleMode.smallParameter E G) ∧
    (∀ G > E, ∃ A : ℂ, A ≠ 0 ∧ SingleMode.quadraticFlux a A = 2*c.D*(G-E)) ∧
    Tendsto (SingleMode.smallParameter E) (𝓝[>] E) (𝓝 0) := by
  intro E a C
  have hE : 0 < E := lt_trans (by norm_num) (single_neutral c hc).2.1.1
  have hd := c.diff_pos
  have ha : a.im < 0 := (single_neutral c hc).2.2.2.2.1
  have h₀ : 0 < -2*a.im := mul_pos_of_neg_of_neg (by norm_num) ha
  have hC : C = √(2*c.D*E/(-2*a.im)) := rfl
  have hp : 0 < C := by rw [hC]; positivity
  have hs (G : ℝ) (h : G ≥ E) (A : ℂ) :
      SingleMode.quadraticFlux a A = 2*c.D*(G-E) ↔
        ‖A‖ = C*SingleMode.smallParameter E G := by
    rw [← pow_left_inj₀ (norm_nonneg A) (mul_nonneg hp.le (show 0 ≤ SingleMode.smallParameter E G from Real.sqrt_nonneg _))
      (by decide : 2 ≠ (0:ℕ))]
    rw [mul_pow,hC,Real.sq_sqrt (by positivity),SingleMode.smallParameter,
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h) hE.le)]
    rw [show 2*c.D*E/(-2*a.im)*((G-E)/E) = 2*c.D*(G-E)/(-2*a.im) by field_simp,
      eq_div_iff h₀.ne',mul_comm (‖A‖^2)]
    rfl
  refine ⟨hp,hs,?_,?_⟩
  · intro G h
    have hx : 0 < C*SingleMode.smallParameter E G :=
      mul_pos hp (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h) hE))
    refine ⟨↑(C*SingleMode.smallParameter E G),Complex.ofReal_ne_zero.mpr hx.ne',
      (hs G h.le _).mpr ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  · have ht : Continuous (SingleMode.smallParameter E) := by
      unfold SingleMode.smallParameter
      fun_prop
    simpa only [SingleMode.smallParameter,sub_self,zero_div,Real.sqrt_zero] using
      (ht.continuousWithinAt (x := E) (s := Set.Ioi E)).tendsto

theorem single_slope (E : ℝ) (hE : 0 < E) :
    SingleMode.nusselt E E = 1 ∧ HasDerivAt (SingleMode.nusselt E) (2/E) E := by
  refine ⟨by simp [SingleMode.nusselt,hE.ne'],?_⟩
  have hd := ((hasDerivAt_const E E).div (hasDerivAt_id' E) hE.ne').const_sub 1
  convert! ((hd.const_mul 2).const_add 1) using 1
  field_simp
  ring

theorem single_extrapolation (c : Params) (hc : B2.At c (16/5)) :
    let e := SingleMode.nusselt (Neutral.linear c) c.G - 1
    e ∈ Ioo (20235/100000:ℝ) (20245/100000) ∧
    ∀ x ∈ Icc (62065/1000000:ℝ) (62075/1000000),
      e/x ∈ Ioo (3255/1000:ℝ) (3265/1000) := by
  intro e
  have hc' : B2.At c c.G := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,rfl⟩
  obtain ⟨hl,hu⟩ := (single_neutral c hc').2.1
  have hG : c.G = 16/5 := hc.2.2.2.2
  have hb : e ∈ Ioo (202359375/1000000000:ℝ) (202365625/1000000000) := by
    unfold e SingleMode.nusselt
    rw [hG]
    constructor <;> linarith only [hl,hu]
  refine ⟨⟨by linarith [hb.1],by linarith [hb.2]⟩, fun x hx => ?_⟩
  have hx' : 0 < x := by linarith [hx.1]
  rw [mem_Ioo,lt_div_iff₀ hx',div_lt_iff₀ hx']
  constructor <;> linarith only [hb.1,hb.2,hx.1,hx.2]

end Transport.Proofs
end
