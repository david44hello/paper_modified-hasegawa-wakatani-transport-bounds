/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SingleField
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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

lemma profile_deriv (hν : 0 < ν) (Γ x : ℝ) :
    HasDerivAt (meanProfile ν Γ) (-Γ/ν*Real.cos (2*π*x)) x ∧
      ν*deriv (meanProfile ν Γ) x = Γ*(2*f x^2-1) := by
  have hd : HasDerivAt (meanProfile ν Γ) (-Γ/ν*Real.cos (2*π*x)) x := by
    convert! ((((hasDerivAt_id' x).const_mul (2*π)).sin).const_mul (-Γ/(2*π*ν))) using 1
    field_simp
  refine ⟨hd,?_⟩
  rw [hd.deriv,mul_assoc 2 π x,Real.cos_two_mul_eq_one_sub,f]
  field_simp
  ring

lemma cos_integral (u : ℝ) (hu : u ≠ 0) (hz : Real.sin u = 0) :
    (∫ x in (0:ℝ)..1, Real.cos (u*x)) = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun v => Real.sin (u*v)/u) (Real.cos (u*x)) x := by
    convert! (((hasDerivAt_id' x).const_mul u).sin.div_const u) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x => Real.cos (u*x))).intervalIntegrable _ _)]
  simp [hz]

lemma cos_second : (∫ x in (0:ℝ)..1, Real.cos (2*π*x)) = 0 :=
  cos_integral _ (by positivity) Real.sin_two_pi

lemma radial_mass : (∫ x in (0:ℝ)..1, f x^2) = 1/2 := by
  have h (x : ℝ) : f x^2 = (1-Real.cos (2*π*x))/2 := by
    rw [mul_assoc 2 π x,Real.cos_two_mul_eq_one_sub,f]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    intervalIntegrable_const ((by fun_prop : Continuous (fun x => Real.cos (2*π*x))).intervalIntegrable _ _),
    cos_second]
  norm_num

lemma harmonics (x : ℝ) : -2*f x*Real.cos (2*π*x) = f x-Real.sin (3*π*x) := by
  rw [mul_assoc 2 π x,mul_assoc 3 π x,Real.cos_two_mul_eq_one_sub,Real.sin_three_mul,f]
  ring

lemma orthogonal_third : (∫ x in (0:ℝ)..1, f x * Real.sin (3*π*x)) = 0 := by
  have he (x : ℝ) : f x*Real.sin (3*π*x) = (Real.cos (2*π*x)-Real.cos (4*π*x))/2 := by
    have hh := Real.two_mul_sin_mul_sin (π*x) (3*π*x)
    rw [show π*x-3*π*x = -(2*π*x) by ring,Real.cos_neg,
      show π*x+3*π*x = 4*π*x by ring] at hh
    unfold f
    linarith only [hh]
  have h₄ : Real.sin (4*π) = 0 := by
    simpa using Real.sin_nat_mul_pi 4
  have hc (a : ℝ) : Continuous (fun x => Real.cos (a*x)) := by fun_prop
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _),cos_second,
    cos_integral _ (by positivity) h₄]
  norm_num

lemma normalized_projection :
    (∫ x in (0:ℝ)..1, f x^2*Real.cos (2*π*x)) = -1/4 := by
  have he (x : ℝ) : f x^2*Real.cos (2*π*x) = (f x*Real.sin (3*π*x)-f x^2)/2 := by
    linarith only [congrArg (f x * ·) (harmonics x)]
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous (fun x => f x*Real.sin (3*π*x)) := by fun_prop
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    ((show Continuous (fun x => f x^2) by fun_prop).intervalIntegrable _ _),orthogonal_third,radial_mass]
  norm_num

end SingleCalculation
open SingleCalculation
open scoped ComplexConjugate

theorem single_mean (ν Γ : ℝ) (hν : 0 < ν) :
    let M := SingleMode.meanProfile ν Γ
    M 0 = 0 ∧ M 1 = 0 ∧
    (∀ x, HasDerivAt M (-Γ/ν*Real.cos (2*π*x)) x ∧
      ν*deriv M x = Γ*(2*SingleMode.f x^2-1)) ∧
    ∀ (N : ℝ → ℝ) (C : ℝ), ContinuousOn N (Icc 0 1) → DifferentiableOn ℝ N (Ioo 0 1) →
      N 0 = 0 → N 1 = 0 →
      (∀ x ∈ Ioo (0:ℝ) 1, 2*Γ*SingleMode.f x^2-ν*deriv N x = C) →
      C = Γ ∧ Set.EqOn N M (Icc 0 1) := by
  intro M
  have h₀ : M 0 = 0 := by simp [M,SingleMode.meanProfile]
  have h₁ : M 1 = 0 := by simp [M,SingleMode.meanProfile]
  refine ⟨h₀,h₁,profile_deriv hν Γ,?_⟩
  intro N C hc hd hn hm hf
  have hcont : Continuous M := by unfold M SingleMode.meanProfile; fun_prop
  have hdiff (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun z => N z-M z) ((Γ-C)/ν) x := by
    have hn' := (hd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
    have hm' := (profile_deriv hν Γ x).1.differentiableAt
    convert! hn'.hasDerivAt.sub hm'.hasDerivAt using 1
    rw [div_eq_iff hν.ne']
    linarith only [hf x hx,(profile_deriv hν Γ x).2]
  have hsec (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) : (Γ-C)/ν = (N x-M x)/x := by
    obtain ⟨y,_,hy⟩ := exists_hasDerivAt_eq_slope (fun v => N v-M v) (fun _ => (Γ-C)/ν)
      hx ((hc.sub hcont.continuousOn).mono (Icc_subset_Icc_right hu))
      (fun v hv => hdiff v ⟨hv.1,hv.2.trans_le hu⟩)
    simpa only [hn,h₀,sub_zero] using hy
  have he := hsec 1 zero_lt_one le_rfl
  rw [hm,h₁,sub_zero,zero_div] at he
  refine ⟨(sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hν.ne')).symm,?_⟩
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,hn,h₀]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ((hsec x h hx.2).symm.trans he)).resolve_right h.ne')

theorem single_projection (b : ℝ) :
    let f := SingleMode.f
    (∫ x in (0:ℝ)..1, f x^2) = 1/2 ∧
    (∫ x in (0:ℝ)..1, f x^2*Real.cos (2*π*x))/(∫ x in (0:ℝ)..1, f x^2) = -1/2 ∧
    (∫ x in (0:ℝ)..1, f x*Real.sin (3*π*x)) = 0 ∧
    (∫ x in (0:ℝ)..1, 2*f x^2*(2*π*b*Real.cos (2*π*x))) = -π*b := by
  intro f
  refine ⟨radial_mass,?_,orthogonal_third,?_⟩
  · unfold f
    rw [normalized_projection,radial_mass]
    norm_num
  · have h (x : ℝ) : 2*f x^2*(2*π*b*Real.cos (2*π*x)) =
        (4*π*b)*(f x^2*Real.cos (2*π*x)) := by ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul]
    unfold f
    rw [normalized_projection]
    ring

end Transport.Proofs
end
