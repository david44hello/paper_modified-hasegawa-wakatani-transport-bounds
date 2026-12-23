/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.WeightCertificates
public import Transport.Proofs.CosineWeights
public import Transport.Proofs.WeightEnvelope
public import Transport.Proofs.WeightTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory
open Weight Weighted Finset

namespace Weighted

lemma cos_end (r : ℕ) : Real.cos (2*r*π) = 1 := by
  rw [show (2:ℝ)*r*π = ↑(2*r)*π by push_cast; ring]
  rw [Real.cos_nat_mul_pi,pow_mul]
  norm_num

lemma sin_end (r : ℕ) : Real.sin (2*r*π) = 0 := by
  rw [show (2:ℝ)*r*π = (↑(2*r):ℝ)*π by push_cast; ring,Real.sin_nat_mul_pi]

lemma add_mode (n : ℕ) : cosine n 1 = cosine n 0 := by
  unfold cosine
  congr 1
  apply sum_congr rfl
  intro i _
  have hh := cos_end (i+1)
  push_cast at hh
  simp [hh]

lemma zero_entry (i j : ℕ) (h : i%2 ≠ j%2 ∨ i+16 < j ∨ j+16 < i) (a : Harmonics)
    (ha : ∀ e ∈ a, e.1%2 = 0 ∧ e.1 ≤ 16) : cosEntry a i j = 0 := by
  induction a with
  | nil => simp [cosEntry]
  | cons e a ih =>
    have he := ha e (by simp)
    specialize ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
    have h1 : i-j+(j-i) ≠ e.1 := by omega
    have h2 : i+j+2 ≠ e.1 := by omega
    unfold cosEntry at ih ⊢
    simp only [List.map_cons,List.sum_cons,ite_eq_right h1,ite_eq_right h2,sub_self,mul_zero,
      zero_add,ih]

end Weighted

theorem one_cosine_entries (i j : ℕ) :
    let e := fun (k : ℕ) (x : ℝ) => √2*Real.sin ((↑(k+1):ℝ)*π*x)
    (∫ x in (0:ℝ)..1, Weight.cosine 1 x * (e i x * e j x)) =
      if i = j then (if i = 0 then 4/3 else 1)
      else if i+2 = j ∨ j+2 = i then -1/3 else 0 := by
  intro e
  have hc : Continuous (fun x => wavelet i x*wavelet j x) := (wavelet_cont i).mul (wavelet_cont j)
  have hr : Continuous (fun x => cosSeries (coefficients 1) x * (wavelet i x*wavelet j x)) :=
    (Master.series_cont _).mul hc
  change (∫ x in (0:ℝ)..1, cosine 1 x * (wavelet i x*wavelet j x)) = _
  simp only [cosine_eq,add_mul,one_mul]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    wavelet_integral,series_wavelet _ (coefficients_pos _)]
  norm_num [cosEntry,coefficients]
  split_ifs <;> first | omega | norm_num

theorem eight_cosine_structure :
    (∑ i ∈ Finset.range 8, 2/(4*((i:ℝ)+1)^2-1)) = (16/17:ℝ) ∧
    Weight.cosine 8 0 = 1/17 ∧ Weight.cosine 8 1 = 1/17 ∧
    ∀ i j : ℕ, i%2 ≠ j%2 ∨ i+16 < j ∨ j+16 < i → cosEntry Weight.eightTerms i j = 0 := by
  have hh := weights_at_zero 8
  norm_num at hh
  refine ⟨?_,hh,(add_mode 8).trans hh,fun i j h => zero_entry i j h _ ?_⟩
  · have he := hh
    unfold cosine at he
    simp only [mul_zero,Real.cos_zero,mul_one] at he
    linarith only [he]
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have h : i < 8 := List.mem_range.mp (List.mem_reverse.mp hi)
    dsimp only
    omega

theorem weight_fourier :
    let p := fun x : ℝ => π/2*Real.sin (π*x)
    (∫ x in (0:ℝ)..1, p x) = 1 ∧
    ∀ r : ℕ, 1 ≤ r →
      2*(∫ x in (0:ℝ)..1, p x * Real.cos (2*r*π*x)) = -2/(4*(r:ℝ)^2-1) ∧
      2*(∫ x in (0:ℝ)..1, p x * Real.sin (2*r*π*x)) = 0 := by
  intro p
  constructor
  · unfold p
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left Real.sin
      pi_pos.ne',integral_sin]
    simp
    field_simp
    norm_num
  intro r hr
  let m : ℝ := 2*r
  let F (x : ℝ) := Real.cos (π*x)*Real.cos (m*π*x) + m*(Real.sin (π*x)*Real.sin (m*π*x))
  let G (x : ℝ) := Real.cos (π*x)*Real.sin (m*π*x) - m*(Real.sin (π*x)*Real.cos (m*π*x))
  have hm : 0 < 4*(r:ℝ)^2-1 := by nlinarith only [show 1 ≤ (r:ℝ) by exact_mod_cast hr]
  have hcos (x : ℝ) : HasDerivAt F ((4*(r:ℝ)^2-1)*2*(p x*Real.cos (m*π*x))) x := by
    have hp := (hasDerivAt_id' x).const_mul π
    have hq := (hasDerivAt_id' x).const_mul (m*π)
    convert! (hp.cos.mul hq.cos).add ((hp.sin.mul hq.sin).const_mul m) using 1
    unfold m p
    ring
  have hsin (x : ℝ) : HasDerivAt G ((4*(r:ℝ)^2-1)*2*(p x*Real.sin (m*π*x))) x := by
    have hp := (hasDerivAt_id' x).const_mul π
    have hq := (hasDerivAt_id' x).const_mul (m*π)
    convert! (hp.cos.mul hq.sin).sub ((hp.sin.mul hq.cos).const_mul m) using 1
    unfold m p
    ring
  have hp : Continuous p := by unfold p; fun_prop
  have hc : Continuous (fun x => (4*(r:ℝ)^2-1)*2*(p x*Real.cos (m*π*x))) := by fun_prop
  have hs : Continuous (fun x => (4*(r:ℝ)^2-1)*2*(p x*Real.sin (m*π*x))) := by fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hcos x) (hc.intervalIntegrable (μ := volume) 0 1)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hsin x) (hs.intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_const_mul] at h1 h2
  simp only [F,G,m,mul_one,mul_zero,Real.cos_pi,Real.sin_pi,Real.cos_zero,Real.sin_zero,
    cos_end,sin_end] at h1 h2
  constructor
  · rw [eq_div_iff hm.ne']
    linarith only [h1]
  · apply mul_left_cancel₀ hm.ne'
    linarith only [h2]

end Transport.Proofs
end
