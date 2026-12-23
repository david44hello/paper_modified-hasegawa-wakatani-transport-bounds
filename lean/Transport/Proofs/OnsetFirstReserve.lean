/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetThirdReserve
public import Transport.Proofs.OnsetFractions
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
namespace OnsetEstimates
open Onset Near

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_first_reserve (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (m : ℕ) (hm : 1 ≤ m) (hk : wave c m ≤ K₀) :
    let k := wave c m
    let E := Onset.critical c r
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let ε := η-2*h
    let s := spectrum 1 k
    let z := Onset.mixed c r s k (E-ε)
    let A := Onset.a c r s
    let B := Onset.b c r s
    let d := A*B-‖z‖^2
    let T := Onset.a c r (spectrum 1 K₀) + Onset.b c r (spectrum 1 K₀)
    k^2*(E^2-(E-ε)^2)/4 ≤ d ∧ k^2*E*ε/4 ≤ k^2*(E^2-(E-ε)^2)/4 ∧
    k^2*η^2*Onset.thirdCost c r/Onset.kappa c r δ = k^2*E*ε/(4*T) ∧
    k^2*E*ε/(4*T) ≤ d/(A+B) ∧
    (∃ l, IsLeast (Onset.eigenvalues A B z) l ∧ d/(A+B) ≤ l) ∧
    ∀ n φ : ℕ → ℂ, k^2*E*ε/(4*T)*(‖n 0‖^2+‖φ 0‖^2) ≤ Onset.diagonal c r h η k n φ 0 := by
  intro k E η ε s z A B d T
  have H : Setup c r δ K₀ h η := ⟨he,ha,hr,gap,hh,hg,rfl⟩
  have hE : 0 < E := H.crit
  have hk' : 0 < k := wave_pos c hm
  have hε : ε ∈ Ioc 0 E := H.amplitude.2.2.2
  have hs : 0 < s := spectral_pos le_rfl k
  have hA : 0 < A := a_pos c hr hs
  have hB : 0 < B := b_pos c hr hs
  have h₁ : k^2*(E^2-(E-ε)^2)/4 ≤ d := by
    have hf := determinant_threshold c he ha r s k hr hs hk'
    rw [det_identity] at hf
    have hm' : E ≤ modeNL c r s k := critical_le c r le_rfl hm
    unfold d A B z
    rw [mixed_norm]
    linarith only [hf,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE.le hm' 2) (sq_nonneg k)]
  have h₂ : k^2*E*ε/4 ≤ k^2*(E^2-(E-ε)^2)/4 := by
    linarith only [mul_nonneg (sq_nonneg k) (mul_nonneg hε.1.le (sub_nonneg.mpr hε.2))]
  have h₃ : A+B ≤ T := by
    have ht : s ≤ spectrum 1 K₀ := by unfold s spectrum k; gcongr
    exact add_le_add (a_mono c r ht) (b_mono c hr hs ht)
  have hT := (add_pos hA hB).trans_le h₃
  have hκ := H.fraction.1
  have h₄ : k^2*η^2*thirdCost c r/kappa c r δ = k^2*E*ε/(4*T) := by
    have hK : K8 c r δ K₀ = 4*T*thirdCost c r/(kappa c r δ * E) := rfl
    rw [show ε = K8 c r δ K₀*η^2 from H.amplitude.2.2.1, hK]
    field_simp
  refine ⟨h₁,h₂,h₄,?_,trace_lower hA hB z,?_⟩
  · rw [show k^2*E*ε/(4*T) = k^2*E*ε/4/T by field_simp]
    exact div_le_div₀ ((by have := hε.1; positivity : 0 ≤ k^2*E*ε/4).trans (h₂.trans h₁))
      (h₂.trans h₁) (by positivity) h₃
  · rw [← h₄]
    exact H.critical_floor hm hk

end Transport.Proofs
end
