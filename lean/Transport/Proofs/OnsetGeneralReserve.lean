/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetFirstReserve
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

open Onset OnsetEstimates Near

theorem onset_general_reserve (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (K₀ : ℝ)
    (m : ℕ) (hm : 1 ≤ m) (hk : wave c m ≤ K₀)
    (ε : ℝ) (hε : ε ∈ Ioc 0 (Onset.critical c r)) :
    let k := wave c m
    let E := Onset.critical c r
    let s := spectrum 1 k
    let z := Onset.mixed c r s k (E-ε)
    let A := Onset.a c r s
    let B := Onset.b c r s
    let d := A*B-‖z‖^2
    let T := Onset.a c r (spectrum 1 K₀) + Onset.b c r (spectrum 1 K₀)
    k^2*(E^2-(E-ε)^2)/4 ≤ d ∧ k^2*E*ε/4 ≤ k^2*(E^2-(E-ε)^2)/4 ∧
    0 < A+B ∧ A+B ≤ T ∧ 0 < k^2*E*ε/(4*T) ∧ k^2*E*ε/(4*T) ≤ d/(A+B) ∧
    ∃ l, IsLeast (Onset.eigenvalues A B z) l ∧ d/(A+B) ≤ l := by
  intro k E s z A B d T
  have hE : 0 < E := hε.1.trans_le hε.2
  have hk' : 0 < k := wave_pos c hm
  have hs : 0 < s := spectral_pos le_rfl k
  have ha' : 0 < A := a_pos c hr hs
  have hb' : 0 < B := b_pos c hr hs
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
  have htrace := add_pos ha' hb'
  have hT := htrace.trans_le h₃
  have hε' := hε.1
  refine ⟨h₁,h₂,htrace,h₃,by positivity,?_,trace_lower ha' hb' z⟩
  rw [show k^2*E*ε/(4*T) = k^2*E*ε/4/T by field_simp]
  exact div_le_div₀ ((by positivity : 0 ≤ k^2*E*ε/4).trans (h₂.trans h₁))
    (h₂.trans h₁) htrace h₃

end Transport.Proofs
end
