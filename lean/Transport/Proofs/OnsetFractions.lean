/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetEntries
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

lemma gap_ratio {E G x : ℝ} (hp : 0 < E) (hd : 0 < δ)
    (hx : (1+δ)*E^2 ≤ x^2) (hg : 0 ≤ G) (hu : G ≤ E + δ*E/5) :
    G^2/x^2 ≤ (1+δ/5)^2/(1+δ) := by
  have hx' : 0 < x^2 := lt_of_lt_of_le (by positivity) hx
  rw [div_le_div_iff₀ hx' (by positivity)]
  calc
    _ ≤ ((1+δ/5)*E)^2*(1+δ) := by gcongr; linarith
    _ = (1+δ/5)^2*((1+δ)*E^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (sq_nonneg _)

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_fractions (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (m : ℕ) (hm : 1 ≤ m) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let E := Onset.critical c r
    Onset.effective c h η 0 = E-(η-2*h) ∧
    (∀ i : ℕ, 1 ≤ i → Onset.effective c h η i = E+2*h ∧
      Onset.effective c h η i ^ 2 / Onset.modeDrive c r (i+1) m ^ 2 ≤
        (1+δ/5)^2/(1+δ)) ∧
    (1+δ/5)^2/(1+δ) ≤ 1-δ/4 ∧
    (K₀ < wave c m → Onset.effective c h η 0 ^ 2 / Onset.modeDrive c r 1 m ^ 2 ≤ 1/2) := by
  intro η E
  have H : Setup c r δ K₀ h η := ⟨he,ha,hr,gap,hh,hg,rfl⟩
  have hE : 0 < E := H.crit
  have hd := gap.1.1
  have hstep : 2*h ≤ δ*E/5 := H.step_bound
  have h₀ : effective c h η 0 = E-(η-2*h) := by
    simp only [effective,↓reduceIte,hg,E]
    ring
  refine ⟨h₀,?_,?_,?_⟩
  · intro i hi
    have hi' : effective c h η i = E+2*h := by
      rw [effective,ite_eq_right (by omega : i ≠ 0),hg]
      unfold E
      ring
    refine ⟨hi', ?_⟩
    rw [hi']
    exact gap_ratio hE hd (gap.2.2.1 (i+1) (by omega) m hm)
      (by have := hh.1; positivity) (by linarith)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [hd,mul_nonneg hd.le (sub_nonneg.mpr gap.1.2)]
  · intro hk
    have hx : 2*E^2 ≤ modeDrive c r 1 m ^ 2 := gap.2.2.2 m hm hk
    have hv := H.amplitude.2.2.2
    rw [h₀, div_le_iff₀ (lt_of_lt_of_le (by positivity) hx)]
    have hu := pow_le_pow_left₀ (sub_nonneg.mpr hv.2) (sub_le_self E hv.1.le) 2
    linarith only [hu,hx]

theorem onset_noncritical (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (i m : ℕ) (hm : 1 ≤ m) (hn : i ≠ 0 ∨ K₀ < wave c m) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let k := wave c m
    let s := spectrum (i+1) k
    let z := Onset.unitEntry c r s k (Onset.effective c h η i)
    let d := 1-‖z‖^2
    Onset.sigma c r*δ/4 ≤ d ∧ Onset.kappa c r δ ≤ 1-√(1-d) ∧
    ∀ n φ : ℕ → ℂ, Onset.kappa c r δ *
      (Onset.a c r s*‖n i‖^2 + Onset.b c r s*‖φ i‖^2) ≤
        Onset.diagonal c r h η k n φ i := by
  intro η k s z d
  have H : Setup c r δ K₀ h η := ⟨he,ha,hr,gap,hh,hg,rfl⟩
  have hs : 0 < s := spectral_pos (Nat.succ_pos i) k
  have hk : 0 < k := wave_pos c hm
  have hu := H.noncritical (Nat.succ_pos i) hm (hn.imp_left (fun hi => by omega))
  have hv : 0 < modeDrive c r (i+1) m :=
    H.crit.trans_le (critical_le c r (Nat.succ_pos i) hm)
  have hc : effective c h η i ^ 2 / modeDrive c r (i+1) m ^ 2 ≤ 1-δ/4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hv)]
    simpa only [effective,show i+1 = 1 ↔ i = 0 by omega] using hu
  have heq : d = chi c r s * (1-effective c h η i ^ 2 / modeDrive c r (i+1) m ^ 2) :=
    (onset_unit_block c he ha r hr s k (effective c h η i) hs hk).2.1
  have hb : Onset.sigma c r*δ/4 ≤ d := by
    have hσ : Onset.sigma c r ≤ chi c r s := sigma_le c hr (spectral_pi (Nat.succ_pos i) k)
    rw [heq, mul_div_assoc]
    exact mul_le_mul hσ (by linarith only [hc]) (div_nonneg gap.1.1.le (by norm_num))
      ((sigma_range c hr).1.le.trans hσ)
  exact ⟨hb,sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left hb 1)) 1,
    H.noncritical_floor hm i hn⟩

end Transport.Proofs
end
