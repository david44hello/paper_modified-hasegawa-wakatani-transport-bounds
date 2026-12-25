/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeTail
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

lemma ratio_interval : scalarRatio ∈ Ioo (206/100:ℝ) (210/100) := by
  have hl : 986/100 < π^2 := by nlinarith [pi_gt_d4]
  have hu : π^2 < 988/100 := by nlinarith [pi_lt_d4, pi_pos]
  have h₁ : 1273/1000 ≤ (π^2+4)/(π^2+1) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h₂ : (π^2+4)/(π^2+1) ≤ 1277/1000 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨lt_of_lt_of_le (by norm_num : (206:ℝ)/100 < (1273/1000)^3)
    (pow_le_pow_left₀ (by norm_num) h₁ _),
    lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h₂ _)
      (by norm_num : ((1277:ℝ)/1000)^3 < 210/100)⟩

end Comparison
open Comparison Stability Neutral

theorem dome_scalar_mode (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 2*π) (ε : ℝ) (hε : 0 < ε) (hs : smallTest c ε) (m : ℕ) (hm : 1 ≤ m) :
    let b := Dome.beta c ε
    let s := π^2+(m:ℝ)^2
    Dome.scaledDrive c ^ 2 * (m:ℝ)^2 + (b+c.R^2)^2 ≤ 4*b*(s+c.R)*(s^2+c.R) := by
  intro b s
  have hD := c.diff_pos
  have h := hs 1 m le_rfl hm
  rw [lattice_integer hL,he,show spectrum 1 (m:ℝ) = s by simp [s,spectrum]] at h
  unfold Dome.scaledDrive b Dome.beta Params.R
  rw [he]
  field_simp
  linarith only [h]

theorem dome_scalar_crossing :
    let h := Neutral.scalarRatio
    let z := Neutral.crossing
    let f := fun x : ℝ => 4*x-x^2
    let g := fun x : ℝ => (4*h*x-x^2)/4
    h ∈ Ioo (206/100:ℝ) (210/100) ∧ z ∈ Ioo 2 (2*h) ∧
    f z = g z ∧ StrictMonoOn g (Icc 0 z) ∧ StrictAntiOn f (Ici z) ∧
    (∀ x ∈ Icc 0 z, g x ≤ f x) ∧ (∀ x ∈ Ici z, f x ≤ g x) ∧
    IsGreatest ((fun x => min (f x) (g x)) '' Ici 0) (4*z-z^2) := by
  intro h z f g
  have hz : 2 < z := scalar_constants.1
  have hh : z < 2*h := scalar_constants.2.1
  have hp : 0 < z := by linarith
  have he (x : ℝ) : f x - g x = 3/4*x*(z-x) := by
    unfold f g z crossing h
    ring
  have heq : f z = g z := by linarith [he z]
  have hg : StrictMonoOn g (Icc 0 z) := by
    intro x hx y hy hxy
    unfold g
    nlinarith only [mul_pos (sub_pos.mpr hxy) (show 0 < 4*h-x-y by linarith [hy.2])]
  have hf : StrictAntiOn f (Ici z) := by
    intro x hx y _ hxy
    have hx' : z ≤ x := hx
    unfold f
    nlinarith only [mul_pos (sub_pos.mpr hxy) (show 0 < x+y-4 by linarith)]
  have hlo (x : ℝ) (hx : x ∈ Icc 0 z) : g x ≤ f x := by
    rw [← sub_nonneg, he]
    exact mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2)
  have hhi (x : ℝ) (hx : x ∈ Ici z) : f x ≤ g x := by
    rw [← sub_nonpos, he]
    exact mul_nonpos_of_nonneg_of_nonpos (by have := hp.trans_le (mem_Ici.mp hx); positivity)
      (sub_nonpos.mpr hx)
  refine ⟨ratio_interval, ⟨hz,hh⟩,heq,hg,hf,hlo,hhi,⟨⟨z,hp.le,min_eq_left heq.le⟩,?_⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases le_total x z with h|h
  · exact (min_le_right _ _).trans ((hg.monotoneOn ⟨hx,h⟩ ⟨hp.le,le_rfl⟩ h).trans_eq heq.symm)
  · exact (min_le_left _ _).trans (hf.antitoneOn le_rfl h h)

end Transport.Proofs
end
