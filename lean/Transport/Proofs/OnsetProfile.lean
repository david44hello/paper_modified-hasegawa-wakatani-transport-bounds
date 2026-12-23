/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetConstants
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
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

lemma root_bounds {K : ℝ} (hK : 0 < K) (hh : 0 < h) (hb : h ≤ 1/(8*K)) :
    0 < root K h ∧ root K h ≤ 4*h ∧ root K h - 2*h = K*(root K h)^2 := by
  have hx : 0 ≤ 1-8*K*h := sub_nonneg.mpr ((le_div_iff₀' (by positivity)).mp hb)
  let y := √(1-8*K*h)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have he : y^2 = 1-8*K*h := Real.sq_sqrt hx
  have hf : root K h = 4*h/(1+y) := by
    change (1-y)/(2*K) = _
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith only [he]
  refine ⟨by rw [hf]; positivity,?_,?_⟩
  · rw [hf,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hh.le hy]
  · change (1-y)/(2*K)-2*h = K*((1-y)/(2*K))^2
    field_simp
    linarith only [he]

lemma chosen_root (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1)
    (gap : Gap c r δ K₀) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀)) :
    let η := root (K8 c r δ K₀) h
    0 < η ∧ η ≤ 4*h ∧ η-2*h = K8 c r δ K₀*η^2 :=
  root_bounds (onset_constants c he ha r hr δ K₀ gap).2.2.1 hh.1
    (le_min_iff.mp (le_min_iff.mp hh.2).2).1

lemma profile_valid (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hh : 0 < h) (η : ℝ) :
    (profile c r h η).Valid := by
  have h1 := sub_pos.mpr hr.2
  have h2 := hr.1
  simp [profile,Profile.Valid,harmonicsValid,div_nonneg h1.le hh.le,div_nonneg h2.le hh.le]

lemma profile_den (c : Params) (r η : ℝ) (hh : 0 < h) : (profile c r h η).den c = 1 := by
  simp only [Profile.den,profile]
  field_simp
  ring

lemma profile_cost (c : Params) (r η : ℝ) (hh : 0 < h) :
    (profile c r h η).cost = η^2/(2*h) := by
  simp [Profile.cost,profile,cosCost]
  field_simp
  ring

end Near
open Near

theorem onset_profile (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (_hg : c.G = Onset.critical c r + h) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let P := Onset.profile c r h η
    0 < η ∧ η ≤ 4*h ∧ η-2*h = Onset.K8 c r δ K₀ * η^2 ∧
    P.Valid ∧ P.den c = 1 ∧ P.cost = η^2/(2*h) ∧
    P.objective c = 1 + η^2/(2*c.G*h) := by
  obtain ⟨hp,hu,hk⟩ := chosen_root he ha hr gap hh
  refine ⟨hp,hu,hk,profile_valid c hr hh.1 _,profile_den c r _ hh.1,profile_cost c r _ hh.1,?_⟩
  rw [Profile.objective,profile_den c r _ hh.1,profile_cost c r _ hh.1]
  simp only [Onset.profile]
  ring

theorem onset_expansion (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀)) :
    let K := Onset.K8 c r δ K₀
    let G := Onset.critical c r + h
    |(1 + Onset.root K h ^ 2/(2*G*h)) - (1 + 2*h/G + 8*K/G*h^2)| ≤
      (320*K^2/Onset.critical c r)*h^3 := by
  let K := Onset.K8 c r δ K₀
  let E := Onset.critical c r
  let η := Onset.root K h
  have hE : 0 < E := critical_pos he ha hr
  have hK : 0 < K := (onset_constants c he ha r hr δ K₀ gap).2.2.1
  have hp := hh.1
  obtain ⟨hy,hu,hk⟩ := chosen_root he ha hr gap hh
  change 0 < η at hy
  change η ≤ 4*h at hu
  change η-2*h = K*η^2 at hk
  have hz : η^2 - 4*h^2 - 16*K*h^3 = K^2*η^2*(η^2+4*h*η+8*h^2) := by
    calc
      _ = K*η^2*(η+2*h) - 16*K*h^3 := by rw [← hk]; ring
      _ = K*(η-2*h)*(η^2+4*h*η+8*h^2) := by ring
      _ = _ := by rw [hk]; ring
  have hb : K^2*η^2*(η^2+4*h*η+8*h^2) ≤ 640*K^2*h^4 := by
    calc
      _ ≤ K^2*(4*h)^2*((4*h)^2+4*h*(4*h)+8*h^2) := by gcongr
      _ = _ := by ring
  change |(1+η^2/(2*(E+h)*h))-(1+2*h/(E+h)+8*K/(E+h)*h^2)| ≤ 320*K^2/E*h^3
  rw [show (1+η^2/(2*(E+h)*h))-(1+2*h/(E+h)+8*K/(E+h)*h^2) =
      (η^2-4*h^2-16*K*h^3)/(2*(E+h)*h) by field_simp; ring,hz,abs_of_nonneg (by positivity)]
  calc
    _ ≤ 640*K^2*h^4/(2*E*h) := by gcongr; linarith
    _ = _ := by field_simp; ring

end Transport.Proofs
