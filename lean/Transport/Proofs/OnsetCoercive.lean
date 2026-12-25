/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetProfile
public import Transport.Proofs.ModeCoercive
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

structure Setup (c : Params) (r δ K₀ h η : ℝ) : Prop where
  he : c.μ = c.D
  ha : 0 < c.α
  hr : r ∈ Ioo (0:ℝ) 1
  gap : Gap c r δ K₀
  step : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀)
  drive : c.G = critical c r + h
  root_eq : η = root (K8 c r δ K₀) h

variable (H : Setup c r δ K₀ h η)

include H in
lemma Setup.crit : 0 < critical c r := critical_pos H.he H.ha H.hr

include H in
lemma Setup.fraction : kappa c r δ ∈ Ioc (0:ℝ) 1 := kappa_range c H.hr H.gap.1

include H in
lemma Setup.step_bound : 2*h ≤ δ*critical c r/5 := by
  linarith only [(le_min_iff.mp H.step.2).1]

include H in
lemma Setup.amplitude : 0 < η ∧ η ≤ etaMax c r δ ∧
    η-2*h = K8 c r δ K₀ * η^2 ∧ η-2*h ∈ Ioc (0:ℝ) (critical c r) := by
  have hc := (onset_constants c H.he H.ha r H.hr δ K₀ H.gap).2.2.1
  obtain ⟨hp,hu,hk⟩ := chosen_root H.he H.ha H.hr H.gap H.step
  rw [← H.root_eq] at hp hu hk
  have hb := (le_min_iff.mp (le_min_iff.mp H.step.2).2).2
  refine ⟨hp,by linarith only [hu,hb],hk,by rw [hk]; positivity,?_⟩
  linarith only [H.crit,hu,H.step_bound,mul_le_mul_of_nonneg_right H.gap.1.2 H.crit.le]

def energyAt (c : Params) (r s : ℝ) (x y : ℂ) :=
  a c r s * ‖x‖^2 + b c r s * ‖y‖^2

def quadratic (c : Params) (r s w : ℝ) (x y : ℂ) :=
  energyAt c r s x y + 2*(r*c.D*s^2-(1-r)*c.α)*realPair x y +
    w * realPair x (Complex.I*y)

lemma coercivity {A B X Y ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (h : X^2 + Y^2/4 ≤ ρ^2*(A*B)) (x y : ℂ) :
    (1-ρ)*(A*‖x‖^2+B*‖y‖^2) ≤ A*‖x‖^2+B*‖y‖^2 +
      2*X*realPair x y + Y*realPair x (Complex.I*y) := by
  have hh := Channel.coercive hA hB hρ (a := -(2*X)) (b := -Y) (by linarith only [h]) x y
  unfold realPair
  unfold Channel.dot at hh
  linarith only [hh]

lemma trace_floor {A B X Y d : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 ≤ d)
    (h : d*(A+B) ≤ A*B-X^2-Y^2/4) (x y : ℂ) :
    d*(‖x‖^2+‖y‖^2) ≤ A*‖x‖^2+B*‖y‖^2 + 2*X*realPair x y + Y*realPair x (Complex.I*y) := by
  have hm : d*(A+B) ≤ A*B := by linarith only [h,sq_nonneg X,sq_nonneg Y]
  have ha : 0 ≤ A-d := sub_nonneg.mpr (le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA.le) hd).trans hm) hB)
  have hb : 0 ≤ B-d := sub_nonneg.mpr (le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB.le) hd).trans
      (hm.trans_eq (mul_comm _ _))) hA)
  have hh := coercivity ha hb zero_le_one (X := X) (Y := Y)
    (by linarith only [h,sq_nonneg d]) x y
  linarith only [hh]

end Near
end Transport.Proofs
