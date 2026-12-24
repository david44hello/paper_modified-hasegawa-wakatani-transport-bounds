/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialWindow
public import Transport.Proofs.RadialModes
import Transport.Proofs.ChannelLift
import Transport.Proofs.Lift
import Mathlib.Topology.Order.LiminfLimsup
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
namespace Radial
open Master Clip Channel

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma scaled_test {f : ℝ} (hd : Weight.Dominates p f Weight.envelope)
    {a : ℝ} (ha : 0 ≤ a) :
    Weight.Dominates p (a*f) (fun j => a*Weight.envelope j) := by
  intro N v
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hd N v) ha

lemma nu_excess (c : Params) (F : ℝ → ℝ) (L : ℝ)
    (hu : Upper F L) : Upper (fun T => c.nu F T - 1) (L/(c.D*c.G)) := by
  let g := fun x : ℝ => x/(c.D*c.G)
  have hm : Monotone g := fun _ _ h => div_le_div_of_nonneg_right h
    (mul_pos c.diff_pos c.drop_pos).le
  have hc : Continuous g := continuous_id.div_const _
  have he : (fun T => c.nu F T - 1) = g ∘ F := by
    funext T
    simp [Params.nu,g]
  rw [he]
  obtain ⟨hb,hl,h⟩ := hu
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := hb
    exact ⟨g a,(show ∀ᶠ t in atTop, F t ≤ a from ha).mono fun _ ht => hm ht⟩
  · obtain ⟨a,ha⟩ := hl
    exact ⟨g a,(show ∀ᶠ t in atTop, a ≤ F t from ha).mono fun _ ht => hm ht⟩
  · rw [← hm.map_limsup_of_continuousAt F hc.continuousAt hb hl.isCoboundedUnder_le]
    exact hm h

end Radial

theorem kinetic_weight (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (β γ : ℝ) (hb : 0 < β) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m → Weight.Dominates p γ (Weight.price c β (wave c m))) :
    Upper (avg (flux c u)) (γ*c.G^2/4) := by
  obtain ⟨_,h1,h2,_⟩ := from_lift c _ (channel_lift c u _ hu)
  have hh := Radial.limit hu he hb.le hp hg hd (Radial.kinetic_modes hu he ha hb)
  rw [one_mul] at hh
  exact ⟨h1,h2,hh⟩

theorem weighted_pv (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π)
    (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ) (hf : f ∈ Ioo (0:ℝ) 1)
    (hd : Weight.Dominates p f Weight.envelope) :
    Upper (avg (flux c u)) (f*c.G^3*Weight.B c/4) ∧
      f*c.G^3*Weight.B c/4 ≤ f*c.G^3/(16*(1+π^2)*c.α) ∧
      Upper (fun T => c.nu (avg (flux c u)) T - 1) (f*c.G^2*Weight.B c/(4*c.D)) := by
  obtain ⟨_,h1,h2,_⟩ := from_lift c _ (channel_lift c u _ hu)
  obtain ⟨hB,_,hmax⟩ := weight_maximum c ha
  have hG := c.drop_pos
  have hD := c.diff_pos
  have hf' := hf.1
  have hh := Radial.limit hu he zero_le_one hp
    (show 0 ≤ c.G^2*Weight.B c*f by positivity)
    (fun _ _ => Radial.scaled_test hd (mul_nonneg (sq_nonneg c.G) hB.le))
    (Radial.pv_modes hu he ha hL)
  have hu' : Upper (avg (flux c u)) (f*c.G^3*Weight.B c/4) := by
    refine ⟨h1,h2,le_of_mul_le_mul_left ?_ hG⟩
    exact hh.trans_eq (by ring)
  refine ⟨hu',?_,?_⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax
      (show 0 ≤ f*c.G^3 by positivity)) (show (0:ℝ) ≤ 4 by norm_num)).trans_eq
        (by field_simp; norm_num)
  · have hx := Radial.nu_excess c _ _ hu'
    rwa [show f*c.G^3*Weight.B c/4/(c.D*c.G) = f*c.G^2*Weight.B c/(4*c.D) by field_simp] at hx

end Transport.Proofs
